"""Replay selected theorems and their dependency closure in the Nanoda kernel.

From a built project with the target module on LEAN_PATH, run for example
    lake env python ../replay.py Spectrum --out ../Spectrum-audit

By default, targets are the fully qualified names on the '#print axioms'
lines in Spectrum.lean. Alternatively list the full theorem names after Spectrum.
The output directory must be new. The JSON export is typically several
hundred MiB for the tensor comparison. The source is logged for provenance.
Rebuild the .olean first if the source has changed.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

# Primitive targets from Lake/CLI/Check.lean in the Lean 4.36.0 toolchain.
PRIMITIVES = """Quot Quot.mk Quot.lift Quot.ind Quot.sound propext Classical.choice
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
String.mk Char optParam autoParam semiOutParam outParam""".split()
AXIOMS = ["Quot.sound", "Classical.choice", "propext"]
NAME = r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*"


def sha256(p):
    h = hashlib.sha256()
    with p.open("rb") as f:
        for buf in iter(lambda: f.read(2**20), b""):
            h.update(buf)
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module")
    parser.add_argument("targets", nargs="*")
    parser.add_argument("--source", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--limit-mib", type=int, default=600)
    parser.add_argument("--lean4lean", action="store_true", help="also run lean4lean via --import")
    args = parser.parse_args()
    if not re.fullmatch(NAME, args.module):
        parser.error("Expected a Lean module name, e.g. Spectrum")
    rel = Path(*args.module.split("."))
    src = args.source or Path(str(rel) + ".lean")
    targets = args.targets or re.findall(
        rf"^[ \t]*#print[ \t]+axioms[ \t]+({NAME})[ \t]*(?:--.*)?$",
        src.read_text(encoding="utf-8-sig"), re.M)
    targets = list(dict.fromkeys(targets))
    if not targets or not all(re.fullmatch(NAME, t) for t in targets):
        parser.error("Pass at least one fully qualified theorem name or add #print axioms lines")
    paths = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    olean = next((Path(d) / (str(rel) + ".olean") for d in paths
                  if d and (Path(d) / (str(rel) + ".olean")).is_file()), None)
    exporter = shutil.which("leanexport")
    nanoda = shutil.which("nanoda_bin")
    checker = shutil.which("lean4lean")
    if not (olean and exporter and nanoda and (checker or not args.lean4lean)):
        parser.error("Missing .olean or executable. Build the module and run under lake env")
    root = args.out.resolve()
    root.mkdir(parents=True, exist_ok=False)
    export = root / "targets.ndjson"
    cfg = root / "nanoda.json"
    log = (root / "audit.txt").open("x", encoding="utf8")

    def report(*parts):
        print(*parts, flush=True)
        print(*parts, file=log, flush=True)

    for p in [src, olean, Path(exporter), Path(nanoda)]:
        if p.is_file():
            report(p.name, "SHA256", sha256(p))
    cmd = [exporter, args.module, "--", *PRIMITIVES, *targets]
    report("Exporting", len(targets), "targets and their dependencies")
    report("leanexport", *cmd[1:])
    start = time.monotonic()
    with export.open("xb") as out, (root/"export.log").open("xb") as err:
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=err) as p:
            try:
                for buf in iter(lambda: p.stdout.read(2**20), b""):
                    if out.tell() + len(buf) > args.limit_mib * 2**20:
                        raise RuntimeError("Stopped at export size cap. Partial output is unusable.")
                    out.write(buf)
                if p.wait():
                    raise RuntimeError("Export failed. See export.log")
            except BaseException:
                if p.poll() is None:
                    p.kill()
                raise
    # On Windows the 4.36 exporter can print a panic and still exit zero.
    if b"PANIC" in (root / "export.log").read_bytes():
        raise RuntimeError("Lean exporter panic. See export.log")
    report("Export bytes", export.stat().st_size, "SHA256", sha256(export))
    with export.open("rb") as f:
        report("Metadata", f.readline().decode("utf8").strip())
    cfg.write_text(json.dumps(dict(
        use_stdin=False, export_file_path=str(export),
        permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True,
        num_threads=4, nat_extension=True, string_extension=True,
        pp_declars=targets, pp_to_stdout=True, print_success_message=True,
    ), indent=2), encoding="utf8")
    report("Permitted axioms", *AXIOMS)
    run = subprocess.run([nanoda, str(cfg)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (root / "nanoda.log").write_bytes(run.stdout)
    report("Nanoda exit", run.returncode)
    if run.returncode:
        raise RuntimeError("Nanoda failed. See nanoda.log")
    text = run.stdout.decode("utf8")
    count = re.search(r"Checked [\d,]+ declarations with no errors", text)
    missing = [t for t in targets if not re.search(
        rf"^(?:theorem|def|opaque|abbrev|definition) {re.escape(t)}(?=[\s.:])", text, re.M)]
    if missing or count is None:
        raise RuntimeError(f"Missing printed theorems {missing} or no success message. See nanoda.log")
    report("Matched all", len(targets), "printed names")
    report(count.group())
    if args.lean4lean:
        report("lean4lean SHA256", sha256(Path(checker)))
        with (root/"lean4lean.log").open("xb") as out:
            result = subprocess.run([checker, "--import", str(export)],
                                    stdout=out, stderr=subprocess.STDOUT)
        report("lean4lean exit", result.returncode)
        if result.returncode:
            raise RuntimeError("lean4lean failed. See lean4lean.log")
    report("Elapsed seconds", round(time.monotonic() - start, 2))


if __name__ == "__main__":
    main()


