"""Check release integrity and the named checks in the recorded joint audit.

This is a consistency check on files. Use Verify.py to run the actual proof
checkers. This script works with Python 3.10+ and needs no network access.
"""
import hashlib
import json
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8-sig")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    records = {}
    for line in read("SHA256SUMS").splitlines():
        h, path = line.split("  ", 1)
        check(path not in records, "Duplicate entry " + path)
        check(ROOT in (ROOT / path).resolve().parents, "Outside release root")
        check(digest((ROOT / path).read_bytes()) == h, "Digest mismatch " + path)
        records[path] = h
    sources = {p.stem for p in (ROOT / "Lean").glob("*.lean")}
    index = {}
    for line in read("docs/Modules.tsv").splitlines()[1:]:
        name, group, h = line.split("\t")
        check(name not in index, "Duplicate module " + name)
        check(records["Lean/" + name + ".lean"] == h, "Wrong index digest " + name)
        index[name] = group
    check(sources == set(index) and len(index) == 363, "Unexpected module set")
    print("Checked", len(records), "release digests and", len(index), "project modules")

    hashes = json.loads(read("OpenAI.json"))
    with zipfile.ZipFile(ROOT / "OpenAI.zip") as z:
        check(sorted(z.namelist()) == sorted(hashes), "Unexpected upstream files")
        for key in hashes:
            check(hashes[key]["original"] == digest(z.read(key)), "Bad digest " + key)
    check(len(hashes) == 79 and "LICENSE" in hashes, "Source subset mismatch")
    print("Checked 78 unmodified upstream files and their license")

    def targets(name):
        return re.findall(r"^#print axioms (\S+)", read("Lean/" + name + ".lean"), re.M)

    direct = {t for name in sources - {"PartialResults"} for t in targets(name)}
    joint = targets("PartialResults")
    check(sorted(direct) == joint and len(joint) == 1178, "Audit target set mismatch")
    log = read("Verification.txt")
    reports = {}
    for name, axioms in re.findall(r"^'(\S+)' depends on axioms: \[([^\]]+)\]$", log, re.M):
        check(name not in reports, "Repeated report for " + name)
        check(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
              "Unexpected axioms for " + name)
        reports[name] = axioms
    for name in re.findall(r"^'(\S+)' does not depend on any axioms$", log, re.M):
        check(name not in reports, "Repeated report for " + name)
        reports[name] = ""
    check(sorted(reports) == joint, "Incomplete recorded axiom reports")
    for item in ["Matched all 1178 printed names", "Checked 79271 declarations with no errors",
                 "lean4lean exit 0", "checked 76752 declarations", "accepts the solution",
                 "con-ron: accepted", "(--verified)"]:
        check(item in log, "Missing checker confirmation " + item)
    print("Matched 1178 distinct targets and the four recorded export checks.")
    print("Consistency check only. Run Verify.py for Lean replay.")


if __name__ == "__main__":
    main()
