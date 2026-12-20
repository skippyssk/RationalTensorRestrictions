"""Rebuild the Question 4.7 results against the pinned Lean projects.

Requires Python 3.10+, Git, Elan and space for the pinned Mathlib cache.
OpenAI sources are supplied in unmodified form. Use --openai to compare them
byte-for-byte with the specified Git revision. No files in either checkout
are edited. Lake itself uses its normal build directories.
"""
import argparse
import concurrent.futures as cf
import hashlib
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile
import time
import zipfile

ROOT = Path(__file__).resolve().parent
S = "6b1a33c1a32933e35fb9584b09ac00f74f4eea16"
O = "25d68c071b4859f800ddbe07a3d51f37830104d2"
ABC = "https://github.com/lsernau/abc-lean.git"
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def log(*args):
    print(*args, flush=True)


def run(*args, cwd=None, capture=False, env=None):
    if env and args[0] in ("lean","leanchecker","con-ron"):
        exe=shutil.which(args[0],path=env["PATH"])
        if exe is None: raise ValueError("Missing checker "+args[0])
        args=(exe,*args[1:])
    p = sp.run([str(x) for x in args], cwd=cwd, env=env,
               stdout=sp.PIPE if capture else None,
               stderr=sp.STDOUT if capture else None,
               encoding="utf8", errors="replace")
    if p.returncode and p.stdout:
        log(p.stdout)
    p.check_returncode()
    return (p.stdout or "").strip()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_tree(path, revision):
    if run("git", "rev-parse", "HEAD", cwd=path, capture=True) != revision:
        raise ValueError("Wrong Git revision in " + str(path))
    if run("git", "status", "--porcelain", "--untracked-files=no", cwd=path, capture=True):
        raise ValueError("Tracked changes in " + str(path))
    log("Verified clean tracked revision", revision)


def prepare(build, upstream):
    manifest = json.loads((ROOT/"OpenAI.json").read_text("utf8"))
    with zipfile.ZipFile(ROOT/"OpenAI.zip") as z:
        if sorted(z.namelist()) != sorted(manifest):
            raise ValueError("Archive manifest mismatch")
        for name, digests in manifest.items():
            if name != "LICENSE" and not re.fullmatch(r"OAI/[\w/]+\.lean", name):
                raise ValueError("Unexpected source path " + name)
            b = z.read(name)
            if sha(b) != digests["original"]:
                raise ValueError("Source checksum mismatch " + name)
            if upstream:
                g = sp.check_output(["git", "show", f"{O}:lean/{name}"], cwd=upstream)
                if g != b:
                    raise ValueError("Git source differs " + name)
            f = build/name
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_bytes(b)
    log("Verified", len(manifest)-1, "unmodified OpenAI modules",
        "against git show" if upstream else "against the bundled manifest")
    run("git", "-c", "core.autocrlf=false", "apply", "--no-index", "--whitespace=nowarn", ROOT/"Compatibility.diff", cwd=build)
    for name, digests in manifest.items():
        if sha((build/name).read_bytes()) != digests["compiled"]:
            raise ValueError("Patched source mismatch " + name)
        if digests["compiled"] != digests["original"]:
            log("Adapted", name, digests["compiled"])
    for f in sorted((ROOT/"Lean").glob("*.lean")):
        shutil.copyfile(f, build/f.name)
        log("Local source", f.name, sha(f.read_bytes()))


def build_all(base, jobs, independent):
    start = time.monotonic()
    env = os.environ.copy()
    prefix = Path(run("lean","--print-prefix",capture=True))
    env["PATH"]=str(prefix/"bin")+os.pathsep+env["PATH"]
    paths = [str(Path(d).resolve()) for d in env["LEAN_PATH"].split(os.pathsep) if d]
    env["LEAN_PATH"] = os.pathsep.join([str(base)] + paths)
    env["LEAN_NUM_THREADS"] = "3"
    version = run("lean", "--version", cwd=base, env=env, capture=True)
    log(version)
    if "version 4.36.0," not in version:
        raise ValueError("Expected Lean 4.36.0")
    files = {f.relative_to(base).with_suffix("").as_posix().replace("/", "."): f
             for f in sorted(base.rglob("*.lean"))}
    graph = {}
    for name, src in files.items():
        deps = re.findall(r"^(?:public )?import ([\w.]+)", src.read_text("utf8"), re.M)
        if any(d.startswith("OAI.") and d not in files for d in deps):
            raise ValueError("Incomplete closure at " + name)
        graph[name] = [d for d in deps if d in files]
    reachable = set()
    def visit(m):
        if m not in reachable:
            reachable.add(m)
            for d in graph[m]:
                visit(d)
    visit("PartialResults")
    if reachable != set(graph):
        raise ValueError(f"Unreferenced modules {set(graph)-reachable}")
    targets = re.findall(r"^#print axioms (\S+)", files["PartialResults"].read_text("utf8"), re.M)
    if len(targets) != 1178 or len(set(targets)) != len(targets):
        raise ValueError("Missing or duplicate audit targets")

    def compile_one(name):
        f = files[name].relative_to(base)
        oa = name.startswith("OAI.")
        flag = "-DautoImplicit=false" if oa else "-DwarningAsError=true"
        r = run("lean", flag, "-o", f.with_suffix(".olean"), f,
                cwd=base, env=env, capture=True)
        if "sorryAx" in r or "declaration uses " + chr(96) + "sorry" in r or "PANIC" in r:
            raise ValueError(r)
        if not oa:
            expected = re.findall(r"^#print axioms (\S+)", files[name].read_text("utf8"), re.M)
            if len(r.splitlines()) != len(expected):
                raise ValueError("Unexpected diagnostics in "+name+"\n"+r)
            for t,line in zip(expected, r.splitlines()):
                if line == f"'{t}' does not depend on any axioms":
                    continue
                m=re.fullmatch(r"'"+re.escape(t)+r"' depends on axioms: \[([^\]]+)\]",line)
                if not m or not set(m.group(1).split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
                    raise ValueError("Axiom audit failed "+line)
            if name == "PartialResults":
                log(r)
        log("PASS", name, ("upstream warnings " + str(r.count("warning:"))) if oa else "")

    ts = TopologicalSorter(graph)
    ts.prepare()
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        queue = {}
        while ts.is_active():
            for m in ts.get_ready():
                queue[pool.submit(compile_one, m)] = m
            for task in cf.wait(queue, return_when=cf.FIRST_COMPLETED)[0]:
                task.result()
                ts.done(queue.pop(task))
    local = [n for n in files if not n.startswith("OAI.")]
    log("Built", len(files), "modules including", len(local), "local modules.")
    log("Verified", len(targets), "axiom reports.")
    log("Build seconds", round(time.monotonic()-start, 2))
    env["LEAN_NUM_THREADS"] = str(min(jobs, 5))
    # Lean 4.36.0 can fault while replaying multiple modules in one process
    # on both Windows and Linux. Keep each module in its own process.
    def check_module(name):
        result = run("leanchecker", "-v", name, cwd=base, env=env, capture=True)
        if "replaying " + name not in result.splitlines():
            raise ValueError("Incomplete leanchecker replay for " + name)
        log(result)
    def replay():
        if independent:
            run(sys.executable, ROOT/"Replay.py", "PartialResults", "--out", independent,
                "--limit-mib", "2800", "--lean4lean", cwd=base, env=env)
            export=independent/"targets.ndjson"
            status = (independent/"lean4lean.log").read_text("utf8").strip().splitlines()[-1]
            if not re.fullmatch(r"checked \d+ declarations", status):
                raise ValueError(status)
            log("lean4lean", status)
            for cmd,ok in [(("leanchecker","--from-export",export),"accepts the solution"),
                (("con-ron","--verified","--jobs=4",export),"con-ron: accepted")]:
                result=run(*cmd,cwd=base,env=env,capture=True)
                log(result)
                if ok not in result: raise ValueError("Independent check failed")
    with cf.ThreadPoolExecutor(max_workers=1) as pool:
        p = pool.submit(replay)
        with cf.ThreadPoolExecutor(max_workers=min(jobs, 8)) as workers:
            list(workers.map(check_module, local))
        log("Kernel replay passed for", len(local), "local modules")
        p.result()
    log("VERIFIED in", round(time.monotonic()-start, 2), "seconds")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, default=Path(tempfile.gettempdir())/"abc-6b1a33c1",
                        help="Clean pinned Sernau checkout, cloned when missing")
    parser.add_argument("--openai", type=Path, help="Optional OpenAI Git checkout for source verification")
    parser.add_argument("--independent", type=Path, help="Fresh directory for a joint export and four additional checks")
    parser.add_argument("--build", type=Path, help="Retain the build in a new empty directory")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--inside", action="store_true", help=argparse.SUPPRESS)
    a = parser.parse_args()
    if not a.inside:
        abc = a.checkout.resolve()
        if not abc.exists():
            run("git", "init", "--quiet", abc)
            run("git", "fetch", "--depth=1", ABC, S, cwd=abc)
            run("git", "checkout", "--detach", "FETCH_HEAD", cwd=abc)
        check_tree(abc, S)
        if a.openai:
            check_tree(a.openai.resolve(), O)
        if not (abc/".lake/build/lib/lean/New/Seed/Tensor/Functional.olean").exists():
            run("lake", "exe", "cache", "get", cwd=abc)
        run("lake", "build", "New.Seed.Main", cwd=abc)
        extra = []
        for opt in ("build","openai","independent"):
            if getattr(a,opt):
                extra += ["--"+opt, getattr(a,opt).resolve()]
        run("lake", "env", sys.executable, Path(__file__).resolve(), "--inside",
            "--jobs", str(a.jobs), *extra, cwd=abc)
        return
    if a.build:
        a.build.mkdir(parents=True, exist_ok=False)
        prepare(a.build, a.openai)
        build_all(a.build, a.jobs, a.independent)
    else:
        with tempfile.TemporaryDirectory(prefix="native-") as tmp:
            prepare(Path(tmp), a.openai)
            build_all(Path(tmp), a.jobs, a.independent)


if __name__ == "__main__":
    main()
