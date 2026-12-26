"""Compile the seven proofs in order, then type-check CheckC against them."""

import argparse
from datetime import datetime
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


SOURCE = Path(__file__).resolve().parent
MODULES = ("Outer", "InnerCore", "Connect", "Size", "Bound", "CostLink", "Coeff")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def now():
    return datetime.now().astimezone().isoformat()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True, help="Lean 4.36.0 executable")
    parser.add_argument("--packages", type=Path, required=True, help="prebuilt .lake/packages")
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    args = parser.parse_args()
    lean, packages, out = (p.resolve() for p in (args.lean, args.packages, args.out))
    deps = sorted(p for p in packages.glob("*/.lake/build/lib/lean") if p.is_dir())
    if not lean.is_file() or not any((p / "Mathlib").is_dir() for p in deps):
        parser.error("Supply the Lean executable and packages including built Mathlib.")
    if out.exists() or out.is_relative_to(packages) or not out.parent.is_dir():
        parser.error("Choose a new directory outside the packages tree under an existing parent.")
    if any(os.pathsep in str(p) for p in (out, *deps)):
        parser.error("A library path contains the search path separator.")
    inputs = [SOURCE / f"{m}.lean" for m in (*MODULES, "CheckC")]
    inputs += [SOURCE / name for name in ("lean-results.txt", "checkc-output.txt", "rebuild.py")]
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [out, *deps])),
               TEMP=str(out), TMP=str(out), TMPDIR=str(out))
    start = time.monotonic()
    log = dict(start=now(), python=sys.version, argv=sys.argv, lean_sha256=digest(lean),
               lean_path=env["LEAN_PATH"], inputs={p.name: digest(p) for p in inputs},
               runs=[], success=False)
    out.mkdir()

    def run(name, flags):
        cmd = [str(lean), *map(str, flags)]
        rec = dict(command=cmd, start=now())
        log["runs"].append(rec)
        t = time.monotonic()
        stdout, stderr = (out / f"{name}.{stream}.txt" for stream in ("stdout", "stderr"))
        with stdout.open("xb") as so, stderr.open("xb") as se:
            with subprocess.Popen(cmd, cwd=out, env=env, stdout=so, stderr=se) as proc:
                rec["pid"] = proc.pid
                print(f"Running {name} pid={proc.pid}", flush=True)
                try:
                    proc.wait(timeout=max(0, 880 - (time.monotonic() - start)))
                except BaseException:
                    proc.kill()
                    proc.wait()
                    raise
                finally:
                    rec.update(end=now(), elapsed=round(time.monotonic() - t, 4), exit=proc.returncode)
        rec.update(stdout_sha256=digest(stdout), stderr_sha256=digest(stderr))
        if rec["exit"] or stderr.stat().st_size:
            raise SystemExit(f"{name} failed or wrote diagnostics. See {stdout} and {stderr}.")
        return stdout.read_text(encoding="utf-8")

    def compare(actual, expected, count):
        if actual != (SOURCE / expected).read_text(encoding="utf-8"):
            raise SystemExit(f"Lean output differs from {expected}. See the transcript in {out}.")
        reports = re.findall(r"depends on axioms: \[([^\]]*)\]", actual)
        if len(reports) != count or {a for s in reports for a in s.split(", ")} != AXIOMS:
            raise SystemExit(f"Unexpected axiom reports in {expected}.")

    try:
        version = run("version", ["--version"]).rstrip("\n")
        if not version.startswith("Lean (version 4.36.0,"):
            raise SystemExit(f"Expected Lean 4.36.0, found {version}.")
        flags = ["-j1", "-M6144", f"--root={SOURCE}"]
        blocks = []
        for module in MODULES:
            obj = out / f"{module}.olean"
            text = run(module, [*flags, "-o", obj, SOURCE / f"{module}.lean"])
            log["runs"][-1]["object_sha256"] = digest(obj)
            blocks.append(f"[{module}.lean] exit=0\n" + text.rstrip("\n"))
        combined = "\n\n".join(blocks) + "\n"
        (out / "modules.txt").write_bytes(combined.encode())
        compare(combined, "lean-results.txt", 62)
        check = run("CheckC", [*flags, SOURCE / "CheckC.lean"])
        compare(check, "checkc-output.txt", 4)
        if any(digest(p) != log["inputs"][p.name] for p in inputs):
            raise SystemExit("An input changed during the run.")
        log["success"] = True
    finally:
        log.update(end=now(), elapsed=round(time.monotonic() - start, 4))
        (out / "build.json").write_bytes((json.dumps(log, indent=2) + "\n").encode())
    print("PASS: 7 modules, 62 axiom reports, CheckC and its 4 repeated reports.")


if __name__ == "__main__":
    main()
