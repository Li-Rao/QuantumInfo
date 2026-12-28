"""Reproduce the PA1 package without modifying its source files."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def integrity():
    expected = {}
    for line in Path("SHA256SUMS").read_text(encoding="utf-8").splitlines():
        checksum, name = line.split("  ", 1)
        p = Path(name)
        if p in expected or p.is_absolute() or ".." in p.parts or p.is_symlink():
            raise SystemExit(f"Invalid manifest entry {p}")
        if not p.is_file() or sha(p) != checksum:
            raise SystemExit(f"File missing or changed: {p}")
        expected[p] = checksum
    actual = {p for p in ROOT.rglob("*") if p.is_file() and
              not set(p.relative_to(ROOT).parts).intersection({".git",".lake","__pycache__",".DS_Store"})}
    extras = {p.relative_to(ROOT) for p in actual} - set(expected) - {Path("SHA256SUMS")}
    if extras:
        raise SystemExit(f"Unlisted files in the release tree: {sorted(extras)}")
    lock = json.loads(Path("formal/lake-manifest.json").read_text())
    if not all(re.fullmatch("[0-9a-f]{40}", p["rev"]) for p in lock["packages"]):
        raise SystemExit("A dependency is not pinned")
    print(f"Manifest OK ({len(expected)} files).", flush=True)

def examples():
    combined = ""
    for name in ("algebra","overlap","interface"):
        text = subprocess.check_output([sys.executable, "-IB", "checks/"+name+".py"], text=True)
        print(text, end="", flush=True)
        combined += text
    if combined != Path("evidence/exact.txt").read_text(encoding="utf-8"):
        raise SystemExit("Unexpected exact check output")

def paper():
    with tempfile.TemporaryDirectory(prefix="pa1-tex-") as tmp:
        folder = Path(tmp)
        shutil.copyfile("paper/separation.tex", folder/"separation.tex")
        env = dict(os.environ, SOURCE_DATE_EPOCH="1798329600", FORCE_SOURCE_DATE="1")
        aux = None
        for _ in range(4):
            run = subprocess.run(["pdflatex","-no-shell-escape","-halt-on-error",
                                  "-interaction=nonstopmode","separation.tex"],
                                 cwd=tmp,env=env,capture_output=True,text=True,errors="replace")
            if run.returncode:
                raise SystemExit(run.stdout[-1800:])
            new = (folder/"separation.aux").read_bytes()
            if aux == new:
                break
            aux = new
        else:
            raise SystemExit("Unstable cross-references")
        if re.search(r"undefined|Overfull|Rerun to get", run.stdout, flags=re.I):
            raise SystemExit("Check final TeX log for unresolved references or overflow")
        match = sha(folder/"separation.pdf") == sha(Path("paper/separation.pdf"))
        print("PDF rebuilt with stable references.", flush=True)
        print("Byte match with bundled PDF:", match, flush=True)
        if not match:
            print("TeX distributions can differ. Compare the rendered pages.", flush=True)

def check_transcript(text):
    before, marker, after = text.partition("Selected declarations\n")
    end = "PA1 source replay and axiom audit passed.\n"
    if not marker or not after.endswith(end):
        raise SystemExit("Incomplete Lean replay transcript")
    reference = Path("evidence/lean-audit.txt").read_text(encoding="utf-8")
    summary = next(line for line in reference.splitlines() if line.startswith("Audited "))
    if summary not in before.splitlines():
        raise SystemExit("Lean audit summary differs from the reference")
    types = Path("evidence/statements.txt").read_text(encoding="utf-8")
    if after[:-len(end)] != types:
        raise SystemExit("Exported statements differ from the reference. Inspect the types and formatting.")
    print("Audit summary and exported statements match the references.", flush=True)

def formal(offline=False):
    with tempfile.TemporaryDirectory(prefix="pa1-lake-") as tmp:
        dest = Path(tmp)/"formal"
        shutil.copytree("formal", dest, ignore=shutil.ignore_patterns(".lake","__pycache__"))
        lock = sha(dest/"lake-manifest.json")
        env = os.environ.copy()
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
            env.pop(key, None)
        replay = [sys.executable, "-B", "-u", "replay.py"]
        if offline:
            if not env.get("PA1_DEPS") or not env.get("LEAN"):
                raise SystemExit("Set LEAN and PA1_DEPS to absolute paths for an offline replay")
            paths = [env["LEAN"]] + env["PA1_DEPS"].split(os.pathsep)
            if any(not Path(p).is_absolute() or not Path(p).exists() for p in paths):
                raise SystemExit("Use existing absolute paths for LEAN and PA1_DEPS")
            setup = []
        else:
            env.pop("LEAN", None)
            env.pop("PA1_DEPS", None)
            # Interpret Mathlib's cache client to avoid loading a locally linked executable.
            setup = [
                ["lake", "build", "Cache.Main"],
                ["lake", "env", "lean", "--run", ".lake/packages/mathlib/Cache/Main.lean", "get"],
            ]
            replay = ["lake", "env", *replay]
        def check_lock():
            if not (dest/"lake-manifest.json").is_file() or sha(dest/"lake-manifest.json") != lock:
                raise SystemExit("Lake changed the locked dependency graph")
        for command in setup:
            print("+", *command, flush=True)
            subprocess.run(command, cwd=dest, env=env, check=True)
            check_lock()
        print("+", *replay, flush=True)
        lines = []
        with subprocess.Popen(replay, cwd=dest, env=env, stdout=subprocess.PIPE,
                              text=True, encoding="utf-8") as proc:
            for line in proc.stdout:
                print(line, end="", flush=True)
                lines.append(line)
            if proc.wait():
                raise SystemExit(f"Lean replay failed with exit status {proc.returncode}")
        check_lock()
        check_transcript("".join(lines))

if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--paper",action="store_true",help="compile the manuscript with pdfLaTeX")
    args.add_argument("--numpy",action="store_true",help="run the optional synthesis examples")
    mode = args.add_mutually_exclusive_group()
    mode.add_argument("--offline-lean",action="store_true",help="use LEAN and PA1_DEPS without fetching dependencies")
    mode.add_argument("--lean",action="store_true",help="fetch locked dependencies and check Lean in a temporary directory")
    mode.add_argument("--all",action="store_true",help="include all three optional checks")
    opts = args.parse_args()
    integrity()
    examples()
    if opts.paper or opts.all:
        paper()
    if opts.numpy or opts.all:
        subprocess.run([sys.executable, "-IB", "checks/synthesis.py"], check=True)
    if opts.lean or opts.offline_lean or opts.all:
        formal(offline=opts.offline_lean)
    print("All requested PA1 checks passed.")
