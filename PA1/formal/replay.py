"""Recheck every Lean source, starting with an empty project object directory.

Normal route (after dependency setup): lake env python3 replay.py
Offline route: supply PA1_DEPS (only dependency roots) and LEAN (executable).
"""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
exe = os.environ.get("LEAN", "lean")
version = subprocess.check_output([exe, "--version"], text=True).strip()
if "version 4.14.0," not in version:
    raise SystemExit("Expected Lean 4.14.0")
print(version, flush=True)

files = {"Oracle." + p.stem: p for p in sorted(Path("Oracle").glob("*.lean"))}
def imports(p):
    return re.findall(r"^import (Oracle\.\w+)", p.read_text(encoding="utf-8"), re.M)
order = []
def visit(name):
    if name not in order:
        for dep in imports(files[name]):
            visit(dep)
        order.append(name)
for name in imports(Path("Oracle.lean")):
    visit(name)
listed = set(re.findall(r"\x60(Oracle\.\w+)", Path("Audit.lean").read_text()))
if set(order) != set(files) or listed != set(files):
    raise SystemExit("Mismatch between source, import and audit sets")
sources = [*files.values(), Path("Oracle.lean"), Path("Audit.lean"), Path("Statements.lean")]
def digest():
    return [hashlib.sha256(p.read_bytes()).digest() for p in sources]
initial = digest()
for p in sources:
    if p.name != "Audit.lean" and re.search(
            r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", p.read_text(encoding="utf-8")):
        raise SystemExit("Excluded keyword in " + str(p))

paths = os.environ.get("PA1_DEPS", os.environ.get("LEAN_PATH", ""))
deps = []
for item in paths.split(os.pathsep):
    if item:
        d = Path(item).resolve()
        if d == root or (d / "Oracle").exists() or (d / "Oracle.olean").exists():
            continue
        deps.append(str(d))
if not deps:
    raise SystemExit("Missing dependencies. Use lake env or supply PA1_DEPS.")
with tempfile.TemporaryDirectory(prefix="pa1-lean-") as tmp:
    out = Path(tmp)
    (out / "Oracle").mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + deps))
    def run(*args):
        subprocess.run([exe, "-j1", *args], env=env, check=True)
    for i, name in enumerate(order, 1):
        p = files[name]
        print(f"{i}/{len(order)} {name}", flush=True)
        run("-o", out / p.with_suffix(".olean"), p)
    run("-o", out / "Oracle.olean", "Oracle.lean")
    run("Audit.lean")
    print("Selected declarations", flush=True)
    run("Statements.lean")
if digest() != initial:
    raise SystemExit("Source changed during the check")
print("PA1 source replay and axiom audit passed.")

