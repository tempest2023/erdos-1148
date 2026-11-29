"""Recompile the seven proof modules with an installed Lean and compiled mathlib.

Run python3 check_lean.py from any directory. LEAN_BIN may name a local Lean
binary. LEAN_PATH may supply the directories of an installed mathlib and its
dependencies. By default the local dependency cache is .lake/offline/lib.
No dependency resolution or downloads are performed.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CACHE = ROOT / ".lake" / "offline"
OUTPUT = CACHE / "project"
LEAN = Path(os.environ.get(
    "LEAN_BIN", Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.0/bin/lean"
)).resolve()
MODULES = (
    "Erdos1148", "Erdos1148Mean", "Erdos1148Density", "Erdos1148Siegel",
    "Erdos1148Analysis", "Erdos1148Pole", "Erdos1148Proof",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(command, env):
    result = subprocess.run(
        command, cwd=ROOT, env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(result.stdout, end="")
    if result.returncode:
        raise SystemExit(result.returncode)
    return result.stdout


def main():
    OUTPUT.mkdir(parents=True, exist_ok=True)
    deps = os.environ.get("LEAN_PATH") or str(CACHE / "lib")
    env = dict(os.environ, LEAN_PATH=str(OUTPUT) + os.pathsep + deps)
    env["PATH"] = str(LEAN.parent) + os.pathsep + env.get("PATH", "")
    print("Offline source compilation and kernel replay")
    version = run([LEAN, "--version"], env)
    if "version 4.33.0," not in version:
        sys.exit("The audited version of this project requires Lean 4.33.0.")
    print("Reference mathlib commit: db584cd6d46c92f209a44c0f1c829460d327499d")
    print("Command: python3 check_lean.py")
    for module in MODULES:
        source = ROOT / (module + ".lean")
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source.read_text()):
            sys.exit(f"Unexpected placeholder, axiom or native_decide in {source.name}")
        print(f"\n{source.name}  sha256={hashlib.sha256(source.read_bytes()).hexdigest()}")
        output = run([LEAN, "-DwarningAsError=true", "-o", OUTPUT / (module + ".olean"), source.name], env)
        for names in re.findall(r"depends on axioms: \[([^\]]*)\]", output):
            if set(names.split(", ")) - ALLOWED:
                sys.exit("Unexpected axiom dependency: " + names)
        if module == "Erdos1148Proof":
            expected = "'Erdos1148.erdos1148' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected not in output:
                sys.exit("Missing final axiom audit")
        print("Lean exit 0")
    # Replay each project module from its imported environment.
    for module in MODULES:
        run([LEAN.with_name("leanchecker"), "-v", module], env)
        print(f"leanchecker {module}: exit 0")
    print("\nAll seven source modules and their kernel replays passed.")


if __name__ == "__main__":
    main()
