"""Build and replay the Lean results, then check the paper's five arrays independently."""
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys
from build_hamming import construct

ROOT = Path(__file__).resolve().parent


def run(args, env):
    print("$", " ".join(map(str,args)), flush=True)
    result = subprocess.run(args, cwd=ROOT, env=env, check=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    print(result.stdout, end="", flush=True)
    if "PANIC" in result.stdout or "declaration uses 'sorry'" in result.stdout:
        raise RuntimeError("Lean reported a panic or an incomplete proof")
    return result.stdout


def main():
    env = dict(os.environ, PYTHONIOENCODING="utf-8")
    if "LEAN_BIN" in env:
        env["PATH"] = env["LEAN_BIN"]+os.pathsep+env.get("PATH","")
    elif os.name == "nt" and not shutil.which("lean"):
        cached = Path(env["LOCALAPPDATA"])/"codex-math-tools/lean-4.19.0-windows/bin"
        if (cached/"lean.exe").is_file():
            env["PATH"] = str(cached)+os.pathsep+env.get("PATH","")
    lean = shutil.which("lean",path=env["PATH"])
    lake = shutil.which("lake",path=env["PATH"])
    if not lean or not lake:
        raise SystemExit("Install Lean 4.19.0 with Lake or set LEAN_BIN to its bin directory.")
    version = run([lean,"--version"],env)
    if "version 4.19.0," not in version:
        raise SystemExit("This release is pinned to Lean 4.19.0.")
    run([lake,"build"],env)
    run([lake,"env","lean","-t","0","TorusCover.lean"],env)
    proof = run([lake,"env","lean","--run","Replay.lean"],env)
    if "Verified 7 named conclusions. Added safe axioms: 0." not in proof:
        raise RuntimeError("Replay did not confirm the seven exported results.")
    data = json.loads((ROOT/"arrays.json").read_text(encoding="utf-8"))
    for item in data:
        n,r = item["n"],item["radius"]
        name,mod = ("rowsH","Hamming") if n==7 else (f"rowsN{n}R{r}",f"N{n}R{r}")
        source = (ROOT/"Formal"/(mod+".lean")).read_text(encoding="utf-8")
        match = re.search(r"def "+name+r"\s*:[^=]+:=\s*(\[[\d,\s]+\])",source)
        if not match or json.loads(match[1]) != item["rows"]:
            raise RuntimeError(f"JSON and Lean row words differ for {name}.")
        if n == 7 and construct() != item["rows"]:
            raise RuntimeError("Orbit construction differs from the certified row list.")
    result = run([sys.executable,"verify_arrays.py"],env)
    saved = json.loads((ROOT/"validation.json").read_text(encoding="utf-8-sig"))
    if json.loads(result) != saved:
        raise RuntimeError("Distance report differs from the release.")
    print("All five row lists agree across JSON and Lean. All five distance profiles reproduced.")


if __name__=="__main__":
    main()
