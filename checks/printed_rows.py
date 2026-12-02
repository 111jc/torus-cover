"""Read the hexadecimal rows actually typeset and compare them to the verified arrays."""
import json
from pathlib import Path
import re

arrays = json.loads(Path("arrays.json").read_text(encoding="utf-8"))
literal = Path("paper/rowlists.tex").read_text(encoding="utf-8")
blocks = re.split(r"\$\((\d+),(\d+)\)\$", literal)[1:]
observed = {}
for start in range(0, len(blocks), 3):
    n, radius, text = blocks[start:start+3]
    lines = re.findall(r"\\texttt\{([0-9A-F ]+)\}", text)
    observed[int(n),int(radius)] = [int(word,16) for line in lines for word in line.split()]
expected = {(a["n"],a["radius"]):a["rows"] for a in arrays if a["n"] in (5,6)}
if observed != expected:
    raise ValueError("Printed hexadecimal rows disagree with the verified arrays")
for paper in ("paper/paper-zh.tex", "paper/paper-en.tex"):
    if r"\input{rowlists}" not in Path(paper).read_text(encoding="utf-8"):
        raise ValueError(f"{paper} does not use the checked row table")
print("Every printed hexadecimal row in the four search arrays agrees with arrays.json.")
