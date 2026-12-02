"""Regenerate Lean witnesses for the four unrestricted search arrays."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def make_table(item):
    n, rows, radius = item["n"], item["rows"], item["radius"]
    q = 1 << n
    bits = (len(rows)*n-1).bit_length()

    def turn(v, j):
        return ((v >> j) | (v << (n-j))) & (q-1)

    windows = [(turn(a, j), turn(rows[(i+1) % len(rows)], j))
               for i, a in enumerate(rows) for j in range(n)]
    packed = []
    for a in range(q):
        near = [(p, (a ^ x).bit_count(), y) for p, (x, y) in enumerate(windows)
                if (a ^ x).bit_count() <= radius]
        cells = [next(p for p, d, y in near if d+(b ^ y).bit_count() <= radius)
                 for b in range(q)]
        packed.append(sum(p << (b*bits) for b, p in enumerate(cells)))
    key = f"N{n}R{radius}"
    name = f"rows{key}"
    lines = [
        "import Formal.Checker", "", "namespace TorusCover", "",
        "set_option maxRecDepth 65536", "set_option maxHeartbeats 0", "",
        f"def {name} : List (BitVec {n}) := {rows}", "",
        f"private def sites{key} : Array Nat := #[",
        ",\n".join(f"  0x{x:x}" for x in packed) + "]", "",
        f"theorem covers{key} : Covers {name} {radius} := by",
        f"  apply covered_of_table {name} {radius} {bits} sites{key}",
        "  decide +kernel", "",
        f"theorem area{key} : {name}.length * {n} = {n*len(rows)} := by decide",
        "", "end TorusCover", ""]
    (ROOT / "Formal" / f"{key}.lean").write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    for item in json.loads((ROOT/"arrays.json").read_text(encoding="utf-8")):
        if item["method"] == "row replacement":
            make_table(item)
