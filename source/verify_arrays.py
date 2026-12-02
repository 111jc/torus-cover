"""Independent check from physical cells and shortest paths in the binary cube."""
from collections import Counter, deque
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def audit(item):
    n, radius, h, rows = (item[k] for k in ("n", "radius", "height", "rows"))
    assert h > 0 and len(rows) == h and all(0 <= value < 2**n for value in rows)
    cells = [[(value // (2**j)) % 2 for j in range(n)] for value in rows]
    windows = []
    for i in range(h):
        for j in range(n):
            word = 0
            for di in range(2):
                for dj in range(n):
                    word = 2*word + cells[(i+di) % h][(j+dj) % n]
            windows.append(word)
    centers = set(windows)
    distances = [-1] * 2**(2*n)
    queue = deque(centers)
    for word in queue:
        distances[word] = 0
    while queue:
        word = queue.popleft()
        for bit in range(2*n):
            other = word ^ (1 << bit)
            if distances[other] < 0:
                distances[other] = distances[word]+1
                queue.append(other)
    # Second computation, directly from the defining minimum.
    direct = [min((v ^ center).bit_count() for center in centers)
              for v in range(len(distances))]
    assert direct == distances and max(distances) == radius and min(distances) == 0
    histogram = [distances.count(i) for i in range(radius+1)]
    return dict(window=f"2x{n}", radius=radius, shape=f"{h}x{n}", area=h*n,
                targets=len(distances), distinct_windows=len(centers),
                exact_distance_counts=histogram,
                window_multiplicities=dict(sorted(Counter(Counter(windows).values()).items())))


def hamming_audit(item):
    # Independent polynomial division; rows are not imported from the generator.
    def remainder(word):
        while word.bit_length() > 3:
            word ^= 0b1011 << (word.bit_length()-4)
        return word
    code = [i for i in range(128) if remainder(i) == 0]
    assert len(code) == 16
    assert min((a^b).bit_count() for a in code for b in code if a != b) == 3
    assert all(sum((x^a).bit_count() <= 1 for a in code) == 1 for x in range(128))
    assert all(w in code for w in item["rows"])
    rows = [tuple((a >> i) & 1 for i in range(7)) for a in item["rows"]]
    words = {tuple((a >> i) & 1 for i in range(7)) for a in code}
    def orbit(a,b):
        return frozenset((a[k:]+a[:k], b[k:]+b[:k]) for k in range(7))
    required = {orbit(a,b) for a in words for b in words}
    attained = {orbit(a,rows[(i+1)%len(rows)]) for i,a in enumerate(rows)}
    assert required == attained and len(required) == len(rows) == 40
    failed_deletions = 0
    for index in range(len(rows)):
        shortened = rows[:index]+rows[index+1:]
        remaining = set().union(*(orbit(a,shortened[(i+1)%len(shortened)])
                                  for i,a in enumerate(shortened)))
        a,b = next(pair for pair in sorted((x,y) for x in words for y in words)
                   if pair not in remaining)
        probe = ((1-a[0],)+a[1:], (1-b[0],)+b[1:])
        minimum = min(sum(x != y for x,y in zip(probe[0]+probe[1],u+v))
                      for u,v in remaining)
        assert minimum > 2
        failed_deletions += 1
    return {"code_size":len(code), "minimum_distance":3,
            "ordered_pairs":len(code)**2, "orbit_sizes":dict(sorted(Counter(map(len,required)).items())),
            "single_row_deletions_with_counterexample":failed_deletions}


if __name__ == "__main__":
    data = json.loads((ROOT/"arrays.json").read_text(encoding="utf-8"))
    report = {"arrays":[audit(item) for item in data],
              "hamming_structure":hamming_audit(next(x for x in data if x["n"] == 7))}
    print(json.dumps(report, indent=2))
