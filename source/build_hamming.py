"""Construct the 40 by 7 torus by lifting a closed tour of row-pair orbits."""
from itertools import product


def rotate(row, offset):
    return ((row >> offset) | (row << (7 - offset))) & 127


def canonical(*rows):
    return min(tuple(rotate(row, k) for row in rows) for k in range(7))


def codeword(message):
    return message ^ (message << 1) ^ (message << 3)


def construct():
    code = [codeword(i) for i in range(16)]
    edges = sorted({canonical(a, b) for a, b in product(code, repeat=2)})
    outgoing = {canonical(a): [] for a in code}
    for a, b in edges:
        outgoing[canonical(a)].append((a, b))

    # Hierholzer's algorithm retains edges, including parallel edges and loops.
    vertices, entering, backward = [(0,)], [], []
    while vertices:
        options = outgoing[vertices[-1]]
        if options:
            a, b = options.pop()
            entering.append((a, b))
            vertices.append(canonical(b))
        else:
            vertices.pop()
            if entering:
                backward.append(entering.pop())

    rows = [0]
    for a, b in reversed(backward):
        shift = next(k for k in range(7) if rotate(a, k) == rows[-1])
        rows.append(rotate(b, shift))
    assert len(edges) == 40 and len(rows) == 41 and rows[-1] == rows[0]
    assert {canonical(rows[i], rows[i+1]) for i in range(40)} == set(edges)
    return rows[:-1]


if __name__ == "__main__":
    print(" ".join(map(str, construct())))
