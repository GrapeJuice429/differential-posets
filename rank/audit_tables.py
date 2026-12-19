"""Reconstruct the printed incidence data and compare it with the Lean masks."""

import re
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction as F
from math import comb

root = Path(__file__).resolve().parents[1]
tex = (root / "sources/rank-gaps.tex").read_text(encoding="utf-8")
section = re.findall(r"\\begin\{verbatim\}(.*?)\\end\{verbatim\}", tex, flags=re.S)
assert len(section) == 3


def tuples(s):
    return [tuple(map(int, t.split(","))) for t in re.findall(r"\(([\d,]+)\)", s)]


tab = defaultdict(list)
for line in section[0].splitlines() + ["both2"] + section[2].splitlines():
    line = line.strip()
    if not line:
        continue
    if line.isalpha() or line == "both2":
        target = line
        continue
    if line[0].isdigit():
        rank = int(line.split()[0])
    tab[target, rank] += tuples(line)
crowns = {name: tuples(text) for name, text in zip(("Q", "R"), section[1].strip().split("R"))}
omit = {
    int(h): set(map(int, ids.replace(" ", "").split(",")))
    for h, ids in re.findall(r"h=(\d)& ([0-9, ]+)", tex.replace(chr(92), " "))
}


def transpose(rows, n):
    out = [[] for _ in range(n)]
    for i, row in enumerate(rows):
        for j in row:
            out[j].append(i)
    return [tuple(x) for x in out]


def pairs(rows):
    return Counter(edge for block in rows for edge in combinations(sorted(block), 2))


def incidence(rows, v, r):
    assert all(tuple(sorted(set(row))) == row and row for row in v)
    cols = transpose(v, len(rows))
    assert [len(row) + r for row in rows] == list(map(len, cols))
    above = pairs(v)
    below = pairs(transpose(rows, max((max(row, default=-1) for row in rows), default=-1) + 1))
    assert above == below and all(c == 1 for c in above.values())
    return len(above)


def reflect(P, r):
    return transpose(P[-1], len(P[-2])) + [(i,) for i in range(len(P[-1])) for _ in range(r)]


def marked(name, r):
    h = {("Q", 1): 10, ("R", 1): 9, ("Q", 2): 5, ("R", 2): 4}[name, r]
    P = [[()]]
    for n in range(1, h + 1):
        nontrivial = tab["Both", n] + tab[name, n] if r == 1 else tab["both2", n]
        above = pairs(nontrivial)
        missing = [
            (a, b)
            for a, b in combinations(range(len(P[-1])), 2)
            if set(P[-1][a]) & set(P[-1][b]) and (a, b) not in above
        ]
        used = Counter(x for block in nontrivial + missing for x in block)
        P.append(
            nontrivial
            + missing
            + [(x,) for x, row in enumerate(P[-1]) for _ in range(len(row) + r - used[x])]
        )
    P.append(reflect(P, r))
    last = reflect(P, r)
    add = []
    if r == 1:
        select = [P[h].index(v) for v in crowns[name]]
        for ix in select:
            block = transpose(P[-1], len(P[-2]))[ix]
            assert len(block) == 3
            last.remove(block)
            for j in block:
                last.remove((j,))
            add.extend(combinations(block, 2))
    else:
        select = [i for i, b in enumerate(P[h]) if len(b) in (1, 2) and i not in omit[h]]
        print(name, r, "selection by size", Counter(len(P[h][i]) for i in select))
        for ix in select:
            block = transpose(P[-1], len(P[-2]))[ix]
            d = len(block) - 2
            last.remove(block)
            x = block[-1]
            for _ in range(d):
                last.remove((x,))
            add.append(block[:-1])
            for j in block[:-1]:
                last.remove((j,))
                add.append((j, x))
    P.append(last + add)
    lean = (root / "lean" / ("Marked" + name + ("" if r == 1 else "2") + ".lean")).read_text(
        encoding="utf-8"
    )
    masks = [int(m, 16) for m in re.findall(r"private def a\d+ : ℕ := (0x[0-9a-fA-F]+)", lean)]
    assert len(masks) == len(P) - 1
    for i, (prev, row, mask) in enumerate(zip(P, P[1:], masks), 1):
        incidence(prev, row, r)
        if i % 2 == 0:
            assert row[0] == tuple(j for j, x in enumerate(prev) if 0 in x)
        leandata = [
            tuple(j for j in range(len(prev)) if (mask >> (idx * len(prev) + j)) & 1)
            for idx in range(len(row))
        ]
        assert leandata == row or (
            i == h + 2 and Counter(leandata) == Counter(row) and leandata[0] == row[0]
        )
        if leandata != row:
            print("Trailing pair order only", name, r, i)
    print(
        name,
        r,
        list(map(len, P)),
        "masks verified",
        len(masks),
        "marks",
        len(masks) // 2,
        "rows",
        sum(map(len, P)) - 1,
    )
    if r == 1:
        print(
            "degree table",
            [[sum(min(3, len(x)) == t for x in rank) for t in (1, 2, 3)] for rank in P[6:]],
        )
    return P


def splice(P, Q, R, r):
    X = len(P[-1])
    Y = len(P[-2]) if len(P) > 1 else 0
    T = P[-1]
    TT = transpose(T, Y)
    for k in range(len(Q) - 1):
        first = len(Q[k]) * X
        top = [
            tuple(a * X + x for a in row)
            + (tuple(first + y for y in T[x]) if k % 2 and i == 0 else ())
            for i, row in enumerate(Q[k + 1])
            for x in range(X)
        ]
        bottom = [
            (tuple(TT[y]) if k % 2 == 0 and i == 0 else ())
            + tuple(first + b * Y + y for b in row)
            for i, row in enumerate(R[k])
            for y in range(Y)
        ]
        P.append(top + bottom)


def check(P, r):
    counts = sum(incidence(a, b, r) for a, b in zip(P, P[1:]))
    p = list(map(len, P))
    # Use exact coefficients of inverse C, from log derivative
    inv = [F(1)]
    for n in range(1, len(p)):
        inv.append(-sum((r * j + (j % 2 == 0)) * inv[n - j] for j in range(1, n + 1)) / n)
    q = [sum(p[j] * inv[n - j] for j in range(n + 1)) for n in range(len(p))]
    assert min(q) >= 0
    g = [p[0]] + [b - a for a, b in zip(p, p[1:])]
    for n in range(len(p) - 3):
        if r == 1:
            assert g[n + 3] - g[n] >= q[n + 3] + q[n + 1] - q[n] / 3 + F(7, 15) * sum(q[:n])
    for m in range(1, len(P)):
        threads = sum(len(b) == 1 and len(P[m - 1][b[0]]) <= 1 for b in P[m])
        for N in range(m + 1 + (r == 1), len(P)):
            assert g[N] >= threads
    print(
        "r",
        r,
        "rank",
        len(P) - 1,
        "vertices",
        sum(p),
        "nonzero upper pairs",
        counts,
        "all rank pair counts checked by sparsity",
        sum(a * (a + 1) // 2 for a in p[:-1]),
        "final sizes",
        p[-4:],
    )
    return p


def long_check(Q, R, r):
    p = [1]
    span = len(Q) - 1
    for j in range(300):
        x = p[-1]
        y = p[-2] if len(p) >= 2 else 0
        p.extend(len(a) * x + len(b) * y for a, b in zip(Q[1:], R))
        v = sum((-1) ** i * comb(r + 1, i) * p[-1 - i] for i in range(r + 2))
        assert v == (-x if r == 1 else -3 * x + 2 * y)
        assert v <= -(len(Q[-1]) ** j)
    for k in range(1, 101):
        p = [p[0]] + [b - a for a, b in zip(p, p[1:])]
        if k <= r:
            assert all(v >= i // 2 for i, v in enumerate(p))
        if k > r:
            assert min(p[-span:]) < 0 < max(p[-span:])
            assert [(v > 0) - (v < 0) for v in p[-span:]] == [
                (v > 0) - (v < 0) for v in p[-2 * span : -span]
            ]
    print("r", r, "checked 300 transfers, 100 orders")


if __name__ == "__main__":
    for r in (1, 2):
        Q, R = marked("Q", r), marked("R", r)
        P = [[()]]
        for _ in range(2):
            splice(P, Q, R, r)
        p = check(P, r)
        for pre in (Q[:5], R[:6]):
            splice(pre, Q, R, r)
            check(pre, r)
        long_check(Q, R, r)
