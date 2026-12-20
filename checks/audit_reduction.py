"""Independent finite examples of realization.tex; no project modules or data files used."""

from collections import Counter, deque
from itertools import combinations
from math import prod
from random import Random

from flint import fmpz_mat


def invariants(mat):
    sm = mat.snf()
    return tuple(int(sm[i, i]) for i in range(min(sm.nrows(), sm.ncols())) if sm[i, i] > 1)


def basis(rows, m):
    if not m:
        return fmpz_mat(0, 0)
    a = fmpz_mat(sorted({tuple(row) for row in rows if any(row)}))
    h = a.hnf()
    assert h.nrows() >= m and h.ncols() == m
    b = fmpz_mat(h.tolist()[:m])
    assert b.det() != 0
    return b


def compressed(rows, m):
    """Rows are lists of (column, integer coefficient), omitting zeros."""
    pinned = set()
    adjacency = [set() for _ in range(m)]
    for row in rows:
        if len(row) == 1 and row[0][1] == 1:
            pinned.add(row[0][0])
        if len(row) == 2 and all(x[1] == 1 for x in row):
            i, j = (x[0] for x in row)
            adjacency[i].add(j)
            adjacency[j].add(i)
    projection = {}
    weights = []
    for root in [*sorted(pinned), *range(m)]:
        if root in projection:
            continue
        dead = root in pinned
        u = len(weights)
        if not dead:
            weights.append(0)
        projection[root] = (u, 0 if dead else 1)
        q = deque([root])
        while q:
            v = q.popleft()
            if not dead:
                weights[u] += 1
            for w in sorted(adjacency[v]):
                if w in projection:
                    continue
                projection[w] = (u, -projection[v][1])
                q.append(w)
    n = len(weights)
    if not n:
        return (), (), 0

    def reduced():
        for row in rows:
            y = [0] * n
            for i, a in row:
                j, b = projection[i]
                if b:
                    y[j] += a * b
            if any(y):
                yield y

    S = basis(reduced(), n)
    pres = fmpz_mat(2 * n, 2 * n)
    for i in range(n):
        pres[i, n + i] = -weights[i]
        for j in range(n):
            pres[i, j] = S[j, i]
            pres[n + i, n + j] = S[i, j]
    assert pres.det() == S.det() ** 2
    return invariants(S), invariants(pres), n


def direct(rows, m, full=False):
    C = fmpz_mat(len(rows), m)
    for i, row in enumerate(rows):
        for j, c in row:
            C[i, j] = c
    b = basis(C.tolist(), m)
    out = invariants(b), invariants(b * b.transpose())
    if full:
        assert out == (invariants(C), invariants(C * C.transpose()))
    return out


def random_test():
    rand = Random(6070307)
    tested = 0
    sizes = Counter()
    for m in range(1, 8):
        for _ in range(100):
            rows = []
            for k in range(rand.randint(m, m + 4)):
                row = []
                for i in range(m):
                    c = rand.choice([0, 0, 0, 0, 1, 1, 1, -1, -3, 2])
                    if c:
                        row.append((i, c))
                rows.append(row)
            for k in range(rand.randint(0, m)):
                rows.append([(i, 1) for i in rand.sample(range(m), rand.randint(1, min(m, 2)))])
            C = fmpz_mat(len(rows), m)
            for i, row in enumerate(rows):
                for j, c in row:
                    C[i, j] = c
            if C.rank() < m:
                continue
            t, g, b = compressed(rows, m)
            assert (t, g) == direct(rows, m, full=True)
            assert prod(g) == prod(t) ** 2
            tested += 1
            sizes[b] += 1
    print(
        "Random and degenerate forests vs direct Smith forms",
        tested,
        "retained ranks",
        sorted(sizes.items()),
    )


def e(i, j):
    return tuple(sorted([i, j]))


def pv(i):
    return [(-1, i), (-2, i)]


def slots(r):
    return [*combinations(range(r), 2), *(v for i in range(r) for v in pv(i))]


def verify(r, title, blocks, t, g, labels, expected=None, critical=None, full=False):
    V = slots(r)
    ids = {v: i for i, v in enumerate(V)}
    m = len(V)
    assert m == r * (r - 1) // 2 + 2 * r
    lines = [set(v) & set(range(r)) for v in V]
    assert all(len(z) in (1, 2) for z in lines)
    stars = [[j for j, y in enumerate(lines) if i in y] for i in range(r)]
    assert all(len(s) == r + 1 for s in stars)
    assert all(len(set(stars[i]) & set(stars[j])) == 1 for i, j in combinations(range(r), 2))
    rows = []
    need = Counter(pair for star in stars for pair in combinations(star, 2))
    for b in blocks:
        v = sorted(ids[u] for u in b)
        assert v and len(v) == len(set(v))
        for pair in combinations(v, 2):
            assert need.pop(pair, None) == 1, (title, b, pair)
        rows.append([(j, 1) for j in v])
    assert not need
    reps = Counter(j for row in rows for j, _ in row)
    for j in range(m):
        k = r + len(lines[j]) - reps[j]
        assert k >= 0, (title, j, k)
        rows.extend([[(j, 1)]] * k)
    M = len(rows)
    assert expected is None or (m, M) == expected, (title, m, M, expected)
    if labels:
        ds, values = labels
        assert set(values.values()) >= {
            tuple(int(i == j) for i in range(len(ds))) for j in range(len(ds))
        }
        w = [values.get(v, (0,) * len(ds)) for v in V]
        assert all(
            sum(c * w[j][i] for j, c in row) % d == 0 for row in rows for i, d in enumerate(ds)
        )
        assert all(sum(w[j][i] for j in s) % d == 0 for s in stars for i, d in enumerate(ds))
        numerator = [[sum(y[i] * y[j] for y in w) for i in range(len(ds))] for j in range(len(ds))]
        q = fmpz_mat(2 * len(ds), 2 * len(ds))
        for i, d in enumerate(ds):
            q[i, i] = q[len(ds) + i, len(ds) + i] = d
            for j in range(len(ds)):
                q[j, i + len(ds)] = -numerator[i][j]
        assert invariants(q) == g and prod(t) == prod(ds)
    else:
        numerator = []
    t0, g0, n = compressed(rows, m)
    assert (t0, g0) == (t, g), (title, (t0, g0), (t, g))
    if m <= 160:
        assert direct(rows, m, full=full) == (t, g)
    if critical:
        a = [sum(1 << j for j, _ in row) for row in rows]
        K = fmpz_mat(M, M)
        pivots = {}
        for i, x in enumerate(a):
            mask = 0
            for j, y in enumerate(a):
                v = (3 * r if i == j else 0) - (x & y).bit_count()
                K[i, j] = v
                mask |= (v & 1) << j
            while mask:
                w = mask.bit_length()
                if w not in pivots:
                    pivots[w] = mask
                    break
                mask ^= pivots[w]
        assert K.rank() == M - 1 and M - 1 - len(pivots) == critical
    print(
        title,
        "ranks",
        (1, r, m, M),
        "T",
        t,
        "G",
        g,
        "compressed",
        n,
        "numerator",
        numerator,
        "critical 2-rank",
        critical,
        flush=True,
    )
    return numerator


def family(s, outside, quartets, special=None):
    assert len(s) % 2 == 0
    repl = [frozenset(q) for q in quartets]
    assert all(len(q) == 4 for q in repl)
    if not s:
        return [outside]
    marks = set().union(*repl)
    u = [x for q in quartets for x in q] + sorted(set(s) - marks)
    assert len(u) == len(s) and set(u) == set(s)
    F = {
        frozenset(pair): list(pair)
        for pair in combinations(s, 2)
        if not any(q.issuperset(pair) for q in repl)
    }
    F.update({q: list(q) for q in repl})
    if special == "high":
        A = [*quartets[0], u[-2]]
        B = [*quartets[1], u[-1]]
        rounds = [[(A[i], B[(i + k) % 5]) for i in range(5)] for k in range(3)]
    elif special == "low":
        rounds = [[(u[i], u[4 + (i + k) % 4]) for i in range(4)] for k in range(4)]
        rounds.append([u[:4], u[4:6], u[6:8]])
    else:
        n = len(u) - 1
        rounds = []
        for k in range(n):
            if repl and k in [1, 2, 4, 5]:
                continue
            row = [
                (u[i], u[j])
                for i, j in combinations(range(n), 2)
                if (i + j) % n == k and not (repl and j < 4)
            ]
            row.append((u[k * pow(2, -1, n) % n], u[-1]))
            if repl and k == 3:
                row.append(u[:4])
            rounds.append(row)
    assert len(rounds) >= len(outside)
    for o, round_ in zip(outside, rounds):
        assert Counter(x for b in round_ for x in b) == Counter(s)
        for pair in round_:
            target = F[frozenset(pair)]
            assert len(target) == len(pair)
            target.append(o)
    return [*F.values(), outside]


def binary(r, mode="regular", n=None):
    n = r if n is None else n
    h = r // 4 + 1
    live = set(range(n))
    blocks = []
    weights = {}
    for i in range(r):
        quartets = []
        special = None

        def edges(J, i=i):
            return [e(i, j) for j in J]

        if mode == "directed":
            live = set()
            designated = edges([j for j in range(r) if (j - i) % r not in [0, 1]])
        elif mode == "regular":
            designated = edges(
                [((i if i < n else 0) + a) % n for a in [*range(1, h + 1), *range(-h, 0)]]
            )
        elif mode == "ten":
            designated = edges([(i + a) % 10 for a in [1, 2, 3, 4, -1, -2, -3, -4]])
            quartets = [designated[:4]]
        elif mode == "mixed":
            t = r // 4
            b = t + 1
            if i < b:
                quartets = [edges([b + (i + k) % b for k in range(4)])]
                designated = quartets[0] + edges(range(2 * b, r))
            elif i < 2 * b:
                designated = edges([(i - k) % b for k in range(4)] + list(range(2 * b, r)))
            else:
                designated = edges(range(2 * b))
        elif mode == "highlow":
            if i < 6:
                special = "high"
                high = edges(j for j in range(6) if j // 2 != i // 2)
                quartets = [high, edges([6 + i // 2, 9, 10, 11])]
                designated = high + edges(range(6, 12))
            else:
                designated = edges([*range(6), 6 + (i - 1) % 6, 6 + (i + 1) % 6])
                if i < 9:
                    special = "low"
                    quartets = [edges([j for j in range(6) if j // 2 != i - 6])]
        rest = sorted({e(i, j) for j in range(r) if j != i} - set(designated)) + pv(i)
        local = family(designated, rest, quartets, special)
        if r == 8:
            assert len(local) == 16
            assert all(sum(v in b for b in local) == 5 for v in designated)
            assert all(sum(v in b for b in local) == 4 for v in rest)
        blocks.extend(local)
        if i in live:
            weights.update({x: (1,) for x in designated})
    w = len(weights)
    q = verify(
        r,
        f"{r}-{mode}-{n}",
        blocks,
        (2,) if w else (),
        (4,) if w % 2 else ((2, 2) if w else ()),
        ((2,), weights) if w else None,
        {8: (44, 216), 16: (152, 1328)}.get(r, (90, 600) if mode == "highlow" else None),
        {0: 171, 24: 173, 21: 172}.get(w) if r == 8 else None,
        full=r == 8,
    )
    if w:
        assert q == [[w]] and r * w % 8 == 0
    return w


def ternary():
    P = {1, 2, 3, 4, 5, 8, 10}
    M = {6, 7, 9, 11}
    Q = {1, 5, 6, 9}
    base = (
        [Q]
        + [{a, b} for a in P for b in M if not {a, b} <= Q]
        + [{6, 7, 11}, {1, 2, 8}, {3, 5, 8}, {4, 5, 10}, {1, 3, 4}]
    )
    rows = [
        [{1, 2, 8}, {3, 6}, {4, 7}, {10, 9}, {5, 11}],
        [{3, 5, 8}, {2, 6}, {1, 7}, {4, 9}, {10, 11}],
    ]
    assert [sum(i in b for b in base) for i in range(1, 7)] == [5, 5, 6, 6, 5, 7]
    assert [sum(12 - i in b for b in base) for i in range(1, 7)] == [8, 5, 6, 6, 8, 7]
    assert {ij for ij in combinations(range(1, 12), 2) if not any(set(ij) <= b for b in base)} == {
        (1, 10),
        (2, 3),
        (2, 4),
        (2, 5),
        (2, 10),
        (3, 10),
        (4, 8),
        (7, 9),
        (8, 10),
        (9, 11),
    }
    blocks = []
    values = {}
    for i in range(12):
        for a in range(1, 12):
            v = e(i, (i + a) % 12)
            w = ((-1) ** i * (1 if a in P else -1),)
            assert values.setdefault(v, w) == w
        for b in base:
            blocks.append(
                [e(i, (i + a) % 12) for a in b] + [pv(i)[j] for j in range(2) if b in rows[j]]
            )
        blocks.append(pv(i))
    tris = {
        tuple(sorted((x + i) % 12 for x in z))
        for z in [(0, 4, 8), (0, 1, 10), (0, 2, 4), (0, 2, 5)]
        for i in range(12)
    }
    assert len(tris) == 40
    triangles = [list(combinations(v, 2)) for v in tris]
    assert [sum((0, i) in b for b in triangles) for i in range(1, 7)] == [1, 4, 2, 2, 1, 0]
    assert all(len({values[v] for v in b}) == 1 for b in triangles)
    assert verify(
        12, "ternary", blocks + triangles, (3,), (3, 3), ((3,), values), expected=(90, 580)
    ) == [[66]]


if __name__ == "__main__":
    random_test()
    assert [binary(8, "directed"), binary(8), binary(8, n=7)] == [0, 24, 21]
    assert binary(10, "ten") == 40
    assert binary(12) == 48 and binary(12, "highlow") == 54
    ternary()
    assert [binary(16, n=n) for n in range(11, 15)] == [55, 60, 65, 70]
    for r in range(14, 35, 2):
        if r % 4 == 2:
            assert binary(r, "mixed") == 4 * (r // 4 + 1) ** 2
        else:
            assert binary(r) == r * (r // 4 + 1)
            if r % 8 == 0:
                assert binary(r, n=2 * (r // 4 + 1) + 1) % 2 == 1
    print("PASS binary and ternary examples, random forests and Smith forms")
