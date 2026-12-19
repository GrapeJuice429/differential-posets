"""Independent ordinary special-point test with a plane of order 7."""

from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from sympy import Matrix, ZZ, diag, zeros
from sympy.matrices.normalforms import smith_normal_form, hermite_normal_form


def group(g):
    return (g // 2, g % 2)


def add(*A):
    return 2 * (sum(x // 2 for x in A) % 4) + sum(x % 2 for x in A) % 2


def neg(a):
    return (-a // 2 * 2 + a % 2) % 8 if a % 2 == 0 else (-(a // 2) * 2 + a % 2) % 8


def validate(rows, size):
    pairs = Counter(tuple(sorted(edge)) for row in rows for edge in combinations(row, 2))
    assert len(pairs) == size * (size - 1) // 2 and set(pairs.values()) == {1}
    assert set(sum((list(r) for r in rows), [])) == set(range(size))


def core(t):
    # C4 x C2
    L = range(1, 8)
    T = range(t)

    def v(a, i):
        return (a - 1) * t + i

    def mid(i, j):
        return (i + j) * pow(2, -1, t) % t

    rows = set()

    def put(*r):
        rows.add(tuple(sorted(r)))

    for i in T:
        put(*(v(a, i) for a in L))
    for a in L:
        for i, j in product(T, repeat=2):
            if i != j:
                put(v(a, i), v(neg(a), j))
    for a, b, c in combinations_with_replacement(L, 3):
        if add(a, b, c):
            continue
        assert a != c
        if b == c:
            a, c = c, a
        for i, j in product(T, repeat=2):
            if i != j:
                put(v(a, i), v(b, j), v(c, mid(i, j)))
    outside = range(7 * t, 8 * t - 7)
    for d, h in enumerate(outside, 1):
        for i in T:
            j = (i + d) % t
            for r in [
                (v(2, i), v(6, j)),
                (v(3, i), v(7, j)),
                (v(1, i), v(4, j), v(5, mid(i, j))),
            ]:
                rows.remove(tuple(sorted(r)))
                put(h, *r)
    put(*outside)
    validate(rows, 8 * t - 7)
    return list(rows)


def ordinary():
    # PG(2,7), points agree with lines by coefficients
    P = (
        [(1, a, b) for a, b in product(range(7), repeat=2)]
        + [(0, 1, a) for a in range(7)]
        + [(0, 0, 1)]
    )
    plane = [
        [i for i, p in enumerate(P) if sum(x * y for x, y in zip(c, p)) % 7 == 0] for c in P
    ]
    assert all(len(r) == 8 for r in plane)
    validate(plane, 57)
    rows = [tuple(x + b for x in r) for r in plane for b in (0, 57)]
    for i, j in product(range(57), repeat=2):
        k = (j - i) % 57
        rows.append((i, j + 57) + ((114 + k,) if k < 15 else ()))
    rows.append(tuple(range(114, 129)))
    validate(rows, 129)
    return rows


def factors(n):
    return [
        [(j, n - 1)] + [((j + i) % (n - 1), (j - i) % (n - 1)) for i in range(1, n // 2)]
        for j in range(n - 1)
    ]


def directed(F, G):
    a = {}
    b = {}
    seen = set()
    for j, M in enumerate((F, G)):
        for i, k in M:
            (a, b)[j][i] = k
            (a, b)[j][k] = i
    for i in a:
        if i in seen:
            continue
        j = i
        while j not in seen:
            seen.update([j, a[j]])
            yield (j, a[j]), (a[j], b[a[j]])
            j = b[a[j]]
        assert i == j


def make(a=3):
    n = 126
    t = 17
    r = 128
    m = r * (r + 3) // 2
    lines = list(combinations(range(r), 2)) + [(i,) for i in range(r) for _ in range(2)]
    E = {e: j for j, e in enumerate(lines) if len(e) == 2}

    def edge(i, j):
        return E[tuple(sorted((i, j)))]

    stars = [set() for i in range(r)]
    for k, l in enumerate(lines):
        for i in l:
            stars[i].add(k)
    F = factors(n)
    slots = [[None] * 119 for _ in range(n)] + [[], []]
    labels = {}
    for k in range(119):
        for i, j in F[k]:
            x = edge(i, j)
            slots[i][k] = slots[j][k] = x
            labels[x] = k // t + 1
    s = (a - 1) * t + 2
    b = (neg(a) - 1) * t + 3
    for pair in list(directed(F[s], F[b]))[:57]:
        for (i, j), k in zip(pair, [s, b]):
            g = labels.pop(edge(i, j))
            slots[i][k] = edge(i, n)
            slots[j][k] = edge(j, n + 1)
            labels[edge(i, n)] = labels[edge(j, n + 1)] = g
    for p in (126, 127):
        slots[p] = sorted((x for x in stars[p] if x in labels), key=lambda x: labels[x] != a)
    for i in range(r):
        slots[i].extend(sorted(stars[i] - set(slots[i])))
        assert set(slots[i]) == stars[i] and len(slots[i]) == 129
    X = core(17)
    Y = ordinary()
    counts = Counter()
    groups = []
    for i in range(r):
        fr = slots[i]
        local = [tuple(fr[x] for x in row) for row in (X if i < n else Y)]
        groups.append(local)
        for row in local:
            assert add(*(labels.get(z, 0) for z in row)) == 0
            counts.update(row)
    singleton = []
    for x, l in enumerate(lines):
        gap = 128 + len(l) - counts[x]
        assert gap == 0 if x in labels else gap > 0
        singleton.extend([(x,)] * gap)
    allbut = [row for group in groups[1:] for row in group] + singleton
    print(
        "a",
        group(a),
        "prefix",
        (1, 128, len(lines), len(allbut) + len(X)),
        "singleton",
        len(singleton),
    )
    for kill in [(), (2,), (1,), (2, 1)]:
        u = slots[0][:]
        for i, g in enumerate(kill):
            A = next(h for h in range(1, 8) if add(h, g))
            B = add(A, g)
            j = (A - 1) * 17 + 6 + i
            k = (B - 1) * 17 + 6 + i
            u[j], u[k] = u[k], u[j]
        rows = [tuple(u[x] for x in row) for row in X] + allbut
        keep = [i for i, g in enumerate((2, 1)) if g not in kill]
        for z in rows:
            if len(z) < 2:
                continue
            l = group(add(*(labels.get(x, 0) for x in z)))
            assert all(l[i] == 0 for i in keep)
        lift = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (-1, 0), (-1, -1)]
        B = Matrix(2, 2, lambda i, j: sum(lift[g][i] * lift[g][j] for g in labels.values()))
        W = Matrix(lift[1:])
        y = Matrix(lift[a])
        assert B == (W.T * W) * (n * t // 2) + 114 * y * y.T
        D = diag(4, 2).extract(keep, keep)
        B = B.extract(keep, keep)
        expected = snf(D.row_join(-B).col_join(zeros(len(keep)).row_join(D))) if keep else ()
        actual = reduce(m, rows)
        assert actual == (snf(D), expected), (actual, snf(D), expected)
        print("kill", kill, "Gram", B.tolist(), "T,G", actual, flush=True)


def snf(D):
    if not D.rows:
        return ()
    return tuple(abs(int(x)) for x in smith_normal_form(D, domain=ZZ).diagonal() if abs(x) > 1)


def reduce(m, rows):
    # Small quotient from pair eliminations. HNF/SNF done by SymPy.
    dead = {q[0] for q in rows if len(q) == 1}
    par = list(range(m))
    sign = [1] * m

    def root(i):
        if i != par[i]:
            k = par[i]
            par[i] = root(k)
            sign[i] *= sign[k]
        return par[i]

    for row in rows:
        live = [i for i in row if i not in dead]
        if len(live) == 2:
            a, b = live
            j, k = root(a), root(b)
            if j != k:
                par[j] = k
                sign[j] = -sign[a] * sign[b]
    z = Counter(root(i) for i in range(m) if i not in dead)
    idx = {k: j for j, k in enumerate(z)}
    b = len(z)
    R = set()
    for row in rows:
        c = [0] * b
        for i in row:
            if i not in dead:
                c[idx[par[i]]] += sign[i]
        R.add(tuple(c))
    H = hermite_normal_form(Matrix(list(R)).T)
    J = H.row_join(-diag(*z.values())).col_join(zeros(b).row_join(H.T))
    return snf(H), snf(J)


if __name__ == "__main__":
    for a in [3, 1]:
        make(a)
