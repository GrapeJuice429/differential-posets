#!/usr/bin/env python3
"""Rebuild the minimum odd-torsion example. Use --smith for an optional FLINT check."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations

from verify import bottom, differential, invariants, require


def build():
    lines, edge_ids, stars = bottom(12)

    def edge(i, j):
        return edge_ids[tuple(sorted((i % 12, j % 12)))]

    positives = (1, 2, 3, 4, 5, 8, 10)
    negatives = (6, 7, 9, 11)
    four = (1, 5, 6, 9)
    triples = [(6, 7, 11), (1, 2, 8), (3, 5, 8), (4, 5, 10), (1, 3, 4)]
    first = {(1, 2, 8), (3, 6), (4, 7), (10, 9), (5, 11)}
    second = {(3, 5, 8), (2, 6), (1, 7), (4, 9), (10, 11)}
    local = [(j, k) for j in positives for k in negatives
             if j not in four or k not in four] + triples + [four]
    require(first.isdisjoint(second), 'overlap at a private slot')
    for row in [first, second]:
        require(sorted(x for part in row for x in part) == list(range(1, 12)),
                'offset partition')
    left = set(combinations(range(1, 12), 2))
    for part in local:
        for j, k in combinations(sorted(part), 2):
            left.remove((j, k))
    require(sorted(left) == [(1, 10), (2, 3), (2, 4), (2, 5), (2, 10),
                             (3, 10), (4, 8), (7, 9), (8, 10), (9, 11)], 'missing pairs')
    degrees = Counter(x for part in local for x in part)
    require(tuple(degrees[j] for j in range(1, 7)) == (5, 5, 6, 6, 5, 7), 'first end')
    require(tuple(degrees[12-j] for j in range(1, 7)) == (8, 5, 6, 6, 8, 7), 'second end')

    rows, labels = [], {}
    for i, star in enumerate(stars):
        a, b = [x for x in star if len(lines[x]) == 1]
        for j in range(1, 12):
            value = (-1)**i * (1 if j in positives else -1)
            require(labels.setdefault(edge(i, i+j), value) == value, 'label conflict')
        for part in local:
            private = (a,) if part in first else (b,) if part in second else ()
            rows.append(tuple(edge(i, i+j) for j in part) + private)
        rows += [(a, b)] + [(a,), (b,)] * 7
    require(len(rows) == 12*45, 'local block count')
    triangles = {(0, 4, 8), (0, 1, 10), (0, 2, 4), (0, 2, 5)}
    orbit = {tuple(sorted((i+x) % 12 for x in t)) for i in range(12) for t in triangles}
    require(len(orbit) == 40, 'triangle count')
    require({t[1:] for t in orbit if t[0] == 0} == left, 'triangle coverage')
    extra = [tuple(edge(i, j) for i, j in combinations(t, 2)) for t in sorted(orbit)]
    counts = Counter(x for part in extra for x in part)
    require(tuple(counts[edge(0, j)] for j in range(1, 7)) == (1, 4, 2, 2, 1, 0),
            'triangle multiplicities')
    rows.extend(extra)
    require(all(sum(labels.get(x, 0) for x in row) % 3 == 0 for row in rows), 'witness')
    require(sum(x*x for x in labels.values()) == 66, 'squared norm')
    differential(12, lines, rows)
    result = invariants(len(lines), rows)
    require(result == ((3,), (3, 3)), 'invariant factors')
    print('Sizes', (1, 12, len(lines), len(rows)), 'T', result[0], 'G', result[1])
    return lines, rows


def direct_smith(lines, rows):
    from flint import fmpz_mat
    C = fmpz_mat(len(rows), len(lines))
    for i, row in enumerate(rows):
        for j in row:
            C[i, j] = 1
    for A, factors, zeros in [(C, [3], 0), (C*C.transpose(), [3, 3], 490)]:
        D = A.snf()
        diagonal = [abs(int(D[i, i])) for i in range(min(A.nrows(), A.ncols()))]
        require([x for x in diagonal if x > 1] == factors, 'direct Smith factors')
        require(diagonal.count(0) == zeros, 'zero entries')
        print('Direct Smith', (A.nrows(), A.ncols()), 'nonunit factors', factors, 'zeros', zeros)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--smith', action='store_true', help='compute direct integer Smith forms')
    args = parser.parse_args()
    data = build()
    if args.smith:
        direct_smith(*data)
    print('All checks passed.')
