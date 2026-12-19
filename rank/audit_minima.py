"""Separate finite min search based on a global choice per clique."""

import networkx as nx
from ortools.sat.python import cp_model as cp
from fractions import Fraction as F
from itertools import combinations
from collections import Counter, defaultdict
from functools import cache
from math import ceil, floor


def rational(r, n):
    # Young coefficients by logarithmic derivative, explicit C via logarithmic derivative
    y = [1]
    c = [F(1)]
    for m in range(1, n + 1):
        y.append(
            r
            * sum(
                y[m - j] * sum(d for d in range(1, j + 1) if j % d == 0)
                for j in range(1, m + 1)
            )
            // m
        )
        c.append(sum(c[m - j] * (r * j + (j % 2 == 0)) for j in range(1, m + 1)) / m)
    answers = []

    # Keep running sums for every affected future rank instead of updating q.
    def grow(prefix, future):
        m = len(prefix)
        if m == n:
            answers.append(prefix)
            return
        low = max(y[m], ceil(future[m]))
        if future[-1] + (low - future[m]) * c[n - m] > y[n] - 1:
            return
        high = floor((y[n] - 1 - future[n]) / c[n - m] + future[m])
        for x in range(low, high + 1):
            nexts = future.copy()
            for l in range(m, n + 1):
                nexts[l] += (x - future[m]) * c[l - m]
            grow(prefix + (x,), nexts)

    if c[n] <= y[n] - 1:
        grow((1,), c.copy())
    return answers, y


class Collect(cp.CpSolverSolutionCallback):
    def __init__(self, blocksets, flags, free):
        super().__init__()
        self.rows = []
        self.blocksets = blocksets
        self.flags = flags
        self.free = free

    def on_solution_callback(self):
        self.rows.append(
            tuple(b for b, x in zip(self.blocksets, self.flags) if self.Value(x))
            + tuple((j,) for j, x in enumerate(self.free) for _ in range(self.Value(x)))
        )


stats = Counter()


@cache
def extensions(r, rows, cap):
    G = nx.Graph()
    G.add_nodes_from(range(len(rows)))
    siblings = defaultdict(list)
    for v, row in enumerate(rows):
        for w in row:
            G.add_edges_from((v, u) for u in siblings[w])
            siblings[w].append(v)
    degrees = [len(row) + r for row in rows]
    # Each covered vertex contributes 1/k for each block of size k.
    lower = F(0)
    for i, d in enumerate(degrees):
        avg, f = divmod(G.degree[i], d)
        lower += F(d - f, 1 + avg) + F(f, 2 + avg)
    if lower > cap:
        stats["balanced"] += 1
        return []
    # Binary variable for every nonsingleton clique, exact edge partition, integer singleton count.
    sets = [tuple(sorted(B)) for B in nx.enumerate_all_cliques(G) if len(B) >= 2]
    model = cp.CpModel()
    flags = [model.NewBoolVar("b") for _ in sets]
    free = [model.NewIntVar(0, d, "f") for d in degrees]
    hit = defaultdict(list)
    cover = defaultdict(list)
    for b, x in zip(sets, flags):
        for edge in combinations(b, 2):
            hit[edge].append(x)
        for i in b:
            cover[i].append(x)
    assert len(hit) == G.number_of_edges()
    for es in hit.values():
        model.AddExactlyOne(es)
    for i, d in enumerate(degrees):
        model.Add(sum(cover[i]) + free[i] == d)
    model.Add(sum(flags + free) <= cap)
    solver = cp.CpSolver()
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.num_search_workers = 1
    collector = Collect(sets, flags, free)
    result = solver.Solve(model, collector)
    assert result in (cp.INFEASIBLE, cp.OPTIMAL)
    stats["cp"] += 1
    stats["choices"] += len(collector.rows)
    return collector.rows


def verify(r, n):
    cand = []
    end = Counter()
    for i in range(1, n + 1):
        a, y = rational(r, i)
        cand += a
    print("r", r, "numerical candidates", Counter(map(len, cand)), flush=True)

    def visit(rows, prev, active):
        i = len(prev)
        allowed = {a[i] for a in active if len(a) > i}
        if any(len(a) == i for a in active):
            end[i] += 1
        ceiling = max(allowed | {y[i] - 1})
        for out in extensions(r, rows, ceiling):
            assert len(out) >= y[i], (r, prev, len(out))
            if len(out) in allowed:
                visit(
                    out,
                    prev + (len(out),),
                    [a for a in active if len(a) > i and a[i] == len(out)],
                )

    visit(((),), (1,), cand)
    assert (len(cand), sum(end.values())) == {1: (563, 44), 2: (3, 1119)}[r]
    print("r", r, "constructed prefixes", end, stats, flush=True)
    stats.clear()
    extensions.cache_clear()


if __name__ == "__main__":
    verify(1, 17)
    verify(2, 7)
