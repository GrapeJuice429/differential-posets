#!/usr/bin/env python3
"""Check finite Young rank minima using exact arithmetic and exhaustive search.

Requires only Python 3.9 or newer. Each rank is a tuple of nonempty predecessor
sets, except for the minimum, represented by a single empty set. Distinct vertices
are allowed to have the same singleton predecessor.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import ceil, factorial, floor, lcm
import sys


def young_sizes(r, n):
    """Coefficients of product_{j>=1} (1-t^j)^(-r) through degree n."""
    sizes = [1] + [0] * n
    for j in range(1, n + 1):
        for _ in range(r):
            for i in range(j, n + 1):
                sizes[i] += sizes[i - j]
    return sizes


def candidates(r, n):
    """Rank prefixes that could precede a first deficit at n, using p=c*q."""
    bound = young_sizes(r, n)
    counts = [1, r]
    for j in range(2, n + 1):
        counts.append(r * (counts[-1] + (j - 1) * counts[-2]))
    c = [Fraction(a * a, r**i * factorial(i)) for i, a in enumerate(counts)]

    def visit(p, q):
        j = len(p)
        remaining = bound[n] - 1 - sum(c[n-i]*x for i, x in enumerate(q))
        if remaining < 0:
            return
        if j == n:
            yield p
            return
        prior = sum(c[j-i]*x for i, x in enumerate(q))
        # q_j = p_j - prior >= 0 and c_{n-j} q_j <= remaining.
        lo = max(bound[j], ceil(prior))
        hi = floor(prior + remaining / c[n-j])
        for val in range(lo, hi + 1):
            yield from visit(p + (val,), q + (val - prior,))

    yield from visit((1,), (Fraction(1),))


def adjacency(level):
    """Two vertices are neighbors when they have a common predecessor."""
    graph = [set() for _ in level]
    seen = {}
    for v, row in enumerate(level):
        for y in row:
            for w in seen.get(y, []):
                graph[v].add(w)
                graph[w].add(v)
            seen.setdefault(y, []).append(v)
    return graph


def cliques(graph, prefix=(), choices=None):
    """All cliques of order at least three, including nonmaximal ones."""
    if choices is None:
        choices = set(range(len(graph)))
    if len(prefix) >= 3:
        yield prefix
    while choices and len(prefix) + len(choices) >= 3:
        v = min(choices)
        choices.remove(v)
        yield from cliques(graph, prefix + (v,), choices & graph[v])


def local_patterns(v, neighbors, slots, blocks, incident, scale):
    """Every partition of v's incident edges into the required number of blocks.

    A bit set for a clique means it is chosen. Unmarked edges are pairs.
    Each block incident to v contributes scale divided by its cardinality.
    """
    fitting = {w: [] for w in neighbors}
    pieces = {}
    for j in incident:
        piece = set(blocks[j]) - {v}
        pieces[j] = piece
        for w in piece:
            fitting[w].append(j)
    widest = max((len(d) for d in pieces.values()), default=1)

    def split(unused, left, cost, mask):
        if len(unused) > widest * left:
            return
        if not unused:
            yield cost + left * scale, mask  # Fill unused slots by singletons.
            return
        w = min(unused)
        yield from split(unused - {w}, left - 1, cost + scale // 2, mask)
        for j in fitting[w]:
            if pieces[j] <= unused:
                yield from split(unused - pieces[j], left - 1,
                                 cost + scale // len(blocks[j]), mask | (1 << j))

    return sorted(split(neighbors, slots, 0, 0))


def compatible(domains, masks, budget):
    """Branch only after filtering costs and propagating clique choices."""
    while True:
        slack = budget - sum(d[0][0] for d in domains)
        if slack < 0:
            return
        must = forbidden = 0
        for d, mask in zip(domains, masks):
            lower, upper = d[0][1], 0
            for cost, selection in d:
                if cost > d[0][0] + slack:
                    break
                lower &= selection
                upper |= selection
            must |= lower
            forbidden |= mask ^ upper
        if must & forbidden:
            return
        reduced = []
        stable = True
        for d, mask in zip(domains, masks):
            if len(d) == 1:
                reduced.append(d)
                continue
            required = must & mask
            new = [pair for pair in d if pair[0] <= d[0][0] + slack
                   and not pair[1] & forbidden and pair[1] & required == required]
            if not new:
                return
            if len(new) < len(d):
                stable = False
            reduced.append(new)
        domains = reduced
        if stable:
            break
    sizes = [(len(d), i) for i, d in enumerate(domains) if len(d) > 1]
    if not sizes:
        yield must
        return
    _, i = min(sizes)
    for pattern in domains[i]:
        branch = domains[:i] + [[pattern]] + domains[i+1:]
        yield from compatible(branch, masks, budget)


def extensions(level, r, ceiling):
    graph = adjacency(level)
    slots = [len(row) + r for row in level]
    scale = lcm(*range(1, 2 + max(map(len, graph))))
    # Relax the clique constraints. At v the block sizes are positive integers
    # with fixed sum slots[v]+degree[v]. Balanced sizes minimize reciprocal sum.
    lower = 0
    for neighbors, u in zip(graph, slots):
        a, b = divmod(len(neighbors), u)
        lower += (u - b) * (scale // (a+1)) + b * (scale // (a+2))
    if lower > ceiling * scale:
        return

    blocks = list(cliques(graph))
    incident = [[] for _ in graph]
    for j, block in enumerate(blocks):
        for v in block:
            incident[v].append(j)
    masks = [sum(1 << j for j in ids) for ids in incident]
    domains = []
    total = 0
    for v, neighbors in enumerate(graph):
        d = local_patterns(v, neighbors, slots[v], blocks, incident[v], scale)
        if not d:
            return
        total += d[0][0]
        if total > ceiling * scale:
            return
        domains.append(d)
    for mask in compatible(domains, masks, ceiling * scale):
        rows = [block for j, block in enumerate(blocks) if mask >> j & 1]
        edges = {(v, w) for v, adj in enumerate(graph) for w in adj if v < w}
        for row in rows:
            for pair in combinations(row, 2):
                edges.remove(pair)
        rows.extend(sorted(edges))
        used = Counter(v for row in rows for v in row)
        for v, count in enumerate(slots):
            if used[v] > count:
                raise ArithmeticError("Excess incidence")
            rows.extend([(v,)] * (count - used[v]))
        if len(rows) > ceiling:
            raise ArithmeticError("Cost mismatch")
        yield tuple(rows)


def verify(r, limit):
    bound = young_sizes(r, limit)
    possible = [p for n in range(1, limit + 1) for p in candidates(r, n)]
    candidate_count = Counter(map(len, possible))
    counts = Counter()

    @lru_cache(maxsize=256)
    def options(level, maximum):
        return tuple(extensions(level, r, maximum))

    def search(level, i, active):
        # Check all possible locations of the first deficit in one search.
        # An active sequence of length i requests a final extension at rank i.
        if any(len(p) == i for p in active):
            counts[i] += 1
        longer = [p for p in active if len(p) > i]
        choices = {p[i] for p in longer}
        ceiling = max(choices, default=bound[i] - 1)
        for new in options(level, ceiling):
            if len(new) < bound[i]:
                raise ArithmeticError(f"Deficit found for r={r}, n={i}")
            if len(new) in choices:
                search(new, i + 1, [p for p in longer if p[i] == len(new)])

    if possible:
        search(((),), 1, possible)
    for n in range(1, limit + 1):
        print(f"r={r} n={n:2} candidates={candidate_count[n]:4} "
              f"last prefixes={counts[n]:5} no first deficit", flush=True)
    options.cache_clear()


if __name__ == '__main__':
    limits = tuple(map(int, sys.argv[1:])) or (17, 7)
    if len(limits) != 2:
        raise SystemExit("Usage: python verify_minima.py [rank_limit_1 rank_limit_2]")
    for parameter, limit in enumerate(limits, start=1):
        verify(parameter, limit)
