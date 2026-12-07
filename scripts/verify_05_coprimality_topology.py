#!/usr/bin/env python3
"""Replay the finite checks for Breakthrough 05 using only Python's standard library."""

from collections import Counter
from itertools import combinations
from math import gcd, isqrt


def prime(m):
    return m >= 2 and all(m % d for d in range(2, isqrt(m) + 1))


def graph(n):
    values = range(n * n + 1, n * n + 2 * n + 1)
    neighbors = [0] * len(values)
    for i, j in combinations(range(len(values)), 2):
        if gcd(values[i], values[j]) > 1:
            neighbors[i] |= 1 << j
            neighbors[j] |= 1 << i
    return values, neighbors


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def bfs(neighbors, root, allowed):
    frontier = reached = 1 << root
    while frontier:
        yield frontier
        adjacent = 0
        for vertex in indices(frontier):
            adjacent |= neighbors[vertex]
        frontier = adjacent & allowed & ~reached
        reached |= frontier


def laplacian_nullity(neighbors):
    """Factor L = BᵀB and compute rank(B) by binary incidence elimination.

    Every retained edge joins different components of the forest selected so far,
    so the selected rows are independent over ℝ as well as over F₂.
    An eliminated edge joins endpoints in the same forest component, so
    its oriented incidence row is an integer sum along the forest path.
    """
    pivots = {}
    for i, row in enumerate(neighbors):
        for j in indices(row >> (i + 1)):
            edge = (1 << i) | (1 << (j + i + 1))
            while edge:
                pivot = edge.bit_length() - 1
                if pivot not in pivots:
                    pivots[pivot] = edge
                    break
                edge ^= pivots[pivot]
    return len(neighbors) - len(pivots)


def check_full(n, values, neighbors):
    primes = {i for i, value in enumerate(values) if prime(value)}
    isolated = {i for i, row in enumerate(neighbors) if not row}
    assert isolated == primes, (n, 'isolated vertices', isolated, primes)
    composite = sum(1 << i for i in range(len(values)) if i not in primes)
    diameter = 0
    for i in indices(composite):
        layers = list(bfs(neighbors, i, composite))
        assert sum(layers) == composite, (n, 'composite component', values[i])
        diameter = max(diameter, len(layers) - 1)
        for level, layer in enumerate(layers):
            for j in indices(layer):
                assert level <= 1 + values[i] % 2 + values[j] % 2, (
                    n, 'parity distance', values[i], values[j], level
                )
    nullity = laplacian_nullity(neighbors)
    assert nullity == len(primes) + (n >= 2), (n, 'nullity', nullity)
    assert (nullity >= 2) == bool(primes), (n, 'spectral equivalence')
    if n == 9:
        i, j = (values.index(value) for value in (85, 91))
        layers = list(bfs(neighbors, i, composite))
        assert len(layers) == 4 and layers[3] & (1 << j), (n, 'distance-three witness')
    return len(primes), diameter, nullity


def check_cliques(n, values, neighbors):
    even = tuple(i for i, value in enumerate(values) if value % 2 == 0)
    # A size-n clique fills each consecutive pair. A right choice followed
    # immediately by a left choice selects consecutive vertices.
    maxima = set()
    for cut in range(n + 1):
        chosen = tuple(2 * i + (i >= cut) for i in range(n))
        if all(neighbors[i] & (1 << j) for i, j in combinations(chosen, 2)):
            maxima.add(chosen)
    expected = {even}
    if n == 1:
        expected.add((1,))
    if n == 3:
        expected.add(tuple(values.index(value) for value in (10, 12, 15)))
    assert maxima == expected, (n, 'maximum cliques', maxima)
    return len(maxima)


def check_prefixes(n, values, neighbors, cuts):
    composites = sum(1 << i for i, value in enumerate(values) if not prime(value))
    for delta in cuts:
        prefix = (1 << delta) - 1
        selected = composites & prefix
        assert selected, (n, delta, 'empty composite subgraph')
        assert all(neighbors[i] & prefix for i in indices(selected)), (n, delta, 'isolated composite')
        assert sum(bfs(neighbors, next(indices(selected)), selected)) == selected, (
            n, delta, 'composite connectivity'
        )


def check_sharp(n, values, neighbors):
    s = next(s for s in range(n + 1) if s * (s + 1) >= n)
    p, q = s * s - 3, (s + 1) ** 2 - 2
    delta = 2 * n - 2 * s - 4
    i = values.index(p * q)
    assert n == s * (s + 1) - 3 and prime(p) and prime(q)
    assert i < delta and not neighbors[i] & ((1 << delta) - 1)
    assert neighbors[i] & (1 << delta)
    print(f'{n:>5} {s:>3} {p:>5} {q:>5} {p*q:>7} {delta:>5} {delta+1:>5}')


def check_cycle(values, neighbors):
    cycle = tuple(values.index(value) for value in (403, 429, 405, 410, 434))
    for i, j in combinations(range(5), 2):
        cycle_edge = j - i in (1, 4)
        assert bool(neighbors[cycle[i]] & (1 << cycle[j])) == cycle_edge
        assert bool(neighbors[cycle[2 * i % 5]] & (1 << cycle[2 * j % 5])) != cycle_edge


def main():
    if not __debug__:
        raise SystemExit('Run without -O so that verification assertions are enabled.')
    samples = {1, 2, 3, 9, 17, 20, 69, 207, 250, 300}
    sharp = {17, 69, 207, 417}
    sharp_graphs = {}
    histogram = Counter()
    prefix_total = 0
    print('    n  primes  composite diameter  nullity')
    for n in range(1, 301):
        values, neighbors = graph(n)
        count, diameter, nullity = check_full(n, values, neighbors)
        if n >= 2:
            histogram[diameter] += 1
        if n in samples:
            print(f'{n:>5} {count:>7} {diameter if n >= 2 else "-":>19} {nullity:>8}')
        if n <= 200:
            check_cliques(n, values, neighbors)
        if 9 <= n <= 250:
            s = next(s for s in range(n + 1) if s * (s + 1) >= n)
            cuts = range(2 * n - 2 * s - 3, 2 * n + 1)
            check_prefixes(n, values, neighbors, cuts)
            prefix_total += len(cuts)
        if n in sharp:
            sharp_graphs[n] = (values, neighbors)
        if n == 20:
            check_cycle(values, neighbors)
    print('    n   s     p     q      pq  fail  pass')
    for n in sorted(sharp):
        values, neighbors = sharp_graphs[n] if n in sharp_graphs else graph(n)
        if n > 250:
            s = next(s for s in range(n + 1) if s * (s + 1) >= n)
            check_prefixes(n, values, neighbors, range(2 * n - 2 * s - 3, 2 * n + 1))
        check_sharp(n, values, neighbors)
    print(f'Diameter counts for 2 ≤ n ≤ 300: {dict(sorted(histogram.items()))}')
    print(f'PASS: 300 topology and Laplacian checks, {prefix_total} uniform prefixes'
          ' plus the n=417 case, 200 clique checks, and both induced 5-cycles.')


if __name__ == '__main__':
    main()
