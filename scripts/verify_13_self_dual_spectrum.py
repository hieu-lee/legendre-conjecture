#!/usr/bin/env python3
"""Replay the finite spectrum and moment certificates for Breakthrough 13."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, isqrt, prod

if not __debug__:
    raise SystemExit("Run without -O so the certificate assertions are checked.")

def popcount(value):
    return bin(value).count("1")


def mask(items):
    return sum(1 << item for item in items)


def subsets(n, k):
    return tuple(map(mask, combinations(range(n), k)))


def bits(value):
    while value:
        low = value & -value
        yield low.bit_length() - 1
        value ^= low


def layers(factors):
    m = prod(factors)
    n = isqrt(m)
    assert n * n < m < (n + 1) ** 2
    counts = [0] * (len(factors) + 1)
    for subset in range(1 << len(factors)):
        d = prod(factors[i] for i in bits(subset))
        if d <= n:
            counts[popcount(subset)] += 1
    return n, m, counts


def alternating(counts):
    return sum((-1) ** i * a for i, a in enumerate(counts))


def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))


def prime_sweep(light):
    assert len(set(light)) == len(light) and all(map(prime, light))
    k = len(light) // 2
    center = comb(2 * k, k)
    expected = {(-1) ** k * (center - 2 * t) for t in range(comb(2 * k, k - 1) + 1)}
    light_product = prod(light)
    # The inequality for a set containing q is q * d**2 < light_product.
    # Each membership is constant between consecutive rational breakpoints.
    cap = 10_000_000
    breakpoints = {0, cap}
    for s in range(1 << len(light)):
        d = prod(light[i] for i in bits(s))
        breakpoint = light_product // (d * d)
        if breakpoint <= cap:
            breakpoints.add(breakpoint)
    witnesses = {}
    limits = sorted(breakpoints)
    for lo, hi in zip(limits, limits[1:]):
        q = next((q for q in range(max(2, lo + 1), hi + 1) if q not in light and prime(q)), None)
        if q is None:
            continue
        n, m, a = layers((*light, q))
        t = alternating(a)
        assert t in expected
        witnesses.setdefault(t, dict(q=q, n=n, m=m, layers=a))
        if set(witnesses) == expected:
            break
    return witnesses


def labeled_ideals():
    edges = subsets(7, 2)
    triples = subsets(7, 3)
    all_triples = (1 << len(triples)) - 1
    disjoint = tuple(mask(j for j, b in enumerate(triples) if not a & b) for a in triples)
    upper = {e: mask(j for j, a in enumerate(triples) if e & a == e) for e in edges}

    @lru_cache(None)
    def independent_polynomial(available):
        if not available:
            return (1,)
        j = max(bits(available), key=lambda i: popcount(disjoint[i] & available))
        rest = available ^ (1 << j)
        excluded = independent_polynomial(rest)
        included = independent_polynomial(rest & ~disjoint[j])
        result = [0] * max(len(excluded), 1 + len(included))
        for degree, count in enumerate(excluded):
            result[degree] += count
        for degree, count in enumerate(included, 1):
            result[degree] += count
        return tuple(result)

    # Every pairwise-intersecting edge family is empty, a substar, or a triangle.
    edge_types = [('empty', (), 1), ('1-star', (3,), 21)]
    for degree in range(2, 7):
        star = tuple(1 | (1 << j) for j in range(1, degree + 1))
        edge_types.append((f'{degree}-star', star, 7 * comb(6, degree)))
    edge_types.append(('triangle', (3, 5, 6), 35))
    histogram = Counter({0: 7})  # An excluded singleton forces a full 6-cube.
    type_counts = {}
    for name, missing_edges, multiplicity in edge_types:
        forced = 0
        for e in missing_edges:
            forced |= upper[e]
        banned = 0
        for i in bits(forced):
            banned |= disjoint[i]
        assert not forced & banned
        counts = independent_polynomial(all_triples & ~(forced | banned))
        if name == 'empty':
            middle_counts = counts
        for count_extra, count_ideals in enumerate(counts):
            value = -20 + 2 * (popcount(forced) + count_extra - len(missing_edges))
            histogram[value] += multiplicity * count_ideals
        type_counts[name] = dict(multiplicity=multiplicity, per_labeling=sum(counts))
    return dict(histogram=dict(sorted(histogram.items())), types=type_counts,
                middle_counts=middle_counts, total=sum(histogram.values()))


def sorted_ideals(n):
    cube = 1 << n
    full = cube - 1
    whole = (1 << cube) - 1
    closure = [0] * cube
    order = sorted(range(cube), key=lambda a: (popcount(a), sum(bits(a))), reverse=True)
    for a in order:
        close = 1 << a
        for j in bits(full ^ a):
            new = 1 << j
            close |= closure[a | new]
            for i in bits(a & (new - 1)):
                close |= closure[(a ^ (1 << i)) | new]
        closure[a] = close
    opposite = [mask(full ^ b for b in bits(close)) for close in closure]

    def generate(missing, present):
        undecided = whole ^ (missing | present)
        if not undecided:
            yield missing
            return
        a = max(bits(undecided), key=lambda b: popcount(closure[b] | opposite[b]))
        for b in (a, full ^ a):
            new_missing = missing | closure[b]
            new_present = present | opposite[b]
            if not new_missing & new_present:
                yield from generate(new_missing, new_present)

    yield from generate(1 << full, 1)


def orbit_size(missing, n):
    classes = [1]
    for i in range(n-1):
        left, right = 1 << i, 1 << (i+1)
        same = all(((missing >> a) & 1) == ((missing >> (a ^ left ^ right)) & 1)
                   for a in range(1 << n) if a & left and not a & right)
        if same:
            classes[-1] += 1
        else:
            classes.append(1)
    return factorial(n) // prod(map(factorial, classes))


THRESHOLD_WEIGHTS = (
    (1, 1, 1, 1, 1, 1, 1),
    (1, 1, 3, 3, 3, 3, 3),
    (1, 1, 1, 1, 5, 5, 5),
    (1, 1, 1, 1, 1, 1, 7),
    (2, 2, 2, 2, 3, 3, 3),
    (1, 1, 1, 1, 1, 1, 5),
    (1, 2, 2, 2, 2, 2, 8),
    (1, 1, 1, 1, 4, 4, 5),
    (1, 1, 1, 1, 3, 4, 4),
    (1, 1, 1, 1, 3, 3, 3),
    (3, 3, 3, 4, 4, 5, 5),
    (2, 2, 2, 3, 3, 3, 4),
    (1, 1, 1, 2, 2, 2, 2),
    (1, 1, 3, 3, 3, 4, 4),
    (1, 2, 4, 4, 4, 6, 6),
    (1, 1, 3, 3, 3, 6, 6),
    (1, 1, 3, 3, 3, 5, 5),
    (1, 1, 2, 2, 2, 2, 7),
    (1, 1, 3, 3, 3, 3, 9),
    (2, 2, 3, 3, 3, 4, 4),
    (1, 2, 2, 2, 2, 3, 3),
    (1, 1, 1, 1, 1, 3, 3),
    (1, 1, 1, 1, 1, 2, 2),
    (1, 2, 2, 2, 6, 6, 8),
    (1, 2, 2, 2, 5, 6, 7),
    (1, 2, 2, 2, 5, 5, 6),
    (1, 2, 2, 2, 4, 4, 4),
    (1, 2, 2, 2, 4, 6, 6),
    (1, 2, 2, 2, 4, 5, 5),
    (1, 1, 1, 2, 2, 2, 6),
    (1, 1, 1, 1, 2, 2, 5),
    (1, 1, 1, 1, 1, 2, 4),
    (1, 1, 1, 1, 1, 1, 3),
    (3, 3, 4, 5, 5, 6, 7),
    (2, 2, 3, 4, 4, 5, 5),
    (2, 3, 3, 4, 4, 5, 6),
    (1, 2, 2, 3, 3, 4, 4),
    (2, 2, 2, 3, 3, 6, 7),
    (2, 2, 2, 3, 3, 4, 5),
    (1, 1, 1, 2, 2, 4, 4),
    (1, 1, 1, 2, 2, 3, 3),
    (1, 1, 2, 3, 3, 3, 8),
    (1, 1, 2, 2, 3, 3, 7),
    (1, 1, 2, 2, 2, 3, 6),
    (1, 1, 2, 2, 2, 2, 5),
    (1, 2, 2, 4, 4, 4, 10),
    (1, 1, 1, 3, 3, 3, 7),
    (1, 1, 1, 4, 4, 4, 8),
    (1, 1, 2, 2, 3, 3, 3),
    (1, 1, 3, 3, 4, 4, 5),
    (2, 2, 3, 3, 4, 4, 5),
    (2, 2, 3, 4, 5, 5, 6),
    (1, 1, 2, 2, 2, 2, 3),
    (1, 1, 2, 3, 3, 3, 4),
    (1, 2, 2, 3, 4, 4, 9),
    (1, 2, 2, 3, 3, 4, 8),
    (1, 2, 2, 3, 3, 3, 7),
    (1, 1, 1, 2, 3, 3, 6),
    (1, 1, 1, 3, 4, 4, 7),
    (1, 1, 1, 2, 2, 3, 5),
    (1, 1, 1, 2, 2, 2, 4),
    (1, 1, 1, 3, 3, 4, 6),
    (1, 1, 1, 3, 3, 3, 5),
    (1, 2, 3, 3, 4, 5, 5),
    (1, 1, 2, 2, 3, 5, 5),
    (1, 1, 2, 2, 3, 4, 4),
    (1, 2, 4, 4, 5, 6, 7),
    (1, 1, 3, 3, 4, 6, 7),
    (1, 1, 3, 3, 4, 5, 6),
    (1, 1, 2, 2, 5, 5, 7),
    (1, 1, 2, 2, 4, 5, 6),
    (1, 1, 2, 2, 4, 4, 5),
    (1, 2, 3, 3, 5, 5, 6),
    (1, 2, 3, 3, 5, 7, 8),
    (1, 2, 3, 3, 5, 6, 7),
    (1, 1, 3, 3, 6, 6, 9),
    (1, 1, 3, 3, 5, 6, 8),
    (1, 1, 3, 3, 5, 5, 7),
    (1, 2, 4, 4, 6, 6, 8),
    (1, 2, 4, 4, 6, 8, 10),
    (1, 2, 4, 4, 6, 7, 9),
    (1, 2, 2, 2, 4, 4, 8),
    (1, 2, 2, 2, 3, 4, 7),
    (1, 2, 2, 2, 3, 3, 6),
    (1, 2, 2, 2, 2, 2, 4),
    (1, 2, 2, 2, 2, 4, 6),
    (1, 2, 2, 2, 2, 3, 5),
    (2, 3, 4, 4, 5, 6, 7),
    (2, 3, 4, 5, 6, 7, 8),
    (2, 2, 3, 3, 4, 7, 8),
    (2, 2, 3, 3, 4, 5, 6),
    (2, 2, 3, 4, 5, 8, 9),
    (2, 2, 3, 4, 5, 6, 7),
    (1, 2, 3, 3, 3, 4, 5),
    (1, 2, 3, 4, 4, 5, 6),
    (1, 1, 2, 2, 2, 4, 5),
    (1, 1, 2, 2, 2, 3, 4),
    (1, 1, 2, 3, 3, 5, 6),
    (1, 1, 2, 3, 3, 4, 5),
    (1, 2, 2, 3, 5, 5, 9),
    (1, 2, 2, 4, 6, 6, 10),
    (1, 2, 2, 3, 4, 5, 8),
    (1, 2, 2, 3, 4, 4, 7),
    (1, 2, 2, 4, 5, 6, 9),
    (1, 2, 2, 4, 5, 5, 8),
    (1, 2, 2, 3, 3, 3, 5),
    (1, 2, 2, 4, 4, 4, 6),
    (1, 2, 2, 3, 3, 5, 7),
    (1, 2, 2, 3, 3, 4, 6),
    (1, 2, 2, 4, 4, 6, 8),
    (1, 2, 2, 4, 4, 5, 7),
    (1, 1, 1, 1, 3, 3, 5),
    (1, 1, 1, 2, 4, 4, 6),
    (1, 1, 1, 1, 2, 3, 4),
    (1, 1, 1, 1, 2, 2, 3),
    (1, 1, 1, 2, 3, 4, 5),
    (1, 1, 1, 2, 3, 3, 4),
    (1, 2, 2, 2, 3, 3, 4),
    (1, 2, 2, 3, 4, 4, 5),
    (1, 2, 2, 2, 3, 5, 6),
    (1, 2, 2, 2, 3, 4, 5),
    (1, 2, 2, 3, 4, 6, 7),
    (1, 2, 2, 3, 4, 5, 6),
    (1, 1, 2, 2, 4, 4, 7),
    (1, 1, 2, 3, 5, 5, 8),
    (1, 1, 2, 2, 3, 4, 6),
    (1, 1, 2, 2, 3, 3, 5),
    (1, 1, 2, 3, 4, 5, 7),
    (1, 1, 2, 3, 4, 4, 6),
    (1, 2, 3, 3, 4, 4, 6),
    (1, 2, 3, 4, 5, 5, 7),
    (1, 2, 3, 3, 4, 6, 8),
    (1, 2, 3, 3, 4, 5, 7),
    (1, 2, 3, 4, 5, 7, 9),
    (1, 2, 3, 4, 5, 6, 8),
)

MAX_ORDER = 12
MAX_M = 20_000
LARGE_CASES = (215656441, 160479200167, 43093272101305, 67165173897093973)


def factorization(m):
    factors = {}
    q = 2
    while q * q <= m:
        while m % q == 0:
            factors[q] = factors.get(q, 0) + 1
            m //= q
        q += 1
    if m > 1:
        factors[m] = 1
    return factors


def polynomial_product(a, b):
    # Entries are k! times the ordinary coefficient of t**k.
    return [sum(comb(k, j) * a[k-j] * b[j] for j in range(k+1)) for k in range(MAX_ORDER+1)]


def exp_moments(x):
    return [x**k for k in range(MAX_ORDER+1)]


def factored_full(weights, delta):
    values = exp_moments(delta)
    for a in weights:
        values = polynomial_product(values, [a**k - (-a)**k for k in range(MAX_ORDER+1)])
    return values


def signed_subproducts(factors):
    subsets = list(factors)
    for r in range(len(subsets)+1):
        for indices in combinations(subsets, r):
            yield prod(indices), (-1)**r, sum(factors[p] for p in indices)


def check_interval(m, weights):
    exponents = factorization(m)
    r = len(exponents)
    squarefree = all(a == 1 for a in exponents.values())
    radical = prod(exponents)
    n = isqrt(m)
    assert n*n != m
    a = {p: weights(p) for p in exponents}
    log_m = sum(e * a[p] for p, e in exponents.items())
    log_rad = sum(a.values())
    delta = log_m - log_rad
    support = tuple(signed_subproducts(a))
    orders = range(MAX_ORDER + 1)
    full_rad = factored_full(a.values(), 0)
    full_m = factored_full(a.values(), delta)
    centered = [sum(mu * (log_rad - 2*ld)**k for d, mu, ld in support if d <= n) for k in orders]
    actual = [sum(mu * (log_m - 2*ld)**k for d, mu, ld in support if d <= n) for k in orders]
    overlap = [sum(mu * (log_rad - 2*ld)**k for d, mu, ld in support
                   if d <= n and radical//d <= n) for k in orders]
    assert full_m == [sum(mu * (log_m - 2*ld)**k for d, mu, ld in support) for k in orders]
    assert actual == polynomial_product(centered, exp_moments(delta))
    assert all(f == 0 for k, f in enumerate(full_m) if k < r)
    if r in orders:
        assert full_m[r] == 2**r * factorial(r) * prod(a.values())
    for k in orders:
        s = (-1)**(r+k)
        assert (1+s)*centered[k] == full_rad[k] + overlap[k]
        if squarefree:
            assert overlap[k] == 0
            assert (1+s)*actual[k] == full_m[k]
            if s == 1 and k >= r:
                assert actual[k] > 0
        else:
            assert (full_m[k] > 0) == (k >= r)
        if r == 1 and squarefree:
            assert actual[k] == log_m**k
        if r == 2 and squarefree and k == 2:
            assert actual[k] == 4 * prod(a.values())
    rough = [p for p in exponents if p > n]
    if rough:
        q, = rough
        assert exponents[q] == 1 and m//q <= n
        rest = {p: x for p, x in a.items() if p != q}
        rough_delta = log_m - sum(rest.values())
        assert actual == factored_full(rest.values(), rough_delta)
        assert all((h > 0) == (k >= r-1) for k, h in enumerate(actual))
        if r-1 in orders:
            assert actual[r-1] == 2**(r-1) * factorial(r-1) * prod(rest.values())
    first_sign = None
    if squarefree and not rough and r % 2 == 0:
        ratio = prod(Fraction(m, d*d)**mu for d, mu, _ in support if d <= n)
        first_sign = (ratio > 1) - (ratio < 1)
    return squarefree, bool(rough), first_sign


def verify_moments():
    counts = Counter()
    exact_first_signs = Counter()
    first_sign_witnesses = {}
    for m in (*range(2, MAX_M+1), *LARGE_CASES):
        if isqrt(m)**2 == m:
            continue
        for weights in (lambda p: p, lambda p: 2 + (p * p) % 29):
            squarefree, rough, first_sign = check_interval(m, weights)
        if first_sign is not None:
            exact_first_signs[first_sign] += 1
            first_sign_witnesses.setdefault(first_sign, m)
        counts[f"{'squarefree' if squarefree else 'nonsquarefree'}_{'rough' if rough else 'smooth'}"] += 1
    assert counts == {
        "nonsquarefree_rough": 4094, "nonsquarefree_smooth": 3606,
        "squarefree_rough": 10547, "squarefree_smooth": 1616,
    }
    assert exact_first_signs == {-1: 675}
    assert first_sign_witnesses == {-1: 210}
    print(f"Moments: orders 0–{MAX_ORDER}, {sum(counts.values()):,} inputs, two exact substitutions")


def cycle_types(total, least=1):
    if total == 0:
        yield ()
    for size in range(least, total + 1):
        for rest in cycle_types(total - size, size):
            yield size, *rest


def verify_graph_atlas():
    """Burnside counts all seven-vertex graphs. Enumerate the feasible types directly."""
    edges = set(combinations(range(7), 2))
    fixed_sum = 0
    for sizes in cycle_types(7):
        permutation = []
        for size in sizes:
            start = len(permutation)
            permutation.extend((*range(start + 1, start + size), start))
        pending = set(edges)
        orbits = 0
        while pending:
            edge = next(iter(pending))
            orbits += 1
            while edge in pending:
                pending.remove(edge)
                edge = tuple(sorted(permutation[v] for v in edge))
        centralizer = prod(size**count * factorial(count)
                           for size, count in Counter(sizes).items())
        fixed_sum += factorial(7) // centralizer * 2**orbits
    assert fixed_sum == 1044 * factorial(7)

    def families(chosen, remaining):
        yield chosen
        for i, edge in enumerate(remaining):
            compatible = [other for other in remaining[i + 1:] if set(edge) & set(other)]
            yield from families((*chosen, edge), compatible)

    degree_types = Counter()
    for family in families((), sorted(edges)):
        incidences = Counter(v for edge in family for v in edge)
        degree_types[tuple(sorted(incidences.values(), reverse=True))] += 1
    assert degree_types == {
        (): 1, (1, 1): 21, (2, 1, 1): 105, (3, 1, 1, 1): 140,
        (4, 1, 1, 1, 1): 105, (5, 1, 1, 1, 1, 1): 42,
        (6, 1, 1, 1, 1, 1, 1): 7, (2, 2, 2): 35,
    }
    census = labeled_ideals()
    expected = (1, 35, 525, 4445, 23576, 82362, 194530, 314820,
                350490, 265881, 133175, 42000, 9135, 1435, 147, 7)
    assert census["total"] == 1_422_564
    assert census["histogram"] == dict(zip(range(-20, 11, 2), expected))
    print("Graph atlas: 1,044 classes, 8 feasible edge classes, 1,422,564 labelled ideals")


def verify_threshold_classes():
    expected = set(sorted_ideals(7))
    assert len(THRESHOLD_WEIGHTS) == len(expected) == 135
    witnessed = set()
    extrema = Counter()
    labelled = 0
    for weights in THRESHOLD_WEIGHTS:
        assert len(weights) == 7 and tuple(sorted(weights)) == weights and min(weights) > 0
        gaps = [2 * sum(weights[i] for i in bits(s)) - sum(weights) for s in range(128)]
        assert all(gaps)
        missing = mask(s for s, gap in enumerate(gaps) if gap > 0)
        assert missing in expected and missing not in witnessed
        witnessed.add(missing)
        labelled += orbit_size(missing, 7)
        extrema[-sum((-1)**popcount(s) for s in bits(missing))] += 1
    assert witnessed == expected and labelled == 122_921
    assert tuple(extrema[t] for t in range(-20, 11, 2)) == (
        1, 1, 1, 2, 4, 5, 7, 11, 15, 21, 31, 18, 10, 5, 2, 1,
    )
    print("Threshold ideals: 135 sorted classes, 122,921 labelled ideals")


def verify_prime_spectra():
    for light, expected in (
        ((23, 29, 31, 37, 41, 43), set(range(-20, 11, 2))),
        ((1009, 1087, 1123, 1201, 1301, 1361, 1429, 1511), set(range(-42, 71, 2))),
    ):
        witnesses = prime_sweep(light)
        assert set(witnesses) == expected
        for value, witness in sorted(witnesses.items()):
            primes = (*light, witness["q"])
            n, m, counts = layers(primes)
            assert len(set(primes)) == len(primes) and all(map(prime, primes))
            assert (n, m, counts) == (witness["n"], witness["m"], witness["layers"])
            assert value == alternating(counts)
            print(f"ω={len(primes)} T={value:3} n={n} m={m} primes={primes}")

    for n, m, value, primes in (
        (6_564_546, 43_093_272_101_305, 70, (5, 29, 31, 37, 41, 43, 47, 53, 59)),
        (259_162_446, 67_165_173_897_093_973, -42, (29, 31, 37, 41, 43, 47, 53, 59, 7793)),
    ):
        assert all(map(prime, primes)) and len(set(primes)) == 9
        n_found, m_found, counts = layers(primes)
        assert (n, m, value) == (n_found, m_found, alternating(counts))


def verify_signs():
    # A homogeneous quadratic in four log weights is determined by its values
    # at the coordinate vectors and at each sum of two coordinate vectors.
    m = 420
    n = 20
    exponents = factorization(m)
    coordinates = tuple(exponents)
    assert coordinates == (2, 3, 5, 7) and n * n < m <= n * n + 2 * n
    for rank in (1, 2):
        for nonzero in combinations(coordinates, rank):
            weights = {p: int(p in nonzero) for p in coordinates}
            x, y, z, w = weights.values()
            a = y + z - w
            center = Fraction(sum(weights[p] * e for p, e in exponents.items()), 2)
            observed = sum(sign * (center - log_d)**2
                           for d, sign, log_d in signed_subproducts(weights) if d <= n)
            assert observed == Fraction(a*a, 4) - x*a - x*x
    # For the actual logarithms, x=log 2 and a=log(15/7) satisfy 0<a<2x.
    assert 1 < Fraction(15, 7) < 4
    print("H²(420) < 0: exact quadratic identity and rational logarithm comparisons")

    for factors, n_expected, ratio_expected in (
        ((2, 83, 137, 157, 167, 179), 326699, Fraction(4096)),
        ((2, 3, 5, 7, 11, 2333), 2321, Fraction(1)),
        ((2, 3, 5, 7, 11, 2309), 2309, Fraction(5331481, 5336100)),
    ):
        assert len(set(factors)) == 6 and all(map(prime, factors))
        n, m, _ = layers(factors)
        ratio = prod(Fraction(m, d*d)**mu
                     for d, mu, _ in signed_subproducts(dict.fromkeys(factors, 0)) if d <= n)
        assert n == n_expected and ratio == ratio_expected
        sign = (ratio > 1) - (ratio < 1)
        print(f"ω=6 H¹ sign={sign:+} n={n} m={m} exp(2H¹)={ratio}")


def main():
    verify_graph_atlas()
    verify_threshold_classes()
    verify_prime_spectra()
    verify_moments()
    verify_signs()


if __name__ == "__main__":
    main()
