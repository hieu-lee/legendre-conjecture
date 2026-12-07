#!/usr/bin/env python3
"""Replay the exact integer checks for Breakthrough 03 using the standard library."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, prod


@lru_cache(maxsize=None)
def prime_factors(value):
    """Return each prime divisor once, by trial division."""
    factors = []
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            factors.append(divisor)
            while value % divisor == 0:
                value //= divisor
        divisor += 1
    if value > 1:
        factors.append(value)
    return tuple(factors)


def e2(triple):
    a, b, c = triple
    return a * b + b * c + c * a


def require(condition, evidence):
    if not condition:
        raise AssertionError(evidence)


def check_collision(n, a, b, *, delta=None, disjoint=False, check_primes=True):
    """Check the hypotheses and all applicable conclusions by integer arithmetic."""
    k = len(a)
    case = (n, a, b)
    require(k == len(b) and k >= 2, case)
    require(all(n * n < v < (n + 1) ** 2 for v in a + b), case)
    require(prod(a) == prod(b), case)
    gap = sum(a) - sum(b)
    if delta is not None:
        require(gap == delta, case)
    if disjoint:
        require(set(a).isdisjoint(b), case)
    require(8 * (n * n + 1) * abs(gap) < k * (2 * n - 1) ** 2, case)
    require(abs(gap) <= (k - 1) // 2, case)

    left, right = Counter(a), Counter(b)
    if check_primes:
        for value in (left - right).keys() | (right - left).keys():
            for p in prime_factors(value):
                d = 2 * n - p
                require(d > 0 and 2 * n <= d * d + 5 * d, (case, value, p))

    if k == 3 and gap == 0:
        x = tuple(v - n * n for v in a)
        y = tuple(v - n * n for v in b)
        d2 = e2(x) - e2(y)
        require(n * n * d2 == prod(y) - prod(x), case)
        require(left == right or d2 != 0, case)
        require(2 * abs(d2) < n, case)
    return gap


def replay_all_triples(limit):
    """Visit each multiset once and compare it with every earlier equal product."""
    visited = 0
    gaps = Counter()
    for n in range(1, limit + 1):
        first_by_product = {}
        additional_by_product = {}
        interval = range(n * n + 1, (n + 1) ** 2)
        for a in combinations_with_replacement(interval, 3):
            p = a[0] * a[1] * a[2]
            first = first_by_product.setdefault(p, a)
            if first != a:
                gaps[abs(check_collision(n, a, first, disjoint=True))] += 1
                for other in additional_by_product.get(p, ()):
                    gaps[abs(check_collision(n, a, other, disjoint=True))] += 1
                additional_by_product.setdefault(p, []).append(a)
            visited += 1
    require(visited == sum(comb(2 * n + 2, 3) for n in range(1, limit + 1)), visited)
    print(f"Exhaustive k=3, n=1..{limit}: {visited:,} triple multisets, "
          f"{sum(gaps.values()):,} distinct collision pairs "
          f"(|delta1|=0: {gaps[0]:,}, |delta1|=1: {gaps[1]:,}).")


def linear_family(t):
    return (
        ((4*t + 1)*(9*t - 2), 6*t*(6*t + 2), (6*t + 3)*(6*t - 1)),
        ((6*t + 2)*(6*t - 1), 9*t*(4*t + 1), (4*t + 2)*(9*t - 2)),
    )


def pell_family(y):
    return (
        (y*(2*y + 3), (y + 1)*(2*y + 2), (y + 2)*(2*y + 1)),
        ((y + 1)*(2*y + 1), 2*y*(y + 2), (y + 1)*(2*y + 3)),
    )


def replay_families():
    for t in range(3, 1001):
        a, b = linear_family(t)
        check_collision(6 * t, a, b, delta=1, disjoint=True)
        check_collision(6 * t, a * 2, b * 2, delta=2, disjoint=True)
    require(linear_family(3) == ((325, 360, 357), (340, 351, 350)), "linear base")

    x, y = 3, 2
    for j in range(16):
        require(x * x - 2 * y * y == 1, (j, x, y))
        if j == 2:
            require((x, y) == (99, 70), (j, x, y))
        if j >= 2:
            a, b = pell_family(y)
            n = x + 1
            check_collision(n, a, b, delta=0, disjoint=True, check_primes=False)
            require(e2(a) - e2(b) == 1, (j, a, b))
        x, y = 3*x + 4*y, 2*x + 3*y
    print("Linear families: t=3..1000 (k=3 and 6). Pell family: j=2..15.")

    previous_d, previous_n = 0, 1
    for m in range(1, 101):
        t = 481 * m
        d = 481 * t * t
        n = 2 * d + 138 * t + 2
        x = n * n + 8832 * m - 4
        u, v, r, s = (d + c * t for c in (21, 71, 34, 58))
        a = (x, x + u + v + r, x + u + v + s)
        b = (x + u, x + v, x + u + v + r + s)
        check_collision(n, a, b, delta=0, disjoint=True, check_primes=False)
        require(e2(a) - e2(b) == d, (m, n, a, b))
        require(previous_d * n < d * previous_n, (m, d, n))
        previous_d, previous_n = d, n
    print(f"Sharp integer e2 family: m=1..100, final delta2/n={d}/{n}.")


def replay_attainment():
    a3, b3 = linear_family(3)
    a5, b5 = (2028, 2030, 2112, 2112, 2115), (2068, 2079, 2080, 2080, 2088)
    a8, b8 = a5 + (2028, 2112, 2115), b5 + (2068, 2080, 2106)
    cases = (
        (1, (2, 3), (3, 2)),
        (18, a3, b3),
        (13, (171, 175, 192, 195), (180, 180, 182, 190)),
        (45, a5, b5),
        (18, a3 * 2, b3 * 2),
        (210, (44104, 44109, 44118, 44121, 44492, 44517, 44520),
         (44247, 44253, 44265, 44289, 44304, 44308, 44312)),
        (45, a8, b8),
        (210, (44104, 44104, 44109, 44118, 44121, 44496, 44517, 44517, 44520),
         (44253, 44253, 44289, 44289, 44290, 44304, 44304, 44308, 44312)),
        (45, a5 * 2, b5 * 2),
    )
    for k, (n, a, b) in enumerate(cases, start=2):
        require(len(a) == k, (k, n, a, b))
        check_collision(n, a, b, delta=(k - 1) // 2, disjoint=k > 2)
        print(f"Attainment k={k:2}, n={n:3}, delta1={(k - 1) // 2}: "
              f"{tuple(sorted(a))} =prod= {tuple(sorted(b))}")

    a, b = (1,) * 5 + (4,) * 5, (2,) * 10
    require(all(1 <= v <= 4 for v in a + b), (a, b))
    require(prod(a) == prod(b) == 1024 and sum(a) - sum(b) == 5 > 4, (a, b))
    print("Closed endpoint reversal: n=1, k=10, common product 1024, sum gap 5 > 4.")


def replay_other_witnesses():
    n = 146
    a, b = (21318, 21525, 21545), (21375, 21406, 21607)
    check_collision(n, a, b, delta=0, disjoint=True)
    require(e2(a) - e2(b) == 68, (a, b))
    print(f"e2 witness: n={n}, delta2=68, ratio=34/73, triples {a} and {b}.")

    for t in range(101):
        d = 2 * t + 1
        p = d * d + 4 * d
        n = (p + d) // 2
        q = (p + 2 * d + 1) // 4
        require(n * n < p * q < p * (q + 1) == n * n + 2 * n, (n, p, q))
        require(2 * n == d * d + 5 * d, (n, p, d))

    n, p = 148, 281
    a, b = (21918, 22041, 22184), (21948, 21996, 22199)
    check_collision(n, a, b, delta=0, disjoint=True)
    require(prime_factors(p) == (p,) and a[0] == 78 * p and b[2] == 79 * p, (n, p))
    d = 2 * n - p
    require(d == 15 and d * d + 5 * d - 2 * n == 4, (n, p, d))
    print("Divisor gap: exact at n=3, p=5; slack 4 at n=148, p=281.")


if __name__ == "__main__":
    replay_attainment()
    replay_other_witnesses()
    replay_families()
    replay_all_triples(120)
