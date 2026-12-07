#!/usr/bin/env python3
"""Replay the bounded checks and enumerate the Cunningham locks in Paper 04."""

from itertools import combinations
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Run without Python optimization (-O / PYTHONOPTIMIZE) so assertions are active.")

INJECTIVITY_LIMIT = 200
LOCK_LIMIT = 5000


def interval(n):
    return range(n * n + 1, (n + 1) ** 2)


def primes_through(limit):
    sieve = bytearray(b"\1") * (limit + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytes((limit - p * p) // p + 1)
    return {p for p, prime in enumerate(sieve) if prime}


def factor(m, primes):
    exponents = {}
    for p in primes:
        if p * p > m:
            break
        while m % p == 0:
            exponents[p] = exponents.get(p, 0) + 1
            m //= p
    if m > 1:
        exponents[m] = 1
    return exponents


def class_key(exponents, r):
    return tuple((p, e % r) for p, e in exponents.items() if e % r)


def rough_pivots(rows):
    """Eliminate rows with private prime coordinates, returning their pivots."""
    remaining = dict(rows)
    incidence = {}
    for m, exponents in rows.items():
        for p in exponents:
            incidence.setdefault(p, set()).add(m)
    ready = [p for p, support in incidence.items() if len(support) == 1]
    pivots = []
    while ready:
        p = ready.pop()
        if len(incidence[p]) != 1:
            continue
        m = next(iter(incidence[p]))
        exponents = remaining.pop(m)
        pivots.append(exponents[p])
        for q in exponents:
            incidence[q].remove(m)
            if len(incidence[q]) == 1:
                ready.append(q)
    assert not remaining, remaining
    return pivots


def verify_classes():
    primes = sorted(primes_through(INJECTIVITY_LIMIT + 1))
    cube_intervals = []
    for n in range(INJECTIVITY_LIMIT + 1):
        rows = {m: factor(m, primes) for m in interval(n)}
        for r in range(2, 11):
            assert len({class_key(e, r) for e in rows.values()}) == len(rows), (n, r)
        for family in (
            {m: e for m, e in rows.items() if sum(e.values()) <= 2},
            {m: e for m, e in rows.items() if all(n * n < p**3 for p in e)},
        ):
            pivots = rough_pivots(family)
            cube = any(list(e.values()) == [3] for e in family.values())
            assert all(pivot in (1, 3) for pivot in pivots), (n, pivots)
            for r in range(2, 11):
                assert all(gcd(r, pivot) == 1 for pivot in pivots) == (
                    r % 3 != 0 or not cube
                ), (n, r)
        if any(list(e.values()) == [3] for e in rows.values()):
            cube_intervals.append(n)
    print(f"Power-class injectivity and modular pivots verified through n={INJECTIVITY_LIMIT}, r=10")
    print("Prime-cube intervals:", *cube_intervals)


def verify_spans_and_products():
    n = u = 1
    for _ in range(40):
        m1, m2, span = 2 * u**2, 2 * (u + 1) ** 2, 4 * u + 3
        assert n * n < m1 < m2 == n * n + span
        assert m1 * (u + 1) ** 2 == m2 * u**2
        assert (span - 3) ** 2 == 8 * n * n + 8
        n, u = 3 * n + 4 * u, 2 * n + 3 * u

    for n in range(1, 41):
        for r in range(2, 11):
            for d in range(1, 81):
                a = 1
                while d * a**r <= n * n:
                    a += 1
                span = d * (a + 1) ** r - n * n
                if r == 2:
                    assert span >= 4 and (span - 3) ** 2 >= 8 * n * n + 8
                else:
                    assert (span - 2) ** r >= r**r * (n * n + 1) ** (r - 1)

    for n, a, b, w, r in [(21, 450, 480, 60, 3), (22, 486, 512, 12, 5)]:
        assert a in interval(n) and b in interval(n) and a < b and a * b == w**r

    for t in range(5001):
        n = 30 * t + 7
        x, y, z = 4 * t + 1, 9 * t + 2, 25 * t + 7
        a, b, c = 25 * x * y, 4 * y * z, 9 * z * x
        assert n * n < a < b < c < (n + 1) ** 2
        assert a * b * c == (30 * x * y * z) ** 2
    print("40 Pell equalities, generalized span bounds, odd-power witnesses and 5,001 triples verified")


def multiples(window, p):
    first = (window.start + p - 1) // p * p
    return set(range(first, window.stop, p))


def scan_locks(limit):
    # Any locked base prime occurs in two distinct multiples in an interval
    # of 2n integers, so it is at most 2n-1.
    primes = primes_through(4 * limit + 1)
    pairs = sorted((p, q) for p in primes if p <= 2 * limit - 1
                   for q in (2 * p - 1, 2 * p + 1) if q in primes)
    type1 = []
    for p, q in pairs:
        n = isqrt(2 * p * p)
        if n > limit:
            continue
        window = interval(n)
        if p != 2 and multiples(window, p) == {2 * p * p, p * q}:
            assert multiples(window, q) == {p * q}, (n, p, q)
            type1.append((n, p, q))

    type2 = []
    for (p1, q1), (p2, q2) in combinations(pairs, 2):
        if len({p1, p2, q1, q2}) != 4:
            continue
        c, a, b = 2 * p1 * p2, p1 * q2, p2 * q1
        n = isqrt(c)
        if n > limit:
            continue
        window = interval(n)
        if c not in window or a not in window or b not in window:
            continue
        incidences = {p1: {c, a}, p2: {c, b}, q1: {b}, q2: {a}}
        if all(multiples(window, p) == support and
               all(m % (p * p) != 0 for m in support)
               for p, support in incidences.items()):
            type2.append((n, p1, p2, q1, q2))
    return sorted(type1), sorted(type2)


def main():
    verify_classes()
    verify_spans_and_products()
    type1, type2 = scan_locks(LOCK_LIMIT)
    assert (705, 499, 997) in type1
    assert (2856, 2011, 2029, 4021, 4057) in type2
    print(f"Cunningham locks through n={LOCK_LIMIT}: {len(type1)} Type I, {len(type2)} Type II")
    for row in type1:
        print("I ", *row)
    for row in type2:
        print("II", *row)
    assert len(type1) + len(type2) == 18


if __name__ == "__main__":
    main()
