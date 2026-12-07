#!/usr/bin/env python3
"""Replay the finite calculations in Breakthrough 12 using Python 3.9+."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import atan2, comb, gcd, isqrt, pi


if not __debug__:
    raise SystemExit("Run without -O so the verification assertions are enabled.")


RANK_PRIME = 1_000_000_007


def primes_through(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def split_prime(p):
    for b in range(1, isqrt(p) + 1):
        a = isqrt(p - b * b)
        if a * a + b * b == p:
            assert a > b
            return a, b
    raise AssertionError(f"no Gaussian factor for {p}")


def fermat_offsets(n):
    return [t for t in range(1, isqrt(2 * n) + 1) if gcd(n, t) == 1]


def rank(rows, modulus=None):
    columns = sorted(set().union(*(row.keys() for row in rows)))
    basis = {}
    for sparse in rows:
        row = [sparse.get(p, 0) for p in columns]
        if modulus is None:
            row = list(map(Fraction, row))
        for i, value in enumerate(row):
            if not value:
                continue
            if i not in basis:
                inverse = 1 / value if modulus is None else pow(value, -1, modulus)
                normalized = [x * inverse for x in row[i:]]
                basis[i] = normalized if modulus is None else [x % modulus for x in normalized]
                break
            for j, entry in enumerate(basis[i], i):
                row[j] -= value * entry
                if modulus is not None:
                    row[j] %= modulus
    return len(basis)


def smooth_slice(n, split_roots):
    cutoff = 2 * isqrt(2 * n)
    offsets = fermat_offsets(n)
    remaining = [0] * (cutoff // 2 + 1)
    rows = {}
    for t in offsets:
        value = n * n + t * t
        rows[t] = {}
        if value % 2 == 0:
            rows[t][2] = 1
            value //= 2
            assert value % 2 == 1
        remaining[t] = value
    for p, root in split_roots:
        if p >= cutoff:
            break
        if n % p == 0:
            continue
        first = n * root % p
        for start in (first, p - first):
            for t in range(start, len(remaining), p):
                value = remaining[t]
                if not value:
                    continue
                exponent = 0
                while value % p == 0:
                    value //= p
                    exponent += 1
                assert exponent
                remaining[t] = value
                rows[t][p] = exponent
    return [rows[t] for t in offsets if remaining[t] == 1]


def verify_slices(limit):
    split_roots = []
    for p in primes_through(2 * isqrt(2 * limit)):
        if p % 4 == 1:
            a, b = split_prime(p)
            root = a * pow(b, -1, p) % p
            assert root * root % p == p - 1
            split_roots.append((p, root))
    max_rows, first_n = 0, 0
    for n in range(1, limit + 1):
        # Every discarded row has a prime at least 2T that divides only that row.
        rows = smooth_slice(n, split_roots)
        if len(rows) > max_rows:
            max_rows, first_n = len(rows), n
        if rank(rows, RANK_PRIME) < len(rows):
            assert rank(rows) == len(rows), (n, rows)
    print(f"Fermat slices: all independent through {limit:,}; "
          f"most smooth rows = {max_rows} (first at n = {first_n})")
    print(f"Three-fold products: no distinct multisets collide through {limit:,} "
          "(integer relation excluded by the rank check)")


def gaussian_mul(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def conjugate(z):
    return z[0], -z[1]


def quadrant(z):
    for _ in range(4):
        if z[0] > 0 and z[1] >= 0:
            return z
        z = -z[1], z[0]
    raise AssertionError("zero Gaussian product")


def product_of(items):
    result = 1
    for item in items:
        result *= item
    return result


def ceiling_sqrt(n):
    return 1 + isqrt(n - 1)


def verify_buckets(primes, m, signed):
    factors = {p: split_prime(p) for p in primes}
    x, upper = min(primes) - 1, max(primes)
    sectors = ceiling_sqrt(9 * upper**m)
    bins = defaultdict(list)
    for subset in combinations(primes, m):
        for signs in product((1, -1) if signed else (1,), repeat=m):
            z = (1, 0)
            choices = dict(zip(subset, signs))
            for p, sign in choices.items():
                a, b = factors[p]
                z = gaussian_mul(z, (a, sign * b))
            z = quadrant(z)
            angle = atan2(z[1], z[0])
            assert 0 < angle < pi / 2
            bins[int(sectors * angle / (pi / 2))].append((z, choices))

    fibers = Counter()
    disjoint_fibers = Counter()
    limits = {}
    for entries in bins.values():
        for (z, left), (w, right) in combinations(entries, 2):
            cancelled = {p for p in left.keys() & right.keys() if left[p] == right[p]}
            divisor = product_of(cancelled)
            a, b = gaussian_mul(z, conjugate(w))
            assert a % divisor == b % divisor == 0
            n, t = a // divisor, abs(b) // divisor
            assert n > 0 and 1 <= t and t * t <= 2 * n and gcd(n, t) == 1
            residual = Counter(p for side in (left, right) for p in side if p not in cancelled)
            r = m - len(cancelled)
            assert sum(residual.values()) == 2 * r
            assert n * n + t * t == product_of(p**e for p, e in residual.items())
            assert x**r < 2 * n and n <= upper**r
            if signed:
                doubled = sum(e == 2 for e in residual.values())
                limit = (comb(2 * (r - doubled), r - doubled)
                         * comb(len(primes) - len(residual), m - r) * 2 ** (m - r))
            else:
                assert len(residual) == 2 * r
                limit = comb(len(primes) - 2 * r, m - r)
            key = r, n, t
            fibers[key] += 1
            limits[key] = limit
            if left.keys().isdisjoint(right.keys()):
                assert r == m and len(residual) == 2 * m
                disjoint_fibers[(n, t)] += 1
    assert fibers
    assert all(count <= limits[key] for key, count in fibers.items())
    print(f"{'Signed' if signed else 'Squarefree'} bucketing: {sum(fibers.values()):,} pairs, "
          f"{len(fibers):,} outputs, max fiber {max(fibers.values())}")
    return fibers, disjoint_fibers


def log_ten_interval():
    # log 10 = 2 atanh(9/11). The positive series tail is bounded geometrically.
    z = Fraction(9, 11)
    terms = 120
    lower = sum(2 * z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    upper = lower + 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    scale = 10**12
    return Fraction(lower * scale // 1, scale), Fraction(-(-upper * scale // 1), scale)


def floor(value):
    return value.numerator // value.denominator


def prime_count_bounds(x_power, upper_power):
    # Bennett--Martin--O'Bryant--Rechnitzer, Theorem 1.2 for q=4.
    x, upper = 10**x_power, 10**upper_power
    assert x >= 8 * 10**9
    log_low, log_high = log_ten_interval()
    main = Fraction(upper - x, 2)
    error = Fraction(upper, 160 * upper_power) / log_low + Fraction(x, 160 * x_power) / log_low
    return (floor((main - error) / (upper_power * log_high)),
            floor((main + error) / (x_power * log_low)))


def verify_threshold(x_power, upper_power, m, signed, sector_scale):
    upper = 10**upper_power
    q_min, q_max = prime_count_bounds(x_power, upper_power)
    multiplier = 2**m if signed else 1
    # pi < 22/7, sin(phi) <= phi, and cos(phi) >= 1 - phi**2/2.
    scaled_angle = Fraction(11, 7) / sector_scale
    cosine_lower = 1 - scaled_angle**2 / (2 * upper**m)
    assert cosine_lower > Fraction(1, 2)
    assert scaled_angle**2 / cosine_lower < 2
    # Rational sector_scale times sqrt(upper**m), rounded upward exactly.
    sectors = ceiling_sqrt(
        (sector_scale.numerator**2 * upper**m + sector_scale.denominator**2 - 1)
        // sector_scale.denominator**2
    )
    m_min, m_max = multiplier * comb(q_min, m), multiplier * comb(q_max, m)
    close_pairs = Fraction(m_min**2, 2 * sectors) - Fraction(m_max, 2)
    capacity = 0
    for r in range(1, m + 1):
        u = upper**r
        # The integral bound for sum_{n <= u} sqrt(2n), rounded upward.
        crude = Fraction(2 * u + 3, 3) * ceiling_sqrt(2 * u)
        if signed:
            fibers = comb(2 * r, r) * 2 ** (m - r) * comb(q_max, m - r)
        else:
            fibers = comb(q_max - 2 * r, m - r)
        capacity += fibers * min(u * q_max, crude) if r < m else fibers * u * q_max
    assert close_pairs > capacity, (x_power, upper_power, m, signed)
    margin = close_pairs / capacity
    print(f"Certified threshold: m={m}, signed={signed}, n <= 10^{m * upper_power}; "
          f"lower/upper pair bound > {floor(1000 * margin) / 1000:.3f}")


def verify_three_terms_and_triples(limit):
    triples = 0
    products = 0
    for n in range(1, limit + 1):
        for a, c, b in combinations(range(n * n + 1, n * n + 2 * n + 1), 3):
            assert gcd(c, a) * gcd(c, b) < c, (n, a, c, b)
            triples += 1
        seen = set()
        for offsets in combinations_with_replacement(fermat_offsets(n), 3):
            value = product_of(n * n + t * t for t in offsets)
            assert value not in seen, (n, offsets)
            seen.add(value)
            products += 1
    print(f"Middle-base rigidity: {triples:,} triples in I_n through n = {limit}")
    print(f"Three-fold products: {products:,} exact products through n = {limit}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=5_000, help="Fermat-slice scan ceiling")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("--limit must be positive")
    verify_slices(args.limit)
    verify_three_terms_and_triples(50)
    primes = [p for p in primes_through(149) if p % 4 == 1]
    verify_buckets(primes, 3, False)
    _, disjoint_signed_fibers = verify_buckets(primes, 3, True)
    disjoint_signed = max(disjoint_signed_fibers.values())
    assert disjoint_signed > 1
    print(f"Signed disjoint-input fibers: maximum multiplicity {disjoint_signed}")
    verify_threshold(15, 17, 4, False, Fraction(3))
    verify_threshold(24, 26, 3, False, Fraction(3))
    verify_threshold(14, 16, 4, True, Fraction(6, 5))
    print("All verification checks passed.")


if __name__ == "__main__":
    main()
