#!/usr/bin/env python3
"""Reproduce the finite tables and exact certificates for Breakthrough 08."""

from collections import Counter
from itertools import combinations_with_replacement
from math import gcd, isqrt, log


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def trial_primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def factor(value, primes):
    factors = {}
    for p in primes:
        if p * p > value:
            break
        while value % p == 0:
            factors[p] = factors.get(p, 0) + 1
            value //= p
    if value > 1:
        factors[value] = 1
    return factors


def integer_rank(rows):
    """Use fraction-free elimination over Q, which detects Z-relations."""
    pivots = {}
    for row in rows:
        while row:
            column = min(row)
            if column not in pivots:
                pivots[column] = row
                break
            prior = pivots[column]
            pivot, coefficient = prior[column], row[column]
            row = {
                p: entry
                for p in row.keys() | prior.keys()
                if (entry := pivot * row.get(p, 0) - coefficient * prior.get(p, 0))
            }
            common = gcd(*row.values())
            if common > 1:
                row = {p: entry // common for p, entry in row.items()}
    return len(pivots)


def verify_fermat(limit):
    samples = {10, 100, 1000, 2310, 10000}
    primes = trial_primes(limit + 1)
    print("n     |F|     R         Pmax       small       private       fraction")
    max_residual = 0
    for n in range(1, limit + 1):
        cutoff = 2 * isqrt(2 * n)
        terms = [n * n + t * t for t in range(1, cutoff // 2 + 1) if gcd(n, t) == 1]
        factors = [factor(term, primes) for term in terms]
        mass = Counter()
        residual = []
        private = set()
        for term, row in zip(terms, factors):
            reconstructed = 1
            large = {p for p in row if p >= cutoff}
            for p, exponent in row.items():
                require((p == 2 and exponent == 1) or p % 4 == 1, (n, term, p))
                require(p < cutoff or exponent <= 3, (n, term, p, exponent))
                reconstructed *= p**exponent
            require(reconstructed == term and not large & private, (n, term, row))
            mass.update(row)
            private.update(large)
            if not large:
                residual.append(row)
        max_residual = max(max_residual, len(residual))
        require(integer_rank(residual) == len(residual), (n, residual))
        small = sum(e * log(p) for p, e in mass.items() if p < cutoff)
        large = sum(mass[p] * log(p) for p in private)
        term_count = len(terms) - len(residual)
        require(large <= min(len(private), term_count) * log(n * n + 2 * n) + 1e-10, n)
        if n in samples:
            print(f"{n:5} {len(terms):4} {len(private):5} {max(mass):12}"
                  f" {small:11.3f} {large:13.3f} {large / (large + small):12.6f}")
    print(f"Exact integer rank: all {limit:,} slices independent."
          f" Maximum residual matrix size: {max_residual} rows.")


def multiply(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def associate_rep(z):
    a, b = z
    return max((a, b), (-b, a), (-a, -b), (b, -a))


def annulus(n):
    return [(a, b) for a in range(1, n + 1)
            for b in range(isqrt(n * n - a * a) + 1, isqrt(n * n + 2 * n - a * a) + 1)]


def sidon_collision(points):
    products = {}
    for z, w in combinations_with_replacement(points, 2):
        product = associate_rep(multiply(z, w))
        if product in products:
            return (*products[product], z, w)
        products[product] = (z, w)
    return None


def verify_gaussian():
    for n in range(1, 101):
        collision = sidon_collision(annulus(n))
        require((collision is None) == (n <= 5), (n, collision))
    print("Gaussian unit-class Sidon: exactly n = 1, 2, 3, 4, 5 in [1,100].")
    print("Primitive first-octant counts (a >= b > 0)")
    primes = trial_primes(501)
    for n in (1, 5, 6, 25, 50, 100, 200, 500):
        count = sum(a >= b and gcd(a, b) == 1 for a, b in annulus(n))
        from_norms = 0
        for m in range(n * n + 1, (n + 1) ** 2):
            if m == 2:
                from_norms += 1
                continue
            row = factor(m, primes)
            if row.get(2, 0) <= 1 and all(p == 2 or p % 4 == 1 for p in row):
                split_count = sum(p % 4 == 1 for p in row)
                from_norms += 2 ** (split_count - 1)
        require(count == from_norms, (n, count, from_norms))
        print(f"{n:3} {count:4}")


def verify_factor_graph(combine_conjugates, stopping_n):
    maximum = stopping_n * (stopping_n + 2) // 2
    weights = Counter()
    for a in range(1, isqrt(maximum) + 1):
        high = isqrt(maximum - a * a)
        if combine_conjugates:
            high = min(a, high)
        for b in range(high + 1):
            weights[a * a + b * b] += 1
    for n in range(1, stopping_n + 1):
        neighbors = {}
        for a in range(2, n + 1):
            for b in range(n * n // a + 1, (n * n + 2 * n) // a + 1):
                neighbors.setdefault(a, []).append(b)
                neighbors.setdefault(b, []).append(a)
        witness = next((a for a in sorted(neighbors) if weights[a] >= 2
                        and sum(weights[b] for b in neighbors[a]) >= 2), None)
        require((witness is None) == (n < stopping_n), (n, witness))
    print(f"First factor C4 ({'units and conjugation' if combine_conjugates else 'units'}):"
          f" n = {stopping_n}, norm {witness}, neighbors {neighbors[witness]}.")


def verify_pell():
    print("j          n            q          c      smaller norm       larger norm")
    s, u = 0, 1
    for j in range(1, 7):
        s, u = 3 * s + 4 * u, 2 * s + 3 * u
        c = 2 * s - 1
        q = c * c + 4
        n = (q + c) // 2
        a, b = q * (s * s + 1), q * (2 * u * u)
        require(s * s - 2 * u * u == -2 and q + c == 2 * n, (j, s, u))
        require(a == n * n + 1 and b == a + q <= n * (n + 2), (j, n, q))
        require(2 * n <= c * c + 5 * c, (j, n, c))
        print(f"{j} {n:12} {q:12} {c:10} {a:17} {b:17}")


def main():
    verify_fermat(10_000)
    verify_gaussian()
    verify_factor_graph(False, 6)
    verify_factor_graph(True, 35)
    verify_pell()


if __name__ == "__main__":
    main()
