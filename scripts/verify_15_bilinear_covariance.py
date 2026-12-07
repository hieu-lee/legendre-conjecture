#!/usr/bin/env python3
"""Replay Paper 15 with exact rational arithmetic and a numerical Fourier check."""

import cmath
import math
from fractions import Fraction
from functools import lru_cache


def residue_difference(d, n):
    return n * n % d - (n + 1) ** 2 % d


def frac_sq(d, n):
    return Fraction(n * n % d, d)


@lru_cache(maxsize=None)
def covariance(d, e, k=0):
    period = math.lcm(d, e)
    total = sum(
        residue_difference(d, n) * residue_difference(e, n + k)
        for n in range(period)
    )
    return Fraction(total, period * d * e)


def mobius(n):
    sign = 1
    for p in range(2, math.isqrt(n) + 1):
        if n % p == 0:
            n //= p
            sign = -sign
            if n % p == 0:
                return 0
    return -sign if n > 1 else sign


def divisors(n):
    for d in range(1, math.isqrt(n) + 1):
        if n % d == 0:
            yield d
            if d * d != n:
                yield n // d


def jacobi(a, n):
    result = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                result = -result
        a, n = n, a
        if a % 4 == n % 4 == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


@lru_cache(maxsize=None)
def moment(n):
    return -Fraction(sum(x * jacobi(x, n) for x in range(1, n)), n)


def two_term(e):
    v = jacobi(2, e)
    return 2 * v * (2 - v) * moment(e) if e % 4 == 3 else 0


def beta_two(m):
    return Fraction(1 + sum(two_term(e) for e in divisors(m)), m)


def three_term(e):
    if e % 4 == 1:
        return -Fraction(3, 2) * moment(3 * e)
    return (-6 if e % 12 == 7 else 3) * moment(e)


def projected_frac(g, a, n):
    return sum(frac_sq(g * a, n + g * t) for t in range(a)) / a


def check_projection(primes):
    for d in range(1, 24, 2):
        for e in range(1, 24, 2):
            for k in range(math.gcd(d, e)):
                assert covariance(d, 2 * e, k) == covariance(d, e, k) / 2, (d, e, k)
    for g in range(1, 13):
        for q in primes:
            if q > 31 or g % q == 0:
                continue
            base = projected_frac(g, q, 0)
            for n in range(g):
                x = n * n % g
                c = x * pow(g, -1, q) % q
                expected = Fraction(x, g * q) + Fraction(
                    jacobi(g, q) * sum(jacobi(j, q) for j in range(c)), q
                )
                assert projected_frac(g, q, n) - base == expected, (g, q, n)
    print("Dyadic law and prime CRT subinterval projection match exactly.")


def check_small_bases(primes):
    for m in range(1, 302, 2):
        if not mobius(m):
            continue
        assert covariance(2, 2 * m) == beta_two(m) / 4, m
        if m % 3:
            expected = Fraction(2, 27 * m) * (
                1 + sum(three_term(e) for e in divisors(m) if e > 1)
            )
            assert covariance(3, 3 * m) == expected, m
    for q in primes:
        multiplier = 1 if q % 4 == 1 else 1 + (-6 if q % 8 == 3 else 2) * moment(q)
        assert covariance(2, 2 * q) == Fraction(multiplier, 4 * q), q
        if q != 3:
            assert covariance(3, 3 * q) == Fraction(2, 27 * q) * (1 + three_term(q)), q
    for g in (2, 3):
        for a in range(1, 26, 2):
            for b in range(1, 26, 2):
                if math.gcd(a, b) != 1:
                    continue
                for k in range(g):
                    expected = (
                        covariance(g, g * a) * covariance(g, g * b)
                        * covariance(g, g, k) / covariance(g, g) ** 2
                    )
                    assert covariance(g * a, g * b, k) == expected, (g, a, b, k)
    print("Exact class-number covariance table")
    print("    m             C(2,2m)             C(3,3m)")
    for m in (1, 5, 7, 11, 13, 35, 65, 77):
        print(f"{m:5d} {str(covariance(2, 2 * m)):>19} {str(covariance(3, 3 * m)):>19}")


def prime_moment(p):
    return moment(p) if p % 4 == 3 else Fraction(0)


def tower_mean(p, m):
    c = (m + 1) // 2
    return (
        (1 - Fraction(1, p ** c)) / 2
        - prime_moment(p) * Fraction(p ** c - 1, p ** m * (p - 1))
    )


def tower_variance(p, m):
    d = p ** m
    midpoint = (3 * d + 1) if d % 4 == 1 else (d + 1)
    return (
        Fraction(d * d - 1, 6 * d * d)
        + Fraction(midpoint, 2 * d * d)
        - 4 * tower_mean(p, m) / d
    )


def check_tower():
    for p in (3, 5, 7, 11, 13, 19):
        for m in range(7):
            d = p ** m
            if d > 20000:
                break
            mean = Fraction(sum(n * n % d for n in range(d)), d * d)
            assert mean == tower_mean(p, m), (p, m)
            if m > 0:
                assert covariance(d, d) == tower_variance(p, m), (p, m)
            if m < 2:
                continue
            scale = p ** (m - 1)
            delta = Fraction(scale - 1, 2 * scale) - tower_mean(p, m - 2)
            for k in range(p):
                endpoint = residue_difference(p, p - 1 - k) - residue_difference(p, -k)
                expected = covariance(p, p, k) / scale + delta * endpoint / (p * p)
                assert covariance(p, d, k) == expected, (p, m, k)
            zero_lag = (
                covariance(p, p) / scale + Fraction(p ** (m // 2) - 1, p ** (m + 1))
                + 2 * prime_moment(p) * Fraction(
                    p ** ((m - 1) // 2) - 1, d * (p - 1)
                )
            )
            assert covariance(p, d) == zero_lag, (p, m)
        assert covariance(p, p ** 2) == covariance(p, p) / p + Fraction(p - 1, p ** 3)
        assert covariance(p, p ** 3) == (
            covariance(p, p) / p ** 2 + Fraction(p - 1, p ** 4) + 2 * prime_moment(p) / p ** 3
        )
        expected = (
            covariance(p ** 2, p ** 2) / p + Fraction(p - 1, p ** 5)
            + Fraction(p * p + 2, p ** 4) * (Fraction(1 - p, 2 * p) + prime_moment(p))
        )
        assert covariance(p ** 2, p ** 3) == expected, p
    print("Prime-power means, variances, full lag periods, and square/cube cross terms match exactly.")


@lru_cache(maxsize=None)
def normalized_dft(d, k):
    return sum(
        (n * n % d) * cmath.exp(-math.tau * 1j * ((k * n) % d) / d)
        for n in range(d)
    ) / (d * d)


def spectrum(D, weight):
    return {
        q: math.fsum(
            4 * math.sin(math.pi * a / q) ** 2 * abs(sum(
                float(weight[d]) * normalized_dft(d, d // q * a)
                for d in range(q, D + 1, q)
            )) ** 2
            for a in range(1, q) if math.gcd(a, q) == 1
        )
        for q in range(2, D + 1)
    }


def check_spectrum():
    print("Möbius sieve variance and numerical Fourier replay")
    print("    D          direct       spectral    abs. error")
    for D in (5, 15, 25, 35, 45):
        weight = {d: mobius(d) for d in range(1, D + 1)}
        support = [d for d in weight if weight[d]]
        direct = sum(weight[d] * weight[e] * covariance(d, e) for d in support for e in support)
        modes = spectrum(D, weight)
        spectral = math.fsum(modes.values())
        assert math.isclose(float(direct), spectral, rel_tol=0, abs_tol=2e-12), D
        q2 = sum(mobius(m) * beta_two(m) for m in range(1, D // 2 + 1, 2) if mobius(m))
        assert math.isclose(modes[2], float(q2 * q2 / 4), rel_tol=0, abs_tol=2e-12), D
        print(f"{D:5d} {float(direct):15.10f} {spectral:14.10f} {abs(float(direct) - spectral):13.2e}")

    for cutoff in (15, 31, 63, 127, 255, 511, 799):
        support = [m for m in range(1, cutoff + 1, 2) if mobius(m)]
        direct = sum(mobius(m) * beta_two(m) for m in support)
        expanded = sum(
            mobius(e) * Fraction(two_term(e) if e > 1 else 1, e) * sum(
                Fraction(mobius(r), r) for r in range(1, cutoff // e + 1, 2)
                if math.gcd(e, r) == 1
            )
            for e in support
        )
        assert direct == expanded, cutoff
    for n in range(1, 1600):
        odd_part = mobius(n) if n % 2 else 0
        local_term = -mobius(n // 2) if n % 4 == 2 else 0
        assert odd_part + local_term == mobius(n), n
    print("q=2 mode, odd divisor convolution, and removal of the local Möbius factor at 2 verified.")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the verification assertions execute.")
    primes = [
        p for p in range(3, 400, 2)
        if all(p % j for j in range(3, math.isqrt(p) + 1, 2))
    ]
    check_projection(primes)
    check_small_bases(primes)
    check_tower()
    check_spectrum()


if __name__ == "__main__":
    main()
