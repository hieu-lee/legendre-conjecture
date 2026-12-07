#!/usr/bin/env python3
"""Replay the exact arithmetic and numerical Fourier examples in Paper 01."""

from cmath import exp
from fractions import Fraction
from itertools import combinations
from math import gcd, isclose, isqrt, pi, sin


def check(actual, expected, context):
    if actual != expected:
        raise AssertionError(f"{context}: got {actual}, expected {expected}")


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def is_squarefree(n):
    return all(n % (d * d) for d in range(2, isqrt(n) + 1))


def jacobi(a, n):
    """Jacobi symbol for a positive odd denominator, including n = 1."""
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def moment(n):
    return -Fraction(sum(a * jacobi(a, n) for a in range(1, n)), n)


def reduced_class_number(discriminant):
    count = 0
    for a in range(1, isqrt((-discriminant) // 3) + 1):
        for b in range(-a, a + 1):
            c, remainder = divmod(b * b - discriminant, 4 * a)
            if remainder or c < a or gcd(gcd(a, b), c) != 1:
                continue
            if b < 0 and (abs(b) == a or a == c):
                continue
            count += 1
    return count


def residues(d):
    return [n * n % d for n in range(d)]


def differences(values):
    return [value - values[(n + 1) % len(values)] for n, value in enumerate(values)]


def correlation(values):
    d = len(values)
    return [sum(x * values[(n + k) % d] for n, x in enumerate(values)) for k in range(d)]


def stats(d):
    r = differences(residues(d))
    return Fraction(sum(x * x for x in r), d**3), Fraction(
        sum(x * r[(n + 1) % d] for n, x in enumerate(r)), d**3
    )


def moment_sum(d):
    return sum((moment(e) for e in divisors(d) if e % 4 == 3), Fraction(0))


def squarefree_variance(d, h):
    numerator = d * d - 3 * d + 14 if d % 4 == 1 else (d - 2) * (d - 7)
    return Fraction(numerator, 6 * d * d) + 4 * h / d**2


def lag_one(d, h):
    return -Fraction(1, 12) + Fraction(4 - d % 8, 4 * d) + Fraction(13, 3 * d**2) + 4 * h / d**2


def verify_arithmetic():
    squarefree = [d for d in range(3, 302, 2) if is_squarefree(d)]
    primes = [p for p in range(3, 102, 2) if is_prime(p)]
    for d in range(1, 302):
        a = residues(d)
        r = differences(a)
        energy = sum(x * x for x in r)
        midpoint = a[(d - 1) // 2] if d % 2 else a[d // 2]
        check(
            6 * energy,
            d * (d * d + (-1 if d % 2 else 2)) - 24 * sum(a) + 12 * d * midpoint,
            ("summation by parts", d),
        )
        for n in (0, 1, d - 1):
            for k in (1, 2, d, d + 1, 2 * d + 3):
                block = sum(r[(n + j) % d] for j in range(k))
                check(block, a[n % d] - a[(n + k) % d], ("telescoping", d, n, k))
                if abs(block) >= d:
                    raise AssertionError(("block bound", d, n, k))
    for d in squarefree:
        a = residues(d)
        h = moment_sum(d)
        check(sum(a), d * (d - 1) // 2 - d * h, ("residue sum", d))
        check(stats(d)[0], squarefree_variance(d, h), ("variance", d))
        if d >= 5:
            check(stats(d)[1], lag_one(d, h), ("lag one", d))
        if d % 4 == 3:
            check(moment(d), Fraction(reduced_class_number(-d), 3 if d == 3 else 1),
                  ("reduced forms", d))
    for p in primes:
        h = moment(p) if p % 4 == 3 else Fraction(0)
        check(
            stats(p * p)[0],
            Fraction(p**4 - 3 * p * p + 12 * p + 2, 6 * p**4) + 4 * h / p**4,
            ("prime square variance", p),
        )
        if p >= 11:
            v, c = stats(p)
            base = 6 if p % 4 == 1 else 10
            check(v - c, Fraction(1, 4) + Fraction(p % 8 - base, 4 * p) - Fraction(2, p*p),
                  ("class-number cancellation", p))
    print(f"Arithmetic: 301 moduli, {len(squarefree)} odd squarefree moduli, "
          f"{len(primes)} odd prime squares")


def verify_weighted_blocks():
    sieve_weights = (Fraction(3, 5), Fraction(-2), Fraction(7, 3), Fraction(-1, 4))
    for n in range(12):
        for k in (1, 2, 9, 25):
            time_weights = [Fraction((-1)**j * (j + 1), j + 2) for j in range(k)]
            variation = abs(time_weights[0]) + abs(time_weights[-1]) + sum(
                abs(u - v) for u, v in zip(time_weights, time_weights[1:])
            )
            combined = Fraction(0)
            for d, weight in enumerate(sieve_weights, start=1):
                r = differences(residues(d))
                errors = []
                for j in range(k):
                    start, end = (n + j)**2, (n + j + 1)**2
                    count = sum(x % d == 0 for x in range(start + 1, end + 1))
                    open_count = sum(x % d == 0 for x in range(start + 1, end))
                    main = Fraction(end - start, d)
                    error = Fraction(r[(n + j) % d], d)
                    check(count, main + error, ("half-open count", n, j, d))
                    check(open_count, main + error - (end % d == 0), ("open count", n, j, d))
                    errors.append(count - main)
                combined += weight * sum(errors)
                if abs(sum(w * e for w, e in zip(time_weights, errors))) > variation / 2:
                    raise AssertionError(("Abel variation", n, k, d))
                phase_blocks = [sum(r[(i + j) % d] for j in range(k)) for i in range(d)]
                check(sum(phase_blocks), 0, ("mean block error", k, d))
                if Fraction(sum(x*x for x in phase_blocks), d**3) > Fraction(d - 1, d)**2:
                    raise AssertionError(("block variance", k, d))
            if abs(combined / k) > sum(map(abs, sieve_weights)) / k:
                raise AssertionError(("fixed-weight block error", n, k))
    print("Blocks: 48 weighted windows with exact endpoint, Abel and variance checks")


def verify_spectra_and_crt():
    moduli = [*range(1, 97), 127, 511]
    for d in moduli:
        a = residues(d)
        r = differences(a)
        aa, rr = correlation(a), correlation(r)
        check(sum(r), 0, ("zero mode", d))
        check(sum(rr), 0, ("covariance sum", d))
        check(
            rr, [2 * aa[k] - aa[(k - 1) % d] - aa[(k + 1) % d] for k in range(d)],
            ("exact spectral polynomial coefficients", d),
        )
        powers = []
        for k in range(d):
            kernel = [exp(-2j * pi * ((k * n) % d) / d) for n in range(d)]
            power = abs(sum(x * z for x, z in zip(r, kernel))) ** 2 / d**2
            baseline = abs(sum(x * z for x, z in zip(a, kernel))) ** 2 / d**2
            if not isclose(power, 4 * sin(pi * k / d)**2 * baseline,
                           abs_tol=1e-10, rel_tol=1e-10):
                raise AssertionError(("Fourier multiplier", d, k))
            powers.append(power)
        if not isclose(sum(powers), Fraction(rr[0], d), abs_tol=1e-10, rel_tol=1e-10):
            raise AssertionError(("Parseval", d))

    pairs = [(d, e) for d, e in combinations(range(1, 31), 2) if gcd(d, e) == 1]
    for d, e in pairs:
        r, s = differences(residues(d)), differences(residues(e))
        for k in range(e):
            check(sum(r[n % d] * s[(n + k) % e] for n in range(d * e)), 0,
                  ("CRT cross-covariance", d, e, k))
    print(f"Fourier and CRT: {len(moduli)} spectra (exact coefficients and floating DFT), "
          f"{len(pairs)} coprime pairs at every lag")


def print_tables():
    print("\nSquarefree d | A(d) | sum H(e) | V(d)")
    for d in (3, 5, 15, 21, 33, 35, 77, 105, 163):
        print(d, sum(residues(d)), moment_sum(d), stats(d)[0], sep=" | ")
    print("\nPrime p | C_1(p) | V(p)-C_1(p) | V(p^2)")
    for p in (11, 13, 17, 19, 23, 31, 43, 59, 71):
        v, c = stats(p)
        print(p, c, v - c, stats(p * p)[0], sep=" | ")
    print("\nModulus d | xi | 4*sin(pi*xi/d)^2")
    for d in (31, 127, 511):
        print(d, 1, f"{4 * sin(pi / d)**2:.8f}", sep=" | ")
    print("\nCoprime pair | lag | cross-sum")
    for d, e, k in ((3, 5, 0), (5, 9, 1), (7, 12, 4), (15, 28, 17)):
        r, s = differences(residues(d)), differences(residues(e))
        total = Fraction(sum(r[n % d] * s[(n + k) % e] for n in range(d * e)), d * e)
        print((d, e), k, total, sep=" | ")


def main():
    verify_arithmetic()
    verify_weighted_blocks()
    verify_spectra_and_crt()
    print_tables()
    print("\nAll checks passed.")


if __name__ == "__main__":
    main()
