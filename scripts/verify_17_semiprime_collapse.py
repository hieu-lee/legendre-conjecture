#!/usr/bin/env python3
"""Replay the numerical checks for Breakthrough 17 with Python 3.9+."""

import cmath
import math
import re
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from itertools import combinations

if not __debug__:
    raise SystemExit("Run without -O so that verification assertions are enabled.")


def log_series(x, terms):
    """Enclose log(x) for 1 <= x <= 2 by a rational geometric tail."""
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    total = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    error = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return total, total + error


def log_bounds(x, terms=24):
    assert x > 0
    if x < 1:
        lo, hi = log_bounds(1 / x, terms)
        return -hi, -lo
    shifts = 0
    while x > 2:
        x /= 2
        shifts += 1
    lo, hi = log_series(x, terms)
    two_lo, two_hi = log_series(Q(2), terms)
    return lo + shifts * two_lo, hi + shifts * two_hi


def log_combination(*terms):
    lo = hi = Q(0)
    for coefficient, argument in terms:
        a, b = log_bounds(argument)
        lo += min(coefficient * a, coefficient * b)
        hi += max(coefficient * a, coefficient * b)
    return lo, hi


def cofactor_lines():
    k, ell = Q(13, 84), Q(55, 84)
    pairs = [(k, ell)]
    for _ in range(5):
        k, ell = k / (2 * k + 2), (k + ell + 1) / (2 * k + 2)
        pairs.append((ell - Q(1, 2), k + Q(1, 2)))
    lines = []
    for k, ell in pairs:
        a = 4 * (ell - k)
        c = 3 + 2 * k - 4 * ell
        assert a > 0 and c > 0
        lines.append(((1 - 2 * k) / a, 1 - c / a))
    return lines


def semiprime_integral(lines, width):
    """Integrate 4/D(1-e) by splitting at the rational line crossings."""
    breaks = {Q(0), width}
    for (a, b), (c, d) in combinations(lines, 2):
        if b != d and 0 < (c - a) / (b - d) < width:
            breaks.add((c - a) / (b - d))

    exact_lo = exact_hi = darboux_lo = darboux_hi = simpson = error = Q(0)
    cuts = sorted(breaks)
    for left, right in zip(cuts, cuts[1:]):
        a, b = max(lines, key=lambda line: line[0] + line[1] * (left + right) / 2)
        assert min(a + b * left, a + b * right) > 0
        if b:
            lo, hi = log_combination((4 / b, (a + b * right) / (a + b * left)))
        else:
            lo = hi = 4 * (right - left) / a
        exact_lo += lo
        exact_hi += hi

        # On an affine piece 4/D is monotone. Bound the fourth derivative
        # on the same piece for an independent composite Simpson enclosure.
        panels = 64
        step = (right - left) / panels
        samples = [4 / (a + b * (left + i * step)) for i in range(panels + 1)]
        darboux_lo += step * sum(map(min, zip(samples, samples[1:])))
        darboux_hi += step * sum(map(max, zip(samples, samples[1:])))
        simpson += step / 3 * (
            samples[0] + samples[-1] + 4 * sum(samples[1:-1:2]) + 2 * sum(samples[2:-1:2])
        )
        fourth = 96 * b**4 / min(a + b * left, a + b * right)**5
        error += (right - left) * step**4 * fourth / 180

    assert darboux_lo <= exact_lo <= exact_hi <= darboux_hi
    assert simpson - error <= exact_lo <= exact_hi <= simpson + error
    return exact_lo, exact_hi, simpson, error


def richert_ratio(a, b, d0, pieces):
    penalty_lo = penalty_hi = Q(0)
    previous = a
    for start, stop, intercept, slope in pieces:
        k = 1 - slope
        assert start == previous and start < stop
        for r in (start, stop):
            assert 0 < intercept - k * r <= 3 * a
        lo, hi = log_combination(
            (1 / intercept, stop / start),
            (1 / (b * k) - 1 / intercept, (intercept - k * stop) / (intercept - k * start)),
        )
        penalty_lo += lo
        penalty_hi += hi
        previous = stop
    assert previous == b and 2 < d0 / a <= 4
    lo, hi = log_combination((1 / d0, d0 / a - 1))
    assert 0 < lo and 0 < penalty_lo
    return penalty_lo / hi, penalty_hi / lo


def verify_constants():
    lines = cofactor_lines()
    level = max(a + b / 7 for a, b in lines)
    assert level == Q(43, 98) > Q(5, 14)
    print(f"Exponent-pair level D(6/7) = {level} > 5/14")
    print("Band start        Integral enclosure                   Simpson ± error")
    for start, low, high in [
        (Q(4, 5), "1.932847201157", "1.932847201158"),
        (Q(99, 125), "1.999680289392", "1.999680289393"),
    ]:
        lo, hi, simpson, error = semiprime_integral(lines, 1 - start)
        assert Q(low) <= lo <= hi <= Q(high) < 2
        print(f"{str(start):>10}   [{low}, {high}]   {float(simpson):.12f} ± {float(error):.2e}")

    a, b, d, cut = Q(1, 16), Q(199, 1000), Q(249, 1000), Q(1, 8)
    penalty5 = [(a, cut, d, Q(0)), (cut, b, Q(1, 3) - Q(1, 1000), Q(-2, 3))]
    for start, stop, intercept, slope in penalty5:
        for r in (start, stop):
            level = intercept + slope * r
            assert r < level < Q(1, 4) and 3 * level + 2 * r < 1
    print("\nCofactor   Richert ratio   Eta    Eta + K/b     Limit")
    for limit, a, b, d, eta, k, pieces, ceiling in [
        (6, a, b, d, Q(9, 10), Q(1), penalty5, Q("0.851688013810")),
        (4, Q(3, 32), Q(37, 100), Q(3, 8), Q(5, 4), Q(101, 100), None,
         Q("1.200072597034")),
        (3, Q(199, 800), Q(99, 100), Q(199, 200), Q(5, 4), Q(43, 25), None,
         Q("1.234262221610")),
    ]:
        lo, hi = richert_ratio(a, b, d, pieces or [(a, b, d, Q(0))])
        assert lo <= hi < ceiling < eta and eta + k / b < limit
        print(f"P_{limit-1:<7} {float(hi):.12f}  {float(eta):.2f}   {float(eta + k / b):.9f}    {limit}")

    log3_lo, log3_hi = log_bounds(Q(3))
    mean_lo, mean_hi = log_combination((2, Q(5, 3)))
    excess_lo, excess_hi = log3_lo / mean_hi - 1, log3_hi / mean_lo - 1
    assert Q("0.07533") < excess_lo <= excess_hi < Q("0.07534")
    _, reference_hi = log_combination((2, Q(5000, 3003)))
    tail = Q(1, 95)
    comparison_margin = log3_lo - reference_hi - tail - Q(1, 20)
    absolute_margin = log3_lo - tail - Q(27, 25)
    assert comparison_margin > Q("0.01843") and absolute_margin > Q("0.00808")
    print(f"Prime-free excess {float(excess_lo):+.6%}")
    print(f"Reduction margins {float(comparison_margin):.9f} (comparison), "
          f"{float(absolute_margin):.9f} (absolute cap)")


def verify_minorant():
    """Enclose the cutoff for the sinc^6 minorant with radius 29/25."""
    radius = Q(29, 25)

    def coefficients(left, order):
        # The Fourier transform of sinc^6, divided by pi, is the
        # sixfold convolution of the uniform law on [-1, 1], times two.
        active = range((left + 6) // 2 + 1)
        return [
            sum(Q((-1)**j * math.comb(6, j) * math.comb(5 - order, i)
                  * (left + 6 - 2*j)**(5 - order - i))
                for j in active) * math.prod(range(6 - order, 6)) / 3840
            for i in range(6 - order)
        ]

    transform_at_zero = coefficients(0, 0)[0] + coefficients(0, 2)[0] / radius**2
    pieces = []
    for left in (0, 2, 4):
        deriv = coefficients(left, 1)
        for i, value in enumerate(coefficients(left, 3)):
            deriv[i] += value / radius**2
        pieces.append(deriv)

    # On [2,4] and [4,6] the Bernstein coefficients certify a nonpositive sign.
    for deriv in pieces[1:]:
        assert all(sum(deriv[i] * 2**i * Q(math.comb(j, i), math.comb(4, i))
                       for i in range(j + 1)) <= 0 for j in range(5))
    signed = sum(coefficient * (left * Q(2**(i + 1), i + 1) + Q(2**(i + 2), i + 2))
                 for left, deriv in zip((0, 2, 4), pieces)
                 for i, coefficient in enumerate(deriv))
    assert signed == -1

    # On [0,2] the derivative is t times a strictly decreasing cubic.
    zero, a, b, c, d = pieces[0]
    assert zero == 0 and d < 0 and (2*c)**2 < 12*d*b
    def cubic(t):
        return a + b*t + c*t*t + d*t**3

    lo, hi = Q(0), Q(2)
    assert cubic(lo) > 0 > cubic(hi)
    for _ in range(24):
        mid = (lo + hi) / 2
        if cubic(mid) > 0:
            lo = mid
        else:
            hi = mid
    positive_lo = sum(coefficient * lo**(i + 2) / (i + 2)
                      for i, coefficient in enumerate(pieces[0]))
    positive_hi = positive_lo + (hi - lo) * hi**2 * cubic(lo)
    lower = transform_at_zero / (2 * radius * (1 + 2 * positive_hi))
    upper = transform_at_zero / (2 * radius * (1 + 2 * positive_lo))
    assert Q("0.1569703") < lower <= upper < Q("0.1569705")
    print("Sinc^6 minorant cutoff lies in (0.1569703, 0.1569705)")


def prime_table(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = b"\x00" * ((limit - p*p) // p + 1)
    return [match.start() for match in re.finditer(b"\x01", flags)]


def floor_nine_fifths(n):
    target = n**9
    lo, hi = n, n*n + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**5 <= target:
            lo = mid
        else:
            hi = mid
    assert lo**5 <= target < (lo + 1)**5
    return lo


def semiprime_mass(primes, logs, n, width, cutoff=None):
    base = n*n
    stop = base + width
    terms = []
    for p, log_p in zip(primes, logs):
        if p*p >= stop or (cutoff is not None and p**1000 > cutoff):
            break
        if p**3 <= n:
            continue
        low = max(p, base // p)
        count = bisect_right(primes, stop // p) - bisect_right(primes, low) if low < stop // p else 0
        terms.append(count * log_p)
    return math.fsum(terms)


def verify_squares():
    # The full N=2048 block ends at (2N)^2.
    primes = prime_table(4096**2)
    logs = [math.log(p) for p in primes]
    masses = [0.0] * 4096
    for n in range(1, 4096):
        left = bisect_right(primes, n*n)
        right = bisect_left(primes, (n + 1)**2)
        assert left < right, f"Empty square interval at {n}"
        masses[n] = math.fsum(logs[left:right])

    max_mass = max_difference = (-math.inf, 0)
    above_tolerance = 0
    for n in range(1, 2001):
        width = floor_nine_fifths(n)
        cutoff = n**999
        full = semiprime_mass(primes, logs, n, 2*n)
        short = semiprime_mass(primes, logs, n, 2*n, cutoff)
        long = semiprime_mass(primes, logs, n, width, cutoff)
        difference = short / n - 2 * long / width
        assert 0 <= short <= full
        max_mass = max(max_mass, (full / n, n))
        max_difference = max(max_difference, (difference, n))
        above_tolerance += difference > 0.05

    print("\nSquare intervals n = 1..2000 (exact counts, floating log weights)")
    print(f"Max S_*(n)/n   {max_mass[0]:.9f} at n={max_mass[1]}")
    print(f"Max D_beta(n)/n {max_difference[0]:.9f} at n={max_difference[1]}")
    print(f"D_beta(n)/n > 1/20 in {above_tolerance} finite cells")
    print("\nDyadic N    Aligned fourth moment / (2N)^4")
    for exponent in range(12):
        n = 2**exponent
        ratio = math.fsum(max(0, 2*i - masses[i])**4 for i in range(n, 2*n)) / (2*n)**4
        assert ratio < 1
        print(f"{n:>8}    {ratio:.12e}")


def verify_completion():
    cases = 0
    for q in range(2, 201):
        flat = 1
        remaining = q
        for p in range(2, q + 1):
            exponent = 0
            while remaining % p == 0:
                remaining //= p
                exponent += 1
            flat *= p ** ((exponent + 1) // 2)
        assert q % flat == 0
        assert flat == next(d for d in range(1, q + 1) if d*d % q == 0)
        period = []
        for n in range(q):
            a, b = n*n, (n + 1)**2
            assert ((b % q) == 0) == ((n + 1) % flat == 0)
            discrepancy = Q((b - 1) // q - a // q) - Q(2*n, q)
            completion = Q(a % q - b % q + 1, q) - int((n + 1) % flat == 0)
            assert discrepancy == completion
            period.append(discrepancy)
        bias = sum(period) / q
        assert bias == Q(1, q) - Q(1, flat)
        squarefree = all(q % (d*d) for d in range(2, math.isqrt(q) + 1))
        assert (bias == 0) == squarefree
        cases += len(period)
    print(f"\nQuadratic completion: {cases:,} rational identities and 199 period biases")


def character_samples(q, support):
    for generator in range(2, q):
        powers = [pow(generator, i, q) for i in range(q - 1)]
        if len(set(powers)) == q - 1:
            break
    else:
        raise AssertionError(f"No primitive root for q={q}")
    indices = {residue: i for i, residue in enumerate(powers)}
    roots = [cmath.exp(math.tau * 1j * i / (q - 1)) for i in range(q - 1)]
    for k in range(q - 1):
        terms = [weight * roots[k * indices[m % q] % (q - 1)] for m, weight in support]
        yield complex(math.fsum(z.real for z in terms), math.fsum(z.imag for z in terms))


def verify_characters():
    print("\nModulus  Nonunit removals  Unmollified error  Mollified error")
    for q in (13, 17, 19, 23, 29, 31, 53):
        stripped = 0
        max_plain = max_mollified = 0.0
        for n in range(2, 7):
            support = [(p**k, math.log(p))
                       for p in prime_table((n + 1)**2)
                       for k in range(1, ((n + 1)**2).bit_length())
                       if n*n < p**k < (n + 1)**2]
            usable = [(m, weight) for m, weight in support if m % q]
            stripped += len(support) - len(usable)
            assert len({m % q for m, _ in usable}) == len(usable)
            values = list(character_samples(q, usable))
            squares = [abs(z)**2 for z in values]
            diagonal = math.fsum(weight**2 for _, weight in usable)
            correction = math.fsum(weight for _, weight in usable)**2 / (q - 1)
            max_plain = max(max_plain, abs(math.fsum(squares) / (q - 1) - diagonal),
                            abs(math.fsum(squares[1:]) / (q - 1) - (diagonal - correction)))

            # Choose a two-term support whose two product residue sets are disjoint.
            residues = {m % q for m, _ in usable}
            d = next(d for d in range(2, q) if residues.isdisjoint(m * d % q for m in residues))
            mollifier = [(1, 0.25), (d, -0.5)]
            expected = diagonal * math.fsum(coefficient**2 for _, coefficient in mollifier)
            products = zip(values, character_samples(q, mollifier))
            observed = math.fsum(abs(z * w)**2 for z, w in products) / (q - 1)
            max_mollified = max(max_mollified, abs(observed - expected))

            # Also exercise a common height-safe modulus, on the full support.
            large_q = 101
            assert max(m for m, _ in support) * 2 < large_q
            assert len({m * j for m, _ in support for j in (1, 2)}) == 2 * len(support)
            products = zip(character_samples(large_q, support),
                           character_samples(large_q, [(1, 0.25), (2, -0.5)]))
            observed = math.fsum(abs(z * w)**2 for z, w in products) / (large_q - 1)
            expected = math.fsum(weight**2 for _, weight in support) * (0.25**2 + 0.5**2)
            assert abs(observed - expected) < 1e-13

        assert max_plain < 1e-13 and max_mollified < 1e-13
        print(f"{q:>7}  {stripped:>16}  {max_plain:>17.2e}  {max_mollified:>16.2e}")


def main():
    verify_constants()
    verify_minorant()
    verify_completion()
    verify_characters()
    verify_squares()
    print("\nAll Breakthrough 17 checks passed.")


if __name__ == "__main__":
    main()
