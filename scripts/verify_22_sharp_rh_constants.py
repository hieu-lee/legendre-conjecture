#!/usr/bin/env python3
"""Replay the numerical and finite certificates for Paper 22 with Python 3.9+."""

from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from math import comb, factorial, isqrt, prod

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


SCALE = 10**40
GRID = 65536
SAMPLE_ERROR = SCALE // 10**17


def atan_bounds(inverse, terms):
    """Bracket arctan(1/inverse) by consecutive alternating partial sums."""
    total = sum(
        Fraction((-1)**k, (2*k + 1) * inverse**(2*k + 1)) for k in range(terms)
    )
    other = total + Fraction((-1)**terms, (2*terms + 1) * inverse**(2*terms + 1))
    return min(total, other), max(total, other)


def pi_floor():
    lo5, hi5 = atan_bounds(5, 32)
    lo239, hi239 = atan_bounds(239, 12)
    lo = (16*lo5 - 4*hi239) * SCALE
    hi = (16*hi5 - 4*lo239) * SCALE
    assert lo // 1 == hi // 1 and 3 < lo / SCALE < hi / SCALE < Fraction(22, 7)
    return lo // 1


def trig_table(pi):
    """Fixed-point rotation table. The Euclidean error per rotation is < 6/SCALE."""
    quarter = GRID // 4
    angle = pi * 2 // GRID
    q = Fraction(angle, SCALE)
    sin_step = sum((-1)**k * q**(2*k + 1) / factorial(2*k + 1) for k in range(5))
    cos_step = sum((-1)**k * q**(2*k) / factorial(2*k) for k in range(6))
    assert q**11 / factorial(11) < Fraction(1, SCALE)
    assert q**12 / factorial(12) < Fraction(1, SCALE)
    s, c = sin_step * SCALE // 1, cos_step * SCALE // 1
    sine, cosine = 0, SCALE
    table = []
    for _ in range(quarter):
        table.append((sine, cosine))
        sine, cosine = (sine*c + cosine*s) // SCALE, (cosine*c - sine*s) // SCALE
    # True rotations preserve Euclidean norm. The computed vectors stay within
    # 10^-34 of unit length by the recurrence e_{k+1} <= (1+5/SCALE)e_k+6/SCALE.
    assert 8 * quarter < 10**6
    return table


def fourier_sample(a, index, pi, table):
    """Return |F_a(index/GRID)| scaled, with error at most SAMPLE_ERROR."""
    if index == 0:
        return (2 * (1 - Fraction(a, 1500)) * SCALE) // 1
    quarter, offset = divmod(index % GRID, GRID // 4)
    sine, cosine = table[offset]
    sine, cosine = ((sine, cosine), (cosine, -sine), (-sine, -cosine), (-cosine, sine))[quarter]
    q = 2*pi*index // GRID
    # q/SCALE >= 1/16384, with error < 4098/SCALE up to x=2048.
    # Bounds for the partial derivatives in q and (sin, cos) are
    # 22*8192^4 and 10*8192^3, respectively.
    numerator = (
        2*(500 - a)*sine*SCALE*q*q - 4*a*cosine*SCALE**2*q + 4*a*sine*SCALE**3
    )
    return abs(numerator // (500*q**3))


def upper_tail(a, pi, cutoff):
    """Integrate the square of the termwise 1/x, 1/x^2, 1/x^3 majorant."""
    p = Fraction(pi, SCALE)
    terms = [Fraction(500 - a, 500)/p, Fraction(a, 500)/p**2, Fraction(a, 1000)/p**3]
    integral = sum(
        left*right / ((i + j + 1) * cutoff**(i + j + 1))
        for i, left in enumerate(terms) for j, right in enumerate(terms)
    )
    endpoint = sum(term / cutoff**(i + 1) for i, term in enumerate(terms))
    return integral, endpoint


def sunrise_bounds(a, pi, table):
    """Enclose 4 int_0^infty sup_{y>=x} |F_a(y)|^2 dx / F_a(0)^2."""
    cutoff = 2048
    tail, endpoint = upper_tail(a, pi, cutoff)
    upper = -(-endpoint.numerator * SCALE // endpoint.denominator)
    lower = lower_sum = upper_sum = 0
    right = fourier_sample(a, cutoff * GRID, pi, table)
    # Interpolate F linearly on each cell with error <= h^2 sup|F''|/8.
    # Globally |F''| <= 8*pi^2/3 < 27. Integration by parts with
    # the increasing t^2*(1-a*t^2/500) gives |F''(x)| < 26/x.
    for start, stop, stride in ((128, cutoff, 4096), (16, 128, 512), (2, 16, 32), (0, 2, 1)):
        for idx in range(stop*GRID - stride, start*GRID - 1, -stride):
            left = fourier_sample(a, idx, pi, table)
            curvature = min(Fraction(27), Fraction(26*GRID, idx)) if idx else Fraction(27)
            error = curvature * stride**2 * SCALE / (8*GRID**2)
            cell = max(left, right) + SAMPLE_ERROR - (-error // 1)
            upper = max(upper, cell)
            lower = max(lower, right - SAMPLE_ERROR)
            upper_sum += stride * upper**2
            lower_sum += stride * lower**2
            right = left
    factor = 4 / (2 * (1 - Fraction(a, 1500)))**2
    denominator = GRID * SCALE**2
    return (
        factor * Fraction(lower_sum, denominator),
        factor * (Fraction(upper_sum, denominator) + tail),
    )


def outward(value, rounding, digits=8):
    with localcontext() as context:
        context.prec = 60
        context.rounding = rounding
        ratio = Decimal(value.numerator) / Decimal(value.denominator)
        return ratio.quantize(Decimal(1).scaleb(-digits))


def verify_sunrise():
    pi = pi_floor()
    table = trig_table(pi)
    assert 4098*22*16384**4 + 10**6*10*16384**3 + 1 < SAMPLE_ERROR
    lo, hi = sunrise_bounds(173, pi, table)
    indicator_lo, indicator_hi = sunrise_bounds(0, pi, table)
    bounds = outward(lo, ROUND_FLOOR), outward(hi, ROUND_CEILING)
    assert Decimal("1.05316") < bounds[0] <= bounds[1] < Decimal("1.05340")
    assert Decimal("1.07351") < outward(indicator_lo, ROUND_FLOOR)
    print(f"Quadratic sunrise ratio in [{bounds[0]}, {bounds[1]}]")
    print(f"Indicator sunrise ratio in [{outward(indicator_lo, ROUND_FLOOR)}, "
          f"{outward(indicator_hi, ROUND_CEILING)}]")
    # Lower rational bound for sqrt(2). Apply the transfer to the rational
    # upper bound before rounding the displayed constants.
    sqrt2_lo = Fraction(isqrt(2 * SCALE**2), SCALE)
    for value, threshold in ((hi/4, "0.26339"), (hi/(4*sqrt2_lo), "0.18624"),
                             (hi*Fraction(9, 8), "1.18522")):
        upper = outward(value, ROUND_CEILING)
        assert upper < Decimal(threshold)
        print(f"Prime-free coefficient <= {upper} < {threshold}")


def check_atomic():
    switch = Fraction(3, 28)
    for left, right, slope, offset in (
        (0, switch, 1, 0), (switch, Fraction(1, 2), -Fraction(3, 11), Fraction(3, 22))
    ):
        # Affine expressions are nonnegative on the whole closed branch
        # when both endpoint values are nonnegative.
        for eps in (left, right):
            eta = slope*eps + offset
            assert eta == min(eps, Fraction(3, 11)*(Fraction(1, 2) - eps))
            beta = eps + eta
            assert 0 <= eta <= beta and beta + eta <= 1 and eta <= eps
            assert 1 - 2*eta >= 0
            assert Fraction(11, 6)*eta <= (Fraction(1, 2) - eps)/2
        # Strict positivity holds in the interior, including at the switch.
        assert slope*(left + right) + 2*offset > 0
    width = Fraction(1, 2)
    assert 1 + width**2/3 - width*(3 - width)/6 == Fraction(7, 8)
    print("Atomic bound: exact affine support and strict gap on both branches, limit 7/8")


def omega(n):
    count = 0
    for p in range(2, isqrt(n) + 1):
        while n % p == 0:
            n //= p
            count += 1
    return count + (n > 1)


def check_weights():
    layers = [omega(n) for n in range(2, 501)]
    assert layers.count(1) == 95 and layers.count(2) == 153
    for s in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
        for k in layers:
            assert (s**k - (-s)**k)/2 == (s**k if k % 2 else 0)
    for m in range(1, 7):
        for r in (Fraction(0), Fraction(1, 5), Fraction(1, 3), Fraction(1, 2)):
            total = 0
            for k in layers:
                weight = r**(k - 1) * prod(Fraction(j + 1 - k, j) for j in range(1, 2*m))
                if k == 1:
                    assert weight == 1
                elif k <= 2*m:
                    assert weight == 0
                else:
                    assert weight == -comb(k - 2, 2*m - 1)*r**(k - 1)
                    assert 0 <= -weight <= (2*r)**(2*m)/2
                total += weight
            assert 0 <= 95 - total <= Fraction(len(layers), 2)*(2*r)**(2*m)
    print("Odd-Omega and confluent certificates: exact weights for all 2 <= n <= 500")


def check_tv():
    # A conjugate pair on the imaginary axis and two positive real nodes.
    # For even k >= 2 the positive part of the imaginary pair is at most
    # (1/2)(1/20)^k, dominated by 10(1/5)^k - 30(1/10)^k.
    def weight(k):
        imaginary = Fraction(1, 2) * Fraction((-1)**(k//2), 20**k) if k % 2 == 0 else 0
        return 30*Fraction(1, 10)**k - 10*Fraction(1, 5)**k + imaginary

    assert weight(1) == 1 and 10*2**2 > 30 + Fraction(1, 2)
    length = 2
    degree = 20
    eta = Fraction(1, 2)
    efficiency = sum(Fraction(length**k, factorial(k))*weight(k + 1) for k in range(degree))
    dual = sum(Fraction((-1)**(k - 1)*length**k, factorial(k))*weight(k)
               for k in range(1, degree + 1))
    coefficients = [
        Fraction(length**k, factorial(k - 1))*(Fraction(1, 3) - Fraction((-1)**(k - 1), k))
        for k in range(2, degree + 1)
    ]
    assert all(c >= 0 and weight(k) < 0 for k, c in enumerate(coefficients, 2))
    assert 2*length*weight(1)/3 + length*efficiency/3 - dual == sum(
        c*weight(k) for k, c in enumerate(coefficients, 2)
    )
    tv = Fraction(81, 2)
    tail = 2*tv*Fraction(2, 5)**degree / factorial(degree)
    assert efficiency - tail > eta
    assert Fraction((2 + eta)*length, 3) <= dual + tail <= 2*tv
    print("RHP TV dual: exact coefficients, signed moments and bounded exponential tails")


def check_parity():
    for half in range(1, 13):
        n = 2*half
        # N+1 distinct samples certify the polynomial of degree at most N.
        for point in range(n + 1):
            b = Fraction(point - half, 3)
            hooks = [
                prod(1 - b/j for j in range(1, n - r)) * prod(1 + b/j for j in range(1, r + 1))
                for r in range(n)
            ]
            p_plus = b*sum(hooks[:half])/n**2
            p_minus = -b*sum(reversed(hooks[half:]))/n**2
            assert p_plus - p_minus == b/n
    print("RMT parity: exact polynomial identity for even 2 <= N <= 24")


if __name__ == "__main__":
    verify_sunrise()
    check_atomic()
    check_weights()
    check_tv()
    check_parity()
