#!/usr/bin/env python3
"""Replay the finite calculations in Breakthrough 16 (Python 3.9+, stdlib)."""

from array import array
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
from math import cos, isqrt, isclose, log, pi, prod, sin
from statistics import median

if not __debug__:
    raise SystemExit("Run without -O so the verification assertions are enabled.")


def factor_tables(limit):
    """Zero marks primes in the least-factor table. Omega includes multiplicity."""
    least = array("I", [0]) * limit
    for p in range(2, isqrt(limit - 1) + 1):
        if least[p] == 0:
            for composite in range(p * p, limit, p):
                if least[composite] == 0:
                    least[composite] = p
    omega = bytearray(limit)
    for m in range(2, limit):
        omega[m] = 1 + omega[m // least[m]] if least[m] else 1
    return least, omega


def log_lower_ratio(x):
    """Lower bound for log(x) for 1 <= x <= 2 by the positive atanh series."""
    assert 1 <= x <= 2
    y = (x - 1) / (x + 1)
    return 2 * sum(y ** j / j for j in range(1, 26, 2))


def layer_sum(counts, weights):
    return sum(count * weights[k] for k, count in counts.items())


def certificate_weights(max_k):
    r, a, b = Fraction(1, 4), Fraction(1, 16), Fraction(1, 8)
    single = [(r ** k - r ** 2) / (r * (1 - r)) for k in range(max_k + 1)]
    two_point = [
        (b ** 2 * a ** k - a ** 2 * b ** k) / (a * b * (b - a))
        for k in range(max_k + 1)
    ]
    double = [
        ((1 + r) * r ** k - (1 - r) * (-r) ** k - 2 * r ** 3)
        / (2 * r * (1 - r ** 2))
        for k in range(max_k + 1)
    ]
    q_weights = []
    for order, start in ((4, a), (6, Fraction(1, 32))):
        denominator = prod(1 - 2 ** j for j in range(1, order))
        weights = [Fraction(0)] + [
            start ** (k - 1) * prod(2 ** (k - 1) - 2 ** j for j in range(1, order))
            / denominator
            for k in range(1, max_k + 1)
        ]
        assert all(w == 0 for w in weights[2 : order + 1])
        q_weights.append(weights)
    assert single[2] == two_point[2] == double[2] == double[3] == 0
    for weights in (single, two_point, double, *q_weights):
        assert weights[1] == 1 and all(w <= 0 for w in weights[2:])
    return single, two_point, double, q_weights


def check_cells():
    max_n = 2000
    least, omega = factor_tables((max_n + 1) ** 2)
    max_k = ((max_n + 1) ** 2 - 1).bit_length() - 1
    single, two_point, double, (q4, q6) = certificate_weights(max_k)
    names = (
        "single sqrt n", "two-point z=1", "derivative z=1", "4-point q z=1",
        "6-point q z=1", "double cube root", "double sqrt n",
    )
    efficiencies = [[] for _ in names]
    positives = [0 for _ in names]
    min_margin = float("inf")
    log_two_lower = log_lower_ratio(Fraction(2))
    t = Fraction(1, 4)
    powers = [t ** k for k in range(max_k + 1)]
    signs = [(-t) ** k for k in range(max_k + 1)]
    small_powers = [Fraction(1, 12) ** k for k in range(max_k + 1)]
    cube = 1
    for n in range(2, max_n + 1):
        while (cube + 1) ** 3 <= n:
            cube += 1
        z = isqrt(n)
        assert cube <= z
        full, third, rough = Counter(), Counter(), Counter()
        prime_count = 0
        for m in range(n * n + 1, (n + 1) ** 2):
            k = omega[m]
            min_factor = least[m] or m
            prime_count += min_factor == m
            full[k] += 1
            if min_factor > cube:
                third[k] += 1
                if min_factor > z:
                    rough[k] += 1

        # The adaptive sample is rounded to a rational before exact evaluation.
        r = Fraction(round(500_000 / log(2 * log(max(n, 4)))), 1_000_000)
        derivative = [Fraction(0)] + [(2 - k) * r ** (k - 1) for k in range(1, max_k + 1)]
        assert derivative[1] == 1 and all(w <= 0 for w in derivative[2:])
        assert prime_count == full[1] == third[1] == rough[1] and max(rough) <= 3
        assert layer_sum(rough, single) == prime_count - t * rough[3]
        assert (layer_sum(rough, single) == prime_count) == (rough[3] == 0)

        unsigned, signed = layer_sum(rough, powers), layer_sum(rough, signs)
        assert unsigned == t * rough[1] + t ** 2 * rough[2] + t ** 3 * rough[3]
        assert (unsigned + signed) / 2 == t ** 2 * rough[2]
        assert (unsigned - signed) / 2 == t * rough[1] + t ** 3 * rough[3]
        assert (
            (1 + t) * unsigned - (1 - t) * signed - 2 * t ** 3 * sum(rough.values())
            == 2 * t * (1 - t ** 2) * prime_count
        )
        bounds = (
            layer_sum(rough, single), layer_sum(full, two_point), layer_sum(full, derivative),
            layer_sum(full, q4), layer_sum(full, q6), layer_sum(third, double),
            layer_sum(rough, double),
        )
        for j, bound in enumerate(bounds):
            assert bound <= prime_count, (n, names[j], bound, prime_count)
            positives[j] += bound > 0
            if n > 1000:
                efficiencies[j].append(bound / prime_count)

        u = layer_sum(rough, small_powers)
        scale = n.bit_length() - 1
        log_n_lower = scale * log_two_lower + log_lower_ratio(Fraction(n, 2 ** scale))
        assert 18 * u * log_n_lower > n, (n, u)
        min_margin = min(min_margin, float(18 * u) * log(n) / n)

    print("Certificate                 Positive / 1999   Median LB / primes (1001..2000)")
    for name, count, values in zip(names, positives, efficiencies):
        print(f"{name:28} {count:5d} / 1999           {float(median(values)):.6f}")
    print(f"Pointwise threshold: 0 failures, minimum ratio {min_margin:.6f}")
    check_cosine(least, omega)


def check_cosine(least, omega):
    tested, balanced, max_error = 0, 0, 0.0
    for n in range(2, 151):
        for m in range(n * n + 1, (n + 1) ** 2):
            if omega[m] != 3:
                continue
            p = least[m]
            q = least[m // p]
            r = m // (p * q)
            if not p < q < r:
                continue
            assert 1 < p < q < r < m and p * q * r == m
            assert least[p] == least[q] == least[r] == 0
            divisors = [
                (prod(subset), (-1) ** k)
                for k in range(4) for subset in combinations((p, q, r), k)
                if prod(subset) <= n
            ]
            if p > isqrt(n):
                assert [d for d, _ in divisors] == [1, p, q, r]
                assert sum(mu for _, mu in divisors) == -2
                balanced += 1
            assert len(divisors) == 4 and all((d <= n) != (m // d <= n) for d, _ in divisors)
            angles = [pi * log(prime) / (2 * log(m)) for prime in (p, q, r)]
            assert all(0 < angle < pi / 2 for angle in angles)
            folded = sum(mu * cos(pi * log(d) / log(m)) for d, mu in divisors)
            factored = -4 * prod(sin(angle) for angle in angles)
            assert folded < 0 and factored < 0 and isclose(folded, factored, abs_tol=2e-15)
            max_error = max(max_error, abs(folded - factored))
            tested += 1
    assert tested and balanced
    print(f"Cosine: {tested} squarefree triples, {balanced} rough; max error {max_error:.2e}")


def taylor_dde(t, end, panels=8, degree=32):
    """Scaled Taylor expansions of the method of steps on panels of width 1/panels."""
    with localcontext() as ctx:
        ctx.prec = 50
        parameter = Decimal(t.numerator) / Decimal(t.denominator)
        step = Decimal(1) / panels
        expansions = [[Decimal(1)] + [Decimal(0)] * degree for _ in range(panels)]
        for j in range(panels, end * panels):
            start = Decimal(j) * step
            past = expansions[j - panels]
            coeffs = [sum(expansions[-1])]
            for k in range(degree):
                coeffs.append(-step * (parameter * past[k] + k * coeffs[k]) / (start * (k + 1)))
            for x in (step, Decimal("0.5"), Decimal(1)):
                delayed = sum(c * x ** k for k, c in enumerate(past))
                derivative = sum(k * c * x ** (k - 1) for k, c in enumerate(coeffs) if k)
                assert abs((start + step * x) * derivative / step + parameter * delayed) < Decimal(
                    "1e-25"
                )
            expansions.append(coeffs)
        assert abs(sum(expansions[2 * panels - 1]) - (1 - parameter * Decimal(2).ln())) < Decimal(
            "1e-28"
        )
        return [Decimal(1)] + [sum(coeffs) for coeffs in expansions]


def simpson_dde(t, end, panels=1024):
    """Independent step integration using one-sided startup and Simpson panels."""
    h = 1 / panels
    values = [1.0] * (panels + 1)
    for unit in range(1, end):
        start = unit * panels
        slopes = [-float(t) * values[start - panels + j] / (unit + j * h)
                  for j in range(panels + 1)]
        values.append(values[-1] + h * (5 * slopes[0] + 8 * slopes[1] - slopes[2]) / 12)
        for j in range(2, panels + 1):
            values.append(values[-2] + h * (slopes[j - 2] + 4 * slopes[j - 1] + slopes[j]) / 3)
    return values


def check_dde():
    print("\nDDE t      Taylor f_t(15)       Max Taylor vs Simpson difference")
    for t in map(Fraction, (-1, "-1/2", 0, "1/2", 1, "3/2")):
        taylor = taylor_dde(t, 15)
        steps = simpson_dde(t, 15)
        error = max(abs(float(value) - steps[j * 128]) for j, value in enumerate(taylor))
        assert error < 1e-9, (t, error)
        if t == 1:
            assert 0 < taylor[-1] < Decimal("1e-14")
        if t == Fraction(3, 2):
            assert taylor[8] > 0 > taylor[16]
        print(f"{str(t):>5}      {float(taylor[-1]): .8e}       {error:.2e}")


def partitions(n, cap):
    if n == 0:
        yield ()
    for part in range(min(n, cap), 0, -1):
        for tail in partitions(n - part, part):
            yield (part, *tail)


def transpose(shape):
    return tuple(sum(row >= j for row in shape) for j in range(1, max(shape, default=0) + 1))


def hook_content(shape, t):
    conjugate = transpose(shape)
    return prod(
        (t + j - i) / (shape[i] - j + conjugate[j] - i - 1)
        for i, row in enumerate(shape) for j in range(row)
    )


def check_schur():
    print("\nSchur half-cut at s=1/2     Phi(+s)    Phi(-s)    Overlap (exact)")
    assert hook_content((), Fraction(1, 2)) == 1
    for size in range(1, 7):
        cap = size // 2
        for s in map(Fraction, ("1/4", "1/2", "3/4", 1)):
            total = row_cut = column_cut = overlap = Fraction(0)
            for shape in partitions(size, size):
                weight = hook_content(shape, s) ** 2
                assert hook_content(transpose(shape), s) == (-1) ** size * hook_content(shape, -s)
                total += weight
                if len(shape) <= cap:
                    row_cut += weight
                if shape[0] <= cap:
                    column_cut += weight
                    if len(shape) <= cap:
                        overlap += weight
            assert total == prod((s * s + j) / (j + 1) for j in range(size))
            plus, minus = row_cut / total, column_cut / total
            assert minus == sum(
                hook_content(shape, -s) ** 2
                for shape in partitions(size, size) if len(shape) <= cap
            ) / total
            # For even size the two excluded events are disjoint. At odd size
            # the middle hook belongs to both excluded events.
            middle = hook_content((cap + 1,) + (1,) * cap, s) ** 2 if size % 2 else 0
            assert plus + minus == 1 + (overlap - middle) / total
            if size == 4 and s == Fraction(1, 2):
                assert (plus, minus, overlap / total) == (Fraction(727, 780), Fraction(11, 156),
                                                         Fraction(1, 390))
            if s == Fraction(1, 2) and size % 2 == 0:
                print(f"N={size:<23} {float(plus):.6f}    {float(minus):.6f}    {overlap / total}")


if __name__ == "__main__":
    check_cells()
    check_dde()
    check_schur()
    print("\nAll Breakthrough 16 replay checks passed.")
