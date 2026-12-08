#!/usr/bin/env python3
"""Replay the integral identities and finite arithmetic examples of Paper 20."""

from fractions import Fraction
from math import exp, expm1, fsum, isclose, isqrt, log, pi, sin, sqrt
from time import perf_counter


PARAMETERS = (0.25, 0.5, 0.75, 0.9, 1.0, sqrt(2), 1.5, 2.0)


def freezing_checks():
    print("Freezing integral                  L=10          L=20          L=40")
    for s in PARAMETERS:
        a = 1.0 if s == sqrt(2) else s * s / 2
        values = []
        for size in (10, 20, 40):
            width = log(size)
            cap = size ** (a - 1)
            integral = 2 * (cap + (width if a == 1 else expm1((a - 1) * width) / (a - 1)))
            # Independently integrate in the variable t = -log(alpha).
            step = width / 512
            tail = step / 3 * (
                1 + cap + fsum((4 if j % 2 else 2) * exp((a - 1) * step * j)
                              for j in range(1, 512))
            )
            assert isclose(integral, 2 * (cap + tail), rel_tol=1e-10)
            if a < 1:
                assert integral <= 2 / (1 - a)
            elif a > 1:
                assert integral <= 2 * a / (a - 1) * cap
            else:
                assert integral == 2 + 2 * width
            values.append(f"{integral:13.8f}")
        print(f"s={s:8.5f}          " + " ".join(values))


def exponent_checks():
    print("\n     s   Selberg   Paper 16   Subcritical   Thm 1   Pointwise   Rough beta=1/4")
    for s in PARAMETERS:
        old = 1 + (1 - s) ** 2
        sub = 2 * (1 - s / 2) ** 2
        critical = s == sqrt(2)
        new = 3 - 2 * sqrt(2) if critical else (sub if s < sqrt(2) else (s - 1) ** 2)
        assert isclose(sub, 2 - 2 * s + s * s / 2)
        assert sub < old
        assert (sub < 1) == (2 - sqrt(2) < s < 2 + sqrt(2))
        if s < 1:
            point = (1 - s / 2) ** 2
            rough = 2 - 0.75 * (2 * s - s * s / 2)
            assert 0.25 < point < 1
            assert rough < 2
            assert (rough < 1) == (0.25 < 1 - 2 / (4 * s - s * s))
            formatted = f"{point:9.6f}    {rough:11.6f}"
        else:
            formatted = f"{'--':>9}    {'--':>11}"
        print(f"{s:6.4f}  {2:8.4f}  {old:9.6f}  {sub:12.6f}  {new:7.5f}  {formatted}")
    assert 3 - 2 * sqrt(2) < 0.1716
    half, split = Fraction(1, 2), Fraction(2, 5)
    assert 3 - 6 * split == 1 - split
    assert 1 - half == half < Fraction(183, 260) < Fraction(3, 4)
    print("Thm 1 at criticality also has a log log factor.")
    print("Thm 5 power exponents for theta=2/5, 9/20, 1/2")
    for theta in (split, Fraction(9, 20), half):
        mr_exp = 1 - theta / 2
        assert 1 - theta < mr_exp
        prime_col = "183/260" if theta == half else "--"
        print(f"  theta={str(theta):>4}   lower tail={str(1-theta):>5}"
              f"   prime benchmark(theta=1/2)={prime_col:>7}   MR lower-tail={str(mr_exp):>5}")


def primes_through(limit):
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = b"\0" * ((limit - p * p) // p + 1)
    return [p for p, flag in enumerate(prime) if flag]


def prefixes(limit, primes, y, s, block_size=8192):
    """Factor integers in segments and sum the dyadic weights exactly."""
    s = Fraction(s)
    max_power = limit.bit_length() - 1
    divisor_weight = Fraction(1)
    omega_weight = Fraction(1)
    local_weights = []
    for power in range(1, max_power + 1):
        divisor_weight *= (s + power - 1) / power
        omega_weight *= s
        row = []
        for weight in (divisor_weight, omega_weight):
            shift = weight.denominator.bit_length() - 1
            assert weight.denominator == 1 << shift
            row.append((weight.numerator, shift))
        local_weights.append(row)
    # Across all prime powers of n, the sum of exponents is at most log2(n).
    # In d_s(p^a), v_2(a!) <= a gives at most one extra denominator bit per p.
    unit = 1 << (s.denominator.bit_length() * max_power)
    sums = [[0] for _ in range(4)]
    for lo in range(1, limit + 1, block_size):
        hi = min(lo + block_size, limit + 1)
        remaining = list(range(lo, hi))
        values = [[unit] * (hi - lo) for _ in sums]
        for p in primes:
            if p * p >= hi:
                break
            for n in range(((lo + p - 1) // p) * p, hi, p):
                i = n - lo
                power = 0
                while remaining[i] % p == 0:
                    remaining[i] //= p
                    power += 1
                for j, (num, shift) in enumerate(local_weights[power - 1]):
                    values[j][i] = (values[j][i] >> shift) * num
                    if p <= y:
                        values[j + 2][i] = (values[j + 2][i] >> shift) * num
        num, shift = local_weights[0][0]
        for i, p in enumerate(remaining):
            if p > 1:
                for j in (0, 1):
                    values[j][i] = (values[j][i] >> shift) * num
                    if p <= y:
                        values[j + 2][i] = (values[j + 2][i] >> shift) * num
        for prefix, sequence in zip(sums, values):
            total = prefix[-1]
            for weight in sequence:
                total += weight
                prefix.append(total)
    return sums, unit


def zeta(u, offset=None):
    # Euler–Maclaurin beyond n=31. The error on the arguments below is negligible.
    size = 32
    result = fsum(n ** (-u) for n in range(1, size))
    if offset is None:
        offset = u - 1
    result += size ** (-offset) / offset + 0.5 * size ** (-u)
    rising = u
    for j, coefficient in enumerate((1 / 12, -1 / 720, 1 / 30240, -1 / 1209600)):
        result += coefficient * rising * size ** (-u - 2 * j - 1)
        rising *= (u + 2 * j + 1) * (u + 2 * j + 2)
    return result


def density_nodes(s, sigma, primes, panels):
    """Remove the slit endpoint singularity by t = ((1-u)/(1-sigma))^(1-s)."""
    coeff2 = (s * s - s) / 2
    coeff3 = (s ** 3 - s) / 3
    scale = sin(pi * s) / pi * (1 - sigma) ** (1 - s) / (1 - s) / (3 * panels)
    for j in range(panels + 1):
        v = (1 - sigma) * (j / panels) ** (1 / (1 - s))
        u = 1 - v
        polar = 1.0 if v == 0 else -v * zeta(u, offset=-v)
        weight = scale * (1 if j in (0, panels) else (4 if j % 2 else 2)) * polar ** s
        residual = 0.0
        for p in primes:
            a = p ** (-u)
            residual += (s * log(1 - a) - log(1 - s * a)
                         + coeff2 * log(1 - a * a) + coeff3 * log(1 - a ** 3))
        g = exp(residual + coeff2 * log(zeta(2 * u)) + coeff3 * log(zeta(3 * u)))
        yield v, weight, weight * g


def density_grid(nodes, first, last, steps):
    grid = []
    for j in range(steps + 1):
        log_x = log(first + (last - first) * j / steps)
        grid.append(tuple(fsum(row[i] * exp(-row[0] * log_x) for row in nodes)
                          for i in (1, 2)))
    return grid


def interpolated_density(grid, first, last, x, family):
    position = (x - first) * (len(grid) - 1) / (last - first)
    j = min(int(position), len(grid) - 2)
    t = position - j
    return (1 - t) * grid[j][family] + t * grid[j + 1][family]


def smooth_convolution_check(prefix, unit, s, family, x, y, h, limit, primes):
    # g = a_smooth * mu, with local coefficients a(p^j)-a(p^(j-1)).
    small = [p for p in primes if p <= y]
    residue = 1.0
    absolute_mass = 1.0
    for p in small:
        factor = (1 - 1 / p) * ((1 - 1 / p) ** (-s) if family == 0 else 1 / (1 - s / p))
        residue *= factor
        absolute_mass *= 2 - factor
    abs_head = 0.0
    abs_inverse_head = 0.0
    s = Fraction(s)
    convolution = Fraction(0)
    stack = [(1, Fraction(1), 0)]
    while stack:
        d, weight, i = stack.pop()
        abs_head += abs(weight)
        abs_inverse_head += abs(weight) / d
        convolution += weight * (limit // d - x // d)
        for k in range(i, len(small)):
            p = small[k]
            power = p
            j = 0
            coefficient = Fraction(1)
            while d * power <= limit:
                old = coefficient
                coefficient *= (s + j) / (j + 1) if family == 0 else s
                stack.append((d * power, weight * (coefficient - old), k + 1))
                power *= p
                j += 1
    direct = Fraction(prefix[limit] - prefix[x], unit)
    assert direct == convolution
    assert abs(direct - h * residue) <= abs_head + h * (absolute_mass - abs_inverse_head) + 1e-8
    return residue


def sieve_checks():
    print("\nSegmented sieve at X=100000, integer starts, h(x)=2 sqrt(x)")
    print("    s  series  mean term      variance   var / predicted scale  max rel.  wide fails")
    for s in (0.5, 0.75):
        x0 = 100_000
        x1 = 2 * x0
        last = x1 + int(8 * sqrt(x1) * log(x1) ** ((1 - s / 2) ** 2)) + 1
        sigma = 0.5 + 1 / log(x0)
        y = int(log(x0) ** 1.25)
        primes = primes_through(2_000)
        sums, unit = prefixes(last, primes, y, s)
        nodes = list(density_nodes(s, sigma, primes, 256))
        fine = list(density_nodes(s, sigma, primes, 512))
        grid = density_grid(nodes, x0, last, 512)
        fine_grid = density_grid(fine, x0, last, 512)
        assert all(isclose(a, b, rel_tol=2e-8)
                   for row, fine_row in zip(grid, fine_grid) for a, b in zip(row, fine_row))
        for family, label in enumerate(("zeta^s", "D_s")):
            prefix = sums[family]
            main_total = max_rel = 0.0
            squares = [0.0, 0.0, 0.0]
            wide_fails = wide_count = 0
            for x in range(x0, x1 + 1):
                h = 2 * sqrt(x)
                threshold = 8 * sqrt(x) * log(x) ** ((1 - s / 2) ** 2)
                widths = (
                    (h / 2, x + isqrt(x)),
                    (h, x + isqrt(4 * x)),
                    (2 * h, x + isqrt(16 * x)),
                    (float(int(threshold) + 1), x + int(threshold) + 1),
                )
                for i, (width, endpoint) in enumerate(widths):
                    left = interpolated_density(fine_grid, x0, last, x, family)
                    mid = interpolated_density(fine_grid, x0, last, x + width / 2, family)
                    right = interpolated_density(fine_grid, x0, last, x + width, family)
                    main = width * (left + 4 * mid + right) / 6
                    observed = (prefix[endpoint] - prefix[x]) / unit
                    relative = abs(observed / main - 1)
                    if i == 3:
                        wide_count += 1
                        wide_fails += relative > 0.05
                    else:
                        squares[i] += (observed - main) ** 2
                        if i == 1:
                            main_total += main
                            max_rel = max(max_rel, relative)
            samples = x1 - x0 + 1
            variance = squares[1] / samples
            ratios = []
            for multiplier, squared_error in zip((1, 2, 4), squares):
                h0 = multiplier * sqrt(x0)
                scale = h0 * log(2 * x0 / h0) ** (s * s / 2)
                ratios.append(squared_error / samples / scale)
            assert all(0 < ratio < 1 for ratio in ratios)
            assert 0 < main_total / samples and max_rel < 0.1
            assert wide_count == samples and wide_fails == 0
            print(f"{s:5.2f} {label:>7} {main_total / samples:10.4f} {variance:13.6f}"
                  f" {ratios[1]:19.8f} {max_rel:10.5f} {wide_fails:10d}")
            print("      variance/scale at sqrt(X), 2sqrt(X), 4sqrt(X): "
                  + "  ".join(f"{ratio:.8f}" for ratio in ratios))
            h = 2 * sqrt(x0)
            a = sums[2 + family]
            residue = smooth_convolution_check(a, unit, s, family, x0, y, h, x0 + isqrt(4 * x0), primes)
            discrepancy = max(abs((a[x + isqrt(4 * x0)] - a[x]) / unit - h * residue)
                              for x in range(x0, x1 + 1))
            assert discrepancy < 0.08 * h * residue
            print(f"      smooth y={y}: residue={residue:.8f}, max error={discrepancy:.6f}")
    print("Wide-window check uses the finite benchmark C=8 and epsilon=0.05.")


def fixed_width_table2_checks():
    print("\nFixed-width Table 2 replay at X=100000, h=316 (centered sample variance)")
    print("    s   Var(d_s)  Var/diag(d_s)   Var(D_s)  Var/diag(D_s)")
    x0, h = 100_000, 316
    x1 = 2 * x0
    last = x1 + h
    sigma = 0.5 + 1 / log(x0)
    primes = primes_through(2_000)
    expected = {
        0.25: (0.3052, 0.1542, 0.3183, 0.1634),
        0.50: (0.4787, 0.0360, 0.5248, 0.0421),
    }
    for s in (0.25, 0.50):
        sums, unit = prefixes(last, primes, 21, s)
        fine = list(density_nodes(s, sigma, primes, 512))
        fine_grid = density_grid(fine, x0, last, 512)
        results = []
        for family in (0, 1):
            prefix = sums[family]
            diag_sum = 0.0
            for n in range(x0 + 1, x1 + 1):
                val = (prefix[n] - prefix[n - 1]) / unit
                diag_sum += val * val
            diag = h * diag_sum / x0
            res_sum = 0.0
            res_sq = 0.0
            samples = x1 - x0 + 1
            for x in range(x0, x1 + 1):
                left = interpolated_density(fine_grid, x0, last, x, family)
                mid = interpolated_density(fine_grid, x0, last, x + h / 2, family)
                right = interpolated_density(fine_grid, x0, last, x + h, family)
                main = h * (left + 4 * mid + right) / 6
                obs = (prefix[x + h] - prefix[x]) / unit
                r = obs - main
                res_sum += r
                res_sq += r * r
            mean_r = res_sum / samples
            cvar = res_sq / samples - mean_r * mean_r
            results.extend((cvar, cvar / diag))
        for got, want in zip(results, expected[s]):
            assert round(got, 4) == want, (s, got, want)
        print(f"{s:5.2f}  {results[0]:9.4f}  {results[1]:13.4f}  {results[2]:9.4f}  {results[3]:13.4f}")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the verification assertions are enabled.")
    start = perf_counter()
    freezing_checks()
    exponent_checks()
    fixed_width_table2_checks()
    sieve_checks()
    print(f"All finite checks passed ({perf_counter() - start:.2f} s).")


if __name__ == "__main__":
    main()
