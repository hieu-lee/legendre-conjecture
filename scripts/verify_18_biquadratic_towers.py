#!/usr/bin/env python3
"""Replay the finite arithmetic and numerical checks for Paper 18."""
from array import array
from fractions import Fraction
from itertools import combinations
from math import comb, exp, factorial, gcd, isqrt, log, pi

if not __debug__:
    raise SystemExit("Run without -O so that verification assertions are active.")


def smallest_factors(limit):
    spf = array("I", [0]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not spf[p]:
            for m in range(p * p, limit + 1, p):
                if not spf[m]:
                    spf[m] = p
    return spf


def factor(m, spf):
    while m > 1:
        p = spf[m] or m
        yield p
        m //= p


def interval_vp(lo, hi, p):
    value = 0
    while hi >= p:
        lo //= p
        hi //= p
        value += hi - lo
    return value


def check_bands_and_spectrum(spf):
    print("I. Divisibility and conductor-shifted covariance")
    tested = 0
    for j in range(11):
        for k, ell in combinations(range(2**j, min(2**(j + 1), 2001)), 2):
            assert ell < 2 * k and ell % k
            common = gcd(k, ell)
            assert gcd(k // common, ell // common) == 1
            assert k // common > 1 and ell // common > 1
            tested += 1
    print(f"  {tested:,} within-band pairs satisfy the exact vanishing criterion.")
    # Prefix sums of the actual twisted von Mangoldt function. Measurements use
    # the last half of the stated finite range and the population variance.
    lower, upper = 1001, 2000
    limit = (upper + 1)**2 - 1
    prime_powers = []
    for p in range(2, limit + 1):
        if not spf[p]:
            power = p
            while power <= limit:
                prime_powers.append((power, p))
                power *= p
    characters = {1: (1,), 3: (0, 1, -1), 4: (0, 1, 0, -1), 5: (0, 1, -1, -1, 1)}
    cutoffs = (1, 8, 24, 64, 128)
    print("  Q   K=1 var/H   best K    best var/H   model peak   K=128 var/H")
    covariance = []
    for q, weights in characters.items():
        prefix = array("d", [0.0]) * (limit + 1)
        for power, p in prime_powers:
            prefix[power] = weights[power % q] * log(p)
        for m in range(1, limit + 1):
            prefix[m] += prefix[m - 1]
        samples = {k: [] for k in cutoffs}
        band_offsets = range(32, 64)
        band_samples = {k: [] for k in band_offsets}
        band_totals = []
        for n in range(lower, upper + 1):
            start, end = n*n, n*n + 2*n
            total = 0.0
            band_total = 0.0
            for k in range(1, cutoffs[-1] + 1):
                center = 2*n/k if q == 1 else 0
                term = weights[k % q] * (prefix[end//k] - prefix[start//k] - center)
                total += term
                if k in band_offsets:
                    band_samples[k].append(term)
                    band_total += term
                if k in samples:
                    samples[k].append(total)
            band_totals.append(band_total)
        mean_n = (lower + upper) / 2
        def variance(values):
            mean = sum(values) / len(values)
            return sum((v - mean)**2 for v in values) / (len(values) * 2 * mean_n)

        variances = {k: variance(values) for k, values in samples.items()}
        diagonal = sum(variance(values) for values in band_samples.values())
        covariance.append((q, variances[1], diagonal, variance(band_totals) - diagonal))
        best = max(cutoffs, key=variances.__getitem__)
        # Reflection is an identity of the model quadratic in log K.
        scale = q * mean_n / (4*pi*exp(0.5772156649015329 - 1))
        for k in cutoffs:
            assert abs(log(k)*log(scale/k) - log(scale/k)*log(scale/(scale/k))) < 1e-12
        print(f"  {q:1}   {variances[1]:9.4f}   {best:6}    {variances[best]:10.4f}"
              f"   {scale**0.5:10.2f}   {variances[128]:12.4f}")
    print("  Q   observed shift   log Q   band diagonal/H   band off-diagonal/H")
    base = covariance[0][1]
    for q, variance_one, diagonal, off_diagonal in covariance:
        print(f"  {q}        {variance_one - base:8.4f}  {log(q):6.4f}"
              f"            {diagonal:8.4f}               {off_diagonal:9.4f}")


def check_fibers(spf):
    sf, root = [0]*2001, [0]*2001
    sf[1], root[1] = 1, 1
    for m in range(2, len(sf)):
        p = spf[m] or m
        rest = m // p
        if sf[rest] % p == 0:
            sf[m], root[m] = sf[rest]//p, root[rest]*p
        else:
            sf[m], root[m] = sf[rest]*p, root[rest]
        assert sf[m] * root[m]**2 == m
    cases = {"prime 3 mod 4": 0, "prime-square 3 mod 4": 0, "prime 1 mod 4": 0}
    all_pairs = 0
    for n in range(1, 1001):
        width = 2*n + 1
        counts = {}
        for t in range(1, width):
            key = sf[t], sf[width - t]
            counts[key] = counts.get(key, 0) + 1
        repeated = {key: count for key, count in counts.items() if count > 1}
        all_pairs += sum(comb(count, 2) for count in repeated.values())
        p = isqrt(width)
        if not spf[width]:
            key = f"prime {width % 4} mod 4"
            assert repeated == ({(1, 1): 2} if width % 4 == 1 else {}), (n, repeated)
        elif p*p == width and not spf[p] and p % 4 == 3:
            key = "prime-square 3 mod 4"
            assert not repeated, (n, repeated)
        else:
            continue
        cases[key] += 1
    print("\nII. Biquadratic fibers through n=1000")
    for key, count in cases.items():
        print(f"  {key:22} {count:4} cases")
    print(f"  {all_pairs} unordered collisions across all width types.")


def check_slices(primes):
    print("\n  Primitive slices: finite log-mass fractions")
    print("       n    E  slice   private   super-private")
    for n in (1000, 10000, 100000):
        for e in (1, 2, 3, 5):
            bound = isqrt(2*n//e)
            total = private = super_private = 0.0
            terms = 0
            seen = set()
            for s in range(1, bound + 1):
                if gcd(n + 1, s) != 1:
                    continue
                m = (n + 1)**2 - e*s*s
                assert n*n < m < (n + 1)**2
                if e == 1:
                    assert m == (n + 1 - s)*(n + 1 + s) and n + 1 - s > 1
                terms += 1
                previous = set()
                # Trial divide only by primes through ceil(sqrt(m)).
                for p in primes:
                    if p*p > m:
                        break
                    while m % p == 0:
                        previous.add(p)
                        weight = log(p)
                        total += weight
                        private += weight if p >= 2*bound and (2*e) % p else 0
                        super_private += weight if p > 2*n else 0
                        m //= p
                if m > 1:
                    previous.add(m)
                    weight = log(m)
                    total += weight
                    private += weight if m >= 2*bound and (2*e) % m else 0
                    super_private += weight if m > 2*n else 0
                for p in previous:
                    if (2*e) % p:
                        assert pow(e, (p - 1)//2, p) == 1
                        if p >= 2*bound:
                            assert p not in seen
                            seen.add(p)
            if e == 1:
                assert super_private == 0
            print(f"  {n:6}  {e:3}  {terms:5}   {private/total:7.4f}   {super_private/total:13.4f}")


def log_bounds(number):
    def series(value):
        ratio = (value - 1) / (value + 1)
        power = ratio
        lower = Fraction(0)
        for index in range(48):
            lower += 2*power/(2*index + 1)
            power *= ratio*ratio
        return lower, lower + 2*power/(97*(1 - ratio*ratio))

    shift = number.bit_length() - 1
    base_lo, base_hi = series(Fraction(2))
    part_lo, part_hi = series(Fraction(number, 2**shift))
    return shift*base_lo + part_lo, shift*base_hi + part_hi


def ceil_sqrt(value):
    return isqrt(value - 1) + 1


def rapidity_certificate(lower, upper):
    # Bennett–Martin–O'Bryant–Rechnitzer, Theorem 1.2, for 1 and 7 mod 8.
    log_x_lo, _ = log_bounds(lower)
    log_u_lo, log_u_hi = log_bounds(upper)
    error = 2*(Fraction(lower, 160)/log_x_lo + Fraction(upper, 160)/log_u_lo)
    main = Fraction(upper - lower, 2)
    q_lo = (main - error) // log_u_hi
    q_hi = -(-(main + error) // log_x_lo)
    sectors = (5*upper**2 + 3)//4
    log_unit_bound = Fraction(353, 200)
    sqrt_two_bound = Fraction(99, 70)
    assert sqrt_two_bound**2 > 2
    assert sum(log_unit_bound**j / factorial(j) for j in range(13)) > 3 + 2*sqrt_two_bound
    assert log_unit_bound / sectors < Fraction(1, 40)
    cosh_bound = 1 / (1 - Fraction(1, 40)**2)
    assert (log_unit_bound / Fraction(5, 4))**2 * cosh_bound < 2
    m = 4
    family_lo, family_hi = 2**m*comb(q_lo, m), 2**m*comb(q_hi, m)
    pairs_lo = Fraction(family_lo**2, 2*sectors) - Fraction(family_hi, 2)
    capacity = comb(2*m, m)*upper**m*q_hi
    for r in range(1, m):
        v = upper**r
        wedge = Fraction(2, 3)*ceil_sqrt(2*v**3) + ceil_sqrt(2*v)
        multiplicity = comb(2*r, r)*comb(q_hi, m - r)*2**(m - r)
        capacity += multiplicity*min(v*q_hi, wedge)
    assert pairs_lo > capacity
    print(f"  n < {upper**m:.5e}   exact inequality ratio = {float(pairs_lo/capacity):.5f}")


def check_towers(spf):
    print("\nIII. Two-tower recovery and single-tower factorial equivalence")
    cases = comparisons = 0
    for n in range(1, 201):
        width = 2*n + 1
        for ell in range(3, isqrt((n + 1)**2//width) + 1):
            for k in range(2, ell):
                if gcd(k, ell) != 1:
                    continue
                cases += 1
                threshold = k*k*ell*ell*width
                base = (n*n, n*n + 2*n)
                windows = [(a*a*n*n, a*a*(n + 1)**2 - 1) for a in (k, ell)]
                primes = {p for value in range(windows[0][0] + 1, windows[0][1] + 1)
                          for p in factor(value, spf) if p > threshold}
                primes.update(p for value in range(base[0] + 1, base[1] + 1)
                              for p in factor(value, spf) if p > threshold)
                for p in primes:
                    def tower(scale):
                        return sum(interval_vp(i*i, i*i + 2*i, p) - interval_vp(0, 2*i, p)
                                   for i in range(scale*n, scale*(n + 1)))
                    base_valuation = interval_vp(*base, p) - interval_vp(0, 2*n, p)
                    assert base_valuation in (0, 1)
                    assert min(tower(k), tower(ell)) == base_valuation
                    comparisons += 1
    print(f"  {cases} non-vacuous parameter ranges, {comparisons:,} candidate valuations")
    print("         n    spurious p   p/threshold")
    for n in (10000, 100000, 1000000):
        threshold = 36*(2*n + 1)
        p = next(candidate for candidate in range(threshold - 1, threshold*9//10, -1)
                 if not interval_vp(n*n, n*n + 2*n, candidate)
                 and all(interval_vp(a*a*n*n, a*a*(n + 1)**2 - 1, candidate)
                         for a in (2, 3))
                 and all(candidate % d for d in range(2, isqrt(candidate) + 1)))
        assert all(p % d for d in range(2, isqrt(p) + 1))
        assert not interval_vp(n*n, n*n + 2*n, p)
        assert all(sum(interval_vp(i*i, i*i + 2*i, p) - interval_vp(0, 2*i, p)
                       for i in range(a*n, a*(n + 1))) == 1 for a in (2, 3))
        print(f"  {n:8}   {p:10}      {p/(36*(2*n + 1)):.7f}")
    failures = {}
    raw_failures = {}
    tested = 0
    last_length_failure = 0
    for n in range(2, 501):
        base = n*n, n*n + 2*n
        k = isqrt(n - 1)
        lo, hi = k*k*base[0], k*k*(n + 1)**2 - 1
        if 2*(hi - lo) < 3*base[1]:
            last_length_failure = n
        primes = {p for value in range(base[0] + 1, base[1] + 1) for p in factor(value, spf)}
        for p in sorted(primes):
            fails = (base[0] < p <= base[1]) != (interval_vp(lo, hi, p) <= 2)
            if fails:
                raw_failures.setdefault(n, []).append(p)
            base_value = interval_vp(*base, p) - interval_vp(0, 2*n, p)
            assert base_value >= 0
            if base_value:
                tested += 1
                if fails:
                    failures.setdefault(n, []).append(p)
    assert last_length_failure == 64
    assert list(raw_failures) == [2, 3, 4, 6, 7, 8, 9, 13, 14, 16, 22, 23, 24, 25, 34, 36, 49]
    assert list(failures) == list(raw_failures)[1:]
    assert raw_failures[2] == [3]
    assert {(n, p) for n, ps in raw_failures.items() for p in ps if p not in failures.get(n, [])} == {
        (2, 3), (3, 3), (4, 5), (4, 7)
    }
    print(f"  {tested:,} primes dividing B_n checked for 2 <= n <= 500")
    print("  Exceptions among interval prime factors (* means canceled in B_n)")
    for n, primes in raw_failures.items():
        witnesses = [str(p) + ("*" if p not in failures.get(n, []) else "") for p in primes]
        print(f"  {n:2}: {', '.join(witnesses)}")


def main():
    spf = smallest_factors(2001**2)
    check_bands_and_spectrum(spf)
    check_fibers(spf)
    check_slices([p for p in range(2, 100002) if not spf[p]])
    print("\n  Exact-rational rapidity counting certificates")
    rapidity_certificate(10**14, 10**16)
    rapidity_certificate(51*10**12, 51*10**14)
    check_towers(spf)
    print("\nAll finite checks passed.")


if __name__ == "__main__":
    main()
