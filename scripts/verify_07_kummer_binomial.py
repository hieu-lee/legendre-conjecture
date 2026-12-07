#!/usr/bin/env python3
"""Reproducible verification for Breakthrough 07:
Exact Kummer Carry-Split Anatomy of B_n = C(n^2 + 2n, 2n) and
Elementary Zero-Epsilon Large-Prime-Factor Mass in I_n = (n^2, (n+1)^2).
"""

from fractions import Fraction
from math import isqrt, log

if not __debug__:
    raise SystemExit("Run without Python optimization (-O / PYTHONOPTIMIZE) so assertions are active.")


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytes((limit - p * p) // p + 1)
    return [i for i, is_p in enumerate(sieve) if is_p]


def is_prime_det(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 4,759,123,141."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 7, 61):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def padic_val_choose(n_top: int, k: int, p: int) -> int:
    """Exact v_p(C(n_top, k)) via Kummer's base-p carry count."""
    a = n_top - k
    b = k
    carries = 0
    carry = 0
    while a > 0 or b > 0:
        da = a % p
        db = b % p
        if da + db + carry >= p:
            carries += 1
            carry = 1
        else:
            carry = 0
        a //= p
        b //= p
    return carries


def c1_carry(n: int, p: int) -> int:
    return (n * n + 2 * n) // p - (n * n) // p - (2 * n) // p


def analyze_interval_sieve(n: int, primes_up_to_2n: list[int]):
    """Sieve I_n = (n^2, n^2 + 2n] by all primes <= 2n to extract exact S_n, R_n, P^+(I_n)."""
    start = n * n + 1
    length = 2 * n
    rem = list(range(start, start + length))
    max_small_prime = 0
    for p in primes_up_to_2n:
        if p > 2 * n:
            break
        first = (-start) % p
        if first < length:
            max_small_prime = p
            for idx in range(first, length, p):
                val = rem[idx]
                while val % p == 0:
                    val //= p
                rem[idx] = val
    # Any remaining cofactor > 1 exceeds 2n and is < (2n + 1)^2, so it is prime.
    rough_primes = [val for val in rem if val > 1]
    log_Rn_sieve = sum(log(p) for p in rough_primes)
    P_max = max(rough_primes) if rough_primes else max_small_prime
    return len(rough_primes), rough_primes, log_Rn_sieve, P_max


def verify_three_regime_anatomy(max_n: int = 250) -> None:
    max_N = max_n * max_n + 2 * max_n
    primes = sieve_primes(max_N)
    prime_set = set(primes)

    total_mid_forced = 0
    total_mid_lower_excl = 0
    total_mid_upper_excl = 0
    upper_exceptions = []

    for n in range(1, max_n + 1):
        N = n * n + 2 * n
        I_n = range(n * n + 1, N + 1)

        primes_2n = [p for p in primes if p <= 2 * n]
        S_count, rough_primes, log_Rn_sieve, P_max = analyze_interval_sieve(n, primes_2n)
        assert len(rough_primes) == len(set(rough_primes)), f"duplicate rough prime at n={n}"
        assert S_count > n / 2, f"|S_n| <= n/2 at n={n}"
        for q in rough_primes:
            assert q in prime_set and q > 2 * n, f"bad rough cofactor {q} at n={n}"

        # Check unique_large_prime_factor for every m in I_n
        rem_n = list(I_n)
        for p in primes:
            if p > n:
                break
            first = (-(n * n + 1)) % p
            for idx in range(first, 2 * n, p):
                while rem_n[idx] % p == 0:
                    rem_n[idx] //= p
        for val in rem_n:
            assert val == 1 or (val > n and val in prime_set), f"two large primes at n={n}, rem={val}"

        # Check all primes p <= N for the 3 regimes + carry split
        small_c1_log = 0.0
        E_n = 0.0
        mid_log = 0.0
        rough_from_kummer = []

        for p in primes:
            if p > N:
                break
            vp = padic_val_choose(N, 2 * n, p)
            c1 = c1_carry(n, p)
            vhi = vp - c1
            # Independently cross-check both c1 and vhi directly against Kummer residue conditions
            c1_expected = 1 if (n * n) % p + (2 * n) % p >= p else 0
            assert c1 == c1_expected, f"c1 residue mismatch: n={n}, p={p}, c1={c1}, exp={c1_expected}"
            vhi_expected = 0
            pk = p * p
            while pk <= N:
                if (n * n) % pk + (2 * n) % pk >= pk:
                    vhi_expected += 1
                pk *= p
            assert vhi == vhi_expected, f"vhi carry mismatch: n={n}, p={p}, vhi={vhi}, exp={vhi_expected}"
            assert c1 in (0, 1)
            assert vhi >= 0

            if p <= n:
                assert p**vp <= N - 1, f"small regime failed: n={n}, p={p}, vp={vp}"
                small_c1_log += c1 * log(p)
                E_n += vhi * log(p)
            elif p <= 2 * n:
                assert vhi == 0, f"vhi != 0 in mid regime: n={n}, p={p}"
                mults = N // p - (n * n) // p
                assert vp == mults - 1, f"mid mults mismatch: n={n}, p={p}"
                assert vp in (0, 1)
                cond = (2 * p - 2 * n) <= ((n * n) % p)
                assert (vp == 1) == cond, f"mid rem cond failed: n={n}, p={p}"
                mid_log += vp * log(p)

                if p == n + 1:
                    assert vp == 0
                    total_mid_lower_excl += 1
                a = p - n
                if a >= 2 and a * a - a < n:
                    assert vp == 1
                    total_mid_forced += 1
                if p == 2 * n - 1:
                    if n >= 4:
                        assert vp == 0
                        total_mid_upper_excl += 1
                    elif vp == 1:
                        upper_exceptions.append((n, p))
            else:
                assert vhi == 0
                assert vp in (0, 1)
                mults = N // p - (n * n) // p
                assert mults in (0, 1)
                assert (vp == 1) == (mults == 1)
                if vp == 1:
                    rough_from_kummer.append(p)

        assert sorted(rough_primes) == rough_from_kummer, f"bijection mismatch at n={n}"
        assert S_count == len(rough_from_kummer)

        log_Bn = sum(log(n * n + k) - log(k) for k in range(1, 2 * n + 1))
        assert abs((small_c1_log + E_n + mid_log + log_Rn_sieve) - log_Bn) < 1e-9

        lb_Bn = 2 * n * log(n) + (2 - 2 * log(2)) * n - log(2 * n) - 1.0
        assert log_Bn >= lb_Bn - 1e-12, f"binomial_log_lower_bound failed at n={n}"

        P_max_B = max(rough_from_kummer) if rough_from_kummer else max(
            p for p in primes if p <= 2 * n and padic_val_choose(N, 2 * n, p) > 0
        )
        assert P_max_B == P_max, f"P_max(B_n) != P^+(I_n) at n={n}: {P_max_B} vs {P_max}"
        theta_Pmax_B = sum(log(p) for p in primes if p <= P_max_B)
        theta_2n = sum(log(p) for p in primes if p <= 2 * n)
        assert log_Bn <= theta_Pmax_B + E_n + 1e-9, f"theta cancellation failed at n={n}"
        assert log_Rn_sieve >= log_Bn - theta_2n - E_n - 1e-9, f"rough log-mass lower bound failed at n={n}"
        assert S_count >= log_Rn_sieve / log(N) - 1e-9, f"rough count lower bound failed at n={n}"

        if n >= 2:
            L = int(N ** (1 / 3)) + 1
            while L**3 <= N:
                L += 1
            pi_L = sum(1 for p in primes if p <= L)
            rhs_E = pi_L * log(N) + (N // (L * L)) * log(n)
            assert E_n <= rhs_E + 1e-9, f"higher_carry_bound_real failed at n={n}"

    expected_upper_exc = [(3, 5)] if max_n >= 3 else []
    assert upper_exceptions == expected_upper_exc, f"unexpected upper exceptions: {upper_exceptions}"
    # Independently check Erdos's primorial bound prod_{p <= M} p <= 4^M through M = max_n
    primorial = 1
    prime_flags = set(primes)
    for m_idx in range(1, max_n + 1):
        if m_idx in prime_flags:
            primorial *= m_idx
        assert primorial <= 4 ** m_idx, f"Erdos primorial bound failed at M={m_idx}"
    print(f"[PASS] 3-regime anatomy and Erdos primorial bound verified exhaustively for all 1 <= n <= {max_n}:")
    print(
        f"       lower exclusions (p=n+1): {total_mid_lower_excl}, "
        f"forced band hits: {total_mid_forced}, "
        f"upper exclusions (p=2n-1, n>=4): {total_mid_upper_excl}, "
        f"unique upper exception: {upper_exceptions}"
    )


def compute_log_mass_table() -> None:
    ns = [10, 50, 100, 500, 1000, 2000, 5000, 10000, 20000]
    max_2n = 2 * max(ns)
    primes_2n = sieve_primes(max_2n)

    gamma = 0.5772156649015328606
    c_small_asymp = 3.0 - 2.0 * gamma - 2.0 * log(2)
    c_mid_asymp = 2.0 * log(2) - 1.0

    print("\n[DATA] Exact 3-regime log-mass split of B_n = C(n^2 + 2n, 2n):")
    print(
        f"       Heuristic/empirical reference constants: small_c1/n ~ {c_small_asymp:.6f}, "
        f"mid/n ~ {c_mid_asymp:.6f}, (log B_n - 2n log n)/n -> {2 - 2 * log(2):.6f}, "
        f"(log R_n - 2n log n)/n ~ {2 * gamma - 2 * log(2):.6f}, |S_n|/n ~ {2 * log(2):.6f}"
    )
    header = (
        f"{'n':>6} | {'log B_n':>10} | {'small_c1/n':>10} | {'mid/n':>8} | "
        f"{'E(n)':>7} | {'E_2sp':>8} | {'E_3sp':>8} | {'log R_n':>10} | "
        f"{'|S_n|':>6} | {'|S_n|/n':>7} | {'P^+(I_n)':>10}"
    )
    print(header)
    print("-" * len(header))

    for n in ns:
        N = n * n + 2 * n
        log_Bn = sum(log(n * n + k) - log(k) for k in range(1, 2 * n + 1))

        small_c1 = 0.0
        E_n = 0.0
        mid = 0.0
        for p in primes_2n:
            if p > 2 * n:
                break
            vp = padic_val_choose(N, 2 * n, p)
            c1 = c1_carry(n, p)
            vhi = vp - c1
            if p <= n:
                small_c1 += c1 * log(p)
                E_n += vhi * log(p)
            else:
                assert vhi == 0
                mid += vp * log(p)

        S_count, _, log_Rn_sieve, P_max = analyze_interval_sieve(n, primes_2n)
        log_Rn_diff = log_Bn - small_c1 - E_n - mid
        assert abs(log_Rn_sieve - log_Rn_diff) < 1e-6, (n, log_Rn_sieve, log_Rn_diff)

        # 2-split bound: E(n) <= pi(L1) log N + floor(N / L1^2) log n
        L1 = int(N ** (1 / 3)) + 1
        while L1**3 <= N:
            L1 += 1
        pi_L1 = sum(1 for p in primes_2n if p <= L1)
        E_2sp = pi_L1 * log(N) + (N // (L1 * L1)) * log(n)
        assert E_n <= E_2sp + 1e-9

        # 3-split bound: E(n) <= pi(M) log N + theta(L1) + theta(2 L1) + floor(N / (2 L1)^2) log n
        M = isqrt(n + 2) + 1
        L = 2 * L1
        pi_M = sum(1 for p in primes_2n if p <= M)
        theta_L1 = sum(log(p) for p in primes_2n if p <= L1)
        theta_L = sum(log(p) for p in primes_2n if p <= L)
        E_3sp = pi_M * log(N) + theta_L1 + theta_L + (N // (L * L)) * log(n)
        assert E_n <= E_3sp + 1e-9

        assert S_count >= log_Rn_sieve / log(N) - 1e-9
        assert S_count > n / 2

        print(
            f"{n:6d} | {log_Bn:10.2f} | {small_c1 / n:10.5f} | {mid / n:8.5f} | "
            f"{E_n:7.2f} | {E_2sp:8.2f} | {E_3sp:8.2f} | {log_Rn_sieve:10.2f} | "
            f"{S_count:6d} | {S_count / n:7.4f} | {P_max:10d}"
        )


def verify_polynomial_certificate() -> None:
    """Verify exact rational coefficients of the degree-12 polynomial P(2 + u) in Lean."""
    expected = [
        Fraction(19622901, 62500),
        Fraction(193968177, 31250),
        Fraction(397178733, 15625),
        Fraction(816009358, 15625),
        Fraction(829690329, 12500),
        Fraction(3568159233, 62500),
        Fraction(8683972483, 250000),
        Fraction(238063059, 15625),
        Fraction(602093217, 125000),
        Fraction(2151237, 2000),
        Fraction(20196, 125),
        Fraction(1836, 125),
        Fraction(153, 250),
    ]
    assert all(c > 0 for c in expected)

    def eval_lhs(s: Fraction) -> Fraction:
        logn = 6 * s - Fraction(36, 10)
        logN = 2 * logn + Fraction(1, 1000)
        lhs = Fraction(612, 1000) * s**12 - logn - Fraction(17, 10)
        rhs = (
            ((s**6 + 2) / 2 + 1) * logN
            + Fraction(4164, 1000) * (Fraction(1001, 1000) * s**8 + 1)
            + ((Fraction(1001, 1000) * s**8 + 1) / 4) * logn
        )
        return lhs - rhs

    def eval_rhs(u: Fraction) -> Fraction:
        return sum(c * u**k for k, c in enumerate(expected))

    # A degree-12 polynomial identity holds identically iff it agrees at 13 distinct points.
    for k in range(13):
        u = Fraction(k)
        assert eval_lhs(u + 2) == eval_rhs(u), f"mismatch at u={k}"
    print(
        f"\n[PASS] Exact degree-12 polynomial certificate P(2+u) verified at 13 rational points; "
        f"P(2) = {float(expected[0]):.4f} > 0, all 13 coefficients strictly positive."
    )


def verify_large_prime_factor_range(limit: int = 33000) -> None:
    inv_ln2 = 1.0 / log(2)
    two_inv_ln3 = 2.0 / log(3)
    min_ratio_ln2 = float("inf")
    min_ratio_ln3 = float("inf")
    min_n = None
    min_max_ratio_ln2 = float("inf")
    min_max_ratio_ln3 = float("inf")
    min_max_n = None

    for n in range(2, limit + 1):
        start = n * n + 1
        end = (n + 1) * (n + 1)
        p = start if start % 2 == 1 else start + 1
        found = None
        while p < end:
            if is_prime_det(p):
                found = p
                break
            p += 2
        assert found is not None, f"No prime found in I_{n}!"
        q = end - 1 if (end - 1) % 2 == 1 else end - 2
        largest_prime = None
        while q > n * n:
            if is_prime_det(q):
                largest_prime = q
                break
            q -= 2
        assert largest_prime is not None and largest_prime >= found
        rhs1 = inv_ln2 * n * log(n)
        rhs2 = two_inv_ln3 * n * log(n)
        assert found > rhs1, f"Failed (1/ln 2) n log n at n={n}: p={found}, rhs={rhs1}"
        assert found > rhs2, f"Failed (2/ln 3) n log n at n={n}: p={found}, rhs={rhs2}"
        r1 = found / rhs1
        r2 = found / rhs2
        if r1 < min_ratio_ln2:
            min_ratio_ln2 = r1
            min_ratio_ln3 = r2
            min_n = n
        m1 = largest_prime / rhs1
        m2 = largest_prime / rhs2
        if m1 < min_max_ratio_ln2:
            min_max_ratio_ln2 = m1
            min_max_ratio_ln3 = m2
            min_max_n = n

    print(
        f"[PASS] P^+(I_n) > (1/ln 2) n log n and P^+(I_n) > (2/ln 3) n log n "
        f"verified for all 2 <= n <= {limit}"
    )
    print(
        f"       Tightest first-prime witness ratio at n={min_n}: "
        f"p_min / ((1/ln 2) n log n) = {min_ratio_ln2:.4f}, "
        f"p_min / ((2/ln 3) n log n) = {min_ratio_ln3:.4f}"
    )
    print(
        f"       Tightest true P^+(I_n) ratio at n={min_max_n}: "
        f"P^+(I_n) / ((1/ln 2) n log n) = {min_max_ratio_ln2:.4f}, "
        f"P^+(I_n) / ((2/ln 3) n log n) = {min_max_ratio_ln3:.4f}"
    )


def main() -> None:
    verify_three_regime_anatomy(250)
    compute_log_mass_table()
    verify_polynomial_certificate()
    verify_large_prime_factor_range(33000)


if __name__ == "__main__":
    main()
