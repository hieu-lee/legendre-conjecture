#!/usr/bin/env python3
"""Reproduce and verify all computations in Breakthrough 14 (Python 3.9+ stdlib)."""

import cmath
from fractions import Fraction
import math


if not __debug__:
    raise SystemExit("Run without -O so the verification assertions are enabled.")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def is_squarefree(n: int) -> bool:
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def divisors(n: int):
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius(n: int) -> int:
    if n == 1:
        return 1
    cnt = 0
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            cnt += 1
            if n % p == 0:
                return 0
        p += 1
    if n > 1:
        cnt += 1
    return -1 if cnt % 2 else 1


def jacobi(a: int, n: int) -> int:
    assert n > 0 and n % 2 == 1
    a %= n
    t = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                t = -t
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            t = -t
        a %= n
    return t if n == 1 else 0


def kronecker(D: int, n: int) -> int:
    if n == 0:
        return 1 if abs(D) == 1 else 0
    res = 1
    while n % 2 == 0:
        n //= 2
        if D % 2 == 0:
            return 0
        if D % 8 in (3, 5):
            res = -res
    if n > 1:
        res *= jacobi(D % n, n)
    return res


def H_jacobi(e: int) -> Fraction:
    """Elementary Jacobi-moment invariant H(e) = -(1/e) sum_{x=1}^{e-1} x * J(x|e)."""
    return Fraction(-sum(x * jacobi(x, e) for x in range(1, e)), e)


def H_sum_sqfree(d: int) -> Fraction:
    return sum((H_jacobi(e) for e in divisors(d) if e % 4 == 3), Fraction(0))


def H_fund(D: int) -> Fraction:
    """Weighted class number H(D) = 2 h(D) / w(D) for negative fundamental discriminant D."""
    N = -D
    return Fraction(-sum(x * kronecker(D, x) for x in range(1, N)), N)


def factor_neg_disc(N: int):
    """Write -N = D * f^2 with D < 0 fundamental discriminant (N > 0, N ≡ 0, 3 mod 4)."""
    assert N > 0 and N % 4 in (0, 3)
    f = 1
    m = N
    p = 2
    while p * p <= m:
        while m % (p * p) == 0:
            cand = m // (p * p)
            if (-cand) % 4 in (0, 1):
                m = cand
                f *= p
            else:
                break
        p += 1
    return -m, f


def H_hurwitz(N: int) -> Fraction:
    """Hurwitz class number H_Hurw(N) for N > 0, N ≡ 0, 3 (mod 4)."""
    if N % 4 not in (0, 3):
        return Fraction(0)
    D, f = factor_neg_disc(N)
    mult = sum(
        mobius(e) * kronecker(D, e) * sum(divisors(f // e))
        for e in divisors(f)
    )
    return H_fund(D) * mult


def window_sq_sum(d: int, k: int) -> int:
    a = [(n * n) % d for n in range(d)]
    return sum((a[n] - a[(n + k) % d]) ** 2 for n in range(d))


def window_var(d: int, k: int) -> Fraction:
    return Fraction(window_sq_sum(d, k), d ** 3)


def sieve_cov(d: int, k: int) -> Fraction:
    a = [(n * n) % d for n in range(d)]
    r = [a[n] - a[(n + 1) % d] for n in range(d)]
    return Fraction(sum(r[n] * r[(n + k) % d] for n in range(d)), d ** 3)


def lag_alpha(d: int, k: int) -> Fraction:
    N = 4 * k * k
    invd = pow(d, -1, N)
    return Fraction(sum((-j * j * invd) % N for j in range(N)), 2 * N)


def bernoulli_numbers(max_m: int):
    """Negative-convention Bernoulli numbers B_0=1, B_1=-1/2, B_2=1/6, ..."""
    B = [Fraction(0)] * (max_m + 1)
    B[0] = Fraction(1)
    for m in range(1, max_m + 1):
        s = sum(math.comb(m + 1, k) * B[k] for k in range(m))
        B[m] = -s / (m + 1)
    return B


def bernoulli_poly_eval(m: int, x: Fraction, B) -> Fraction:
    return sum(
        (math.comb(m, k) * B[m - k] * (x ** k) for k in range(m + 1)),
        Fraction(0),
    )


def verify_universal_Sk(max_d: int = 60):
    checked = 0
    for d in range(1, max_d + 1):
        a = [(n * n) % d for n in range(d)]
        A0 = sum(a)
        for k in range(d):
            S_act = window_sq_sum(d, k)
            g = math.gcd(2 * k, d)
            c = (k * k) % g
            u_k = (2 * k * k) % d
            T3 = sum(a[n] for n in range(d) if (2 * k * n + k * k) % d < u_k)
            rhs = d * (d * d - g * g) + 6 * d * c * (g - c) - 12 * u_k * A0 + 12 * d * T3
            assert 6 * S_act == rhs, f"Universal S_k mismatch at d={d}, k={k}"
            if d % 2 == 1 and math.gcd(k, d) == 1:
                inv2k = pow(2 * k, -1, d)
                T_cop = sum((((r - k * k) * inv2k) % d) ** 2 % d for r in range(u_k))
                assert 6 * S_act == d * (d * d - 1) - 12 * u_k * A0 + 12 * d * T_cop
                v_k = d - u_k
                T_dual = sum((((r - k * k) * inv2k) % d) ** 2 % d for r in range(d - v_k, d))
                assert 6 * S_act == d * (d * d - 1) + 12 * v_k * A0 - 12 * d * T_dual
            if k >= 1:
                assert 2 * sieve_cov(d, k) == (
                    window_var(d, k + 1) - 2 * window_var(d, k) + window_var(d, k - 1)
                )
            checked += 1
    print(f"[PASS] Universal S_k(d), coprime/dual forms & second-diff law for 1<=d<={max_d} "
          f"({checked} pairs)")


def verify_hurwitz_reciprocity(max_k: int = 12):
    print("\n--- Hurwitz Class-Number Reciprocity Table (k = 1..8) ---")
    total_units = 0
    for k in range(1, max_k + 1):
        terms = []
        for s in divisors(2 * k):
            if not is_squarefree(s):
                continue
            N = (4 * k * k) // s
            if N % 4 in (0, 3):
                terms.append((s, N, H_hurwitz(N)))
        for d in range(1, 4 * k * k, 2):
            if math.gcd(d, 2 * k) != 1:
                continue
            c1_direct = 2 * lag_alpha(d, k) - 2 * k * k
            c1_hurw = Fraction(-k) + sum(
                (kronecker(-s, d) * Hval for s, _, Hval in terms), Fraction(0)
            )
            assert c1_direct == c1_hurw, f"Hurwitz mismatch at k={k}, d={d}: {c1_direct} vs {c1_hurw}"
            total_units += 1
        if k <= 8:
            # Group by fundamental discriminant D of (-s)
            by_D = {}
            for s, N, Hval in terms:
                D = -s if (-s) % 4 == 1 else -4 * s
                by_D[D] = by_D.get(D, Fraction(0)) + Hval
            desc = " + ".join(f"({by_D[D]})*chi_{{{D}}}" for D in sorted(by_D, reverse=True))
            print(f"  k = {k}: c_1(d, {k}) = -{k} + {desc}")
    print(f"[PASS] Hurwitz reciprocity verified for ALL k = 1..{max_k} across {total_units} coprime classes")


def verify_third_term_and_lag_laws():
    # 1. Exact third-term linear expansion for k=1..5 above (k^2 - 1)^2
    count_T = 0
    for k in range(1, 6):
        lo = max(3, (k * k - 1) ** 2 + 1)
        for d in range(lo, lo + 200):
            if d % 2 == 0 or math.gcd(k, d) != 1:
                continue
            u_k = (2 * k * k) % d
            inv2k = pow(2 * k, -1, d)
            T_act = sum((((r - k * k) * inv2k) % d) ** 2 % d for r in range(u_k))
            T_pred = lag_alpha(d, k) * d + Fraction(2 * k ** 4 + 1, 12)
            assert T_act == T_pred, f"T_k mismatch at k={k}, d={d}"
            count_T += 1
    print(f"\n[PASS] Exact third-term linear expansion T_k(d) = alpha*d + (2k^4+1)/12 ({count_T} cases)")

    # 2. C_2(d) for odd squarefree 64 < d <= 250, gcd(d, 6) = 1
    c2_cnt = 0
    for d in range(65, 251, 2):
        if math.gcd(d, 6) != 1 or not is_squarefree(d):
            continue
        act = sieve_cov(d, 2)
        pred = (
            (Fraction(2, 3) * jacobi(-3, d) - jacobi(-2, d)) / d
            + Fraction(31, 3 * d * d)
            + Fraction(4, d * d) * H_sum_sqfree(d)
        )
        assert act == pred, f"C_2 mismatch at d={d}"
        c2_cnt += 1

    # 3. C_3(d) and double cancellation 2 C_2(d) + C_3(d) for odd squarefree 225 < d <= 360
    c3_cnt = 0
    for d in range(227, 361, 2):
        if math.gcd(d, 6) != 1 or not is_squarefree(d):
            continue
        act2 = sieve_cov(d, 2)
        act3 = sieve_cov(d, 3)
        Hs = H_sum_sqfree(d)
        pred3 = (
            (2 * jacobi(-2, d) - Fraction(4, 3) * jacobi(-3, d)) / d
            + Fraction(61, 3 * d * d)
            + Fraction(4, d * d) * Hs
        )
        assert act3 == pred3, f"C_3 mismatch at d={d}"
        assert 2 * act2 + act3 == Fraction(41, d * d) + Fraction(12, d * d) * Hs
        c3_cnt += 1

    print(f"[PASS] Exact C_2(d) ({c2_cnt} moduli), C_3(d) & double cancellation 2*C_2+C_3 ({c3_cnt} moduli)")


def verify_dual_prime_families_and_avg():
    print("\n--- Dual Prime Families p = 2k^2 ± 1 ---")
    add_primes = []
    for k in range(1, 30, 2):
        p = 2 * k * k + 1
        if not is_prime(p):
            continue
        H = H_jacobi(p)
        w = window_var(p, k)
        pred = Fraction(1, 6) + Fraction(1, 4 * p) - Fraction(11, 12 * p * p) - Fraction(2 * H, p * p)
        assert w == pred, f"2k^2+1 mismatch at k={k}, p={p}"
        add_primes.append((k, p, H, w))
        print(f"  p = 2*{k}^2 + 1 = {p:4d} (h={str(H):>3s}): W_{k}(p) = {float(w):.8f} EXACT")

    sub_primes = []
    for k in range(2, 26, 2):
        p = 2 * k * k - 1
        if not is_prime(p):
            continue
        H = H_jacobi(p)
        w = window_var(p, k)
        pred = Fraction(1, 6) - Fraction(3, 4 * p) + Fraction(13, 12 * p * p) + Fraction(2 * H, p * p)
        assert w == pred, f"2k^2-1 mismatch at k={k}, p={p}"
        sub_primes.append((k, p, H, w))
        print(f"  p = 2*{k}^2 - 1 = {p:4d} (h={str(H):>3s}): W_{k}(p) = {float(w):.8f} EXACT")

    # Global all-lag average on all odd primes <= 101
    B = bernoulli_numbers(6)
    avg_cnt = 0
    for p in range(3, 102, 2):
        if not is_prime(p):
            continue
        avg = sum((window_var(p, k) for k in range(p)), Fraction(0)) / p
        if p % 4 == 1:
            B2_chi = p * sum(
                (jacobi(x, p) * bernoulli_poly_eval(2, Fraction(x, p), B) for x in range(p)),
                Fraction(0),
            )
            pred = Fraction(p * p - 1, 6 * p * p) + Fraction(2, p * p) * B2_chi
        else:
            H = H_jacobi(p)
            pred = Fraction(p * p - 1, 6 * p * p) - Fraction(2, p * p) * (H + H * H)
        assert avg == pred, f"avg_windowVar mismatch at p={p}"
        avg_cnt += 1

    # Check small wraparound boundary deviation |W_k(p) - 1/6| at 2k^2 = p ± 1 vs naive 2H/p
    for k, p, H, w in [(27, 1459, H_jacobi(1459), window_var(1459, 27)),
                       (18, 647, H_jacobi(647), window_var(647, 18)),
                       (24, 1151, H_jacobi(1151), window_var(1151, 24))]:
        naive_term = float(2 * H / p)
        actual_dev = abs(float(w) - 1.0 / 6.0)
        assert actual_dev < 0.002 and actual_dev < 0.02 * naive_term, (
            f"Boundary deviation check failed at p={p}: dev={actual_dev}, naive={naive_term}"
        )
    print(f"[PASS] Dual prime families ({len(add_primes)} add, {len(sub_primes)} sub), "
          f"avg_windowVar_prime ({avg_cnt} primes), & wraparound boundary deviation at 2k^2 = p ± 1 "
          f"(p=647, 1151, 1459)")


def verify_moments_and_bernoulli(max_d: int = 105):
    B = bernoulli_numbers(6)

    def B1(t: Fraction) -> Fraction:
        return t - Fraction(1, 2)

    def B2(t: Fraction) -> Fraction:
        return t * t - t + Fraction(1, 6)

    def B4(t: Fraction) -> Fraction:
        return t ** 4 - 2 * t ** 3 + t ** 2 - Fraction(1, 30)

    # 1. Odd-moment vanishing + M_4(d) + M_6(d) on ALL odd squarefree 3 <= d <= max_d
    sqf_cnt = 0
    for d in range(3, max_d + 1, 2):
        if not is_squarefree(d):
            continue
        a = [(n * n) % d for n in range(d)]
        r = [a[n] - a[(n + 1) % d] for n in range(d)]
        # Odd moments vanish
        for m_odd in (1, 3, 5):
            assert sum(x ** m_odd for x in r) == 0
        M4 = Fraction(sum(x ** 4 for x in r), d ** 5)
        M6 = Fraction(sum(x ** 6 for x in r), d ** 7)
        Hs = H_sum_sqfree(d)
        D21 = sum(
            (B2(Fraction((2 * n) % d, d)) * B1(Fraction(a[n], d)) for n in range(d)),
            Fraction(0),
        )
        D41 = sum(
            (B4(Fraction((2 * n) % d, d)) * B1(Fraction(a[n], d)) for n in range(d)),
            Fraction(0),
        )
        c_mid = Fraction(-1, 2) if d % 4 == 1 else Fraction(-3, 2)
        M4_pred = (
            Fraction(1, 15) + c_mid / d + Fraction(7, 3 * d ** 2) - Fraction(6, d ** 3)
            + Fraction(41, 10 * d ** 4)
            + Fraction(4 * d ** 2 + 8, d ** 4) * Hs
            - Fraction(24, d ** 2) * D21
        )
        M6_pred = (
            Fraction(1, 28) + c_mid / d + Fraction(7, 3 * d ** 2) - Fraction(15, d ** 3)
            + Fraction(41, 4 * d ** 4) - Fraction(15, d ** 5) + Fraction(247, 42 * d ** 6)
            + Fraction(4 * d ** 4 + 20 * d ** 2 + 12, d ** 6) * Hs
            - Fraction(60 * d ** 2 + 120, d ** 4) * D21
            - Fraction(60, d ** 2) * D41
        )
        assert M4 == M4_pred, f"M_4 mismatch at d={d}"
        assert M6 == M6_pred, f"M_6 mismatch at d={d}"
        sqf_cnt += 1

    # 2. Direct prime Bernoulli moments for m = 1..6 and odd primes p <= 47
    dir_cnt = 0
    for p in range(3, 48, 2):
        if not is_prime(p):
            continue
        for m in range(1, 7):
            lhs = sum(
                (bernoulli_poly_eval(m, Fraction((n * n) % p, p), B) for n in range(p)),
                Fraction(0),
            ) / p
            B_m_chi = (p ** (m - 1)) * sum(
                (jacobi(x, p) * bernoulli_poly_eval(m, Fraction(x, p), B) for x in range(p)),
                Fraction(0),
            )
            rhs = (B[m] + B_m_chi) / (p ** m)
            assert lhs == rhs, f"Direct Bernoulli moment mismatch at p={p}, m={m}"
            dir_cnt += 1

    print(f"\n[PASS] Odd-moment vanishing, exact M_4(d) & M_6(d) on ALL {sqf_cnt} odd squarefree "
          f"3 <= d <= {max_d}")
    print(f"[PASS] Direct prime Bernoulli moments (m=1..6, p<=47; {dir_cnt} checks)")


def verify_spectral_salie_dual():
    print("\n--- Spectral Salié-Sum / Cotangent-Cosecant Dual for D_{2,1}^{(2)}(p) ---")
    max_err = 0.0
    checked = 0
    for p in range(5, 48, 2):
        if not is_prime(p):
            continue
        D_direct = sum(
            ((((2 * n) % p) / p) ** 2 - (((2 * n) % p) / p) + 1.0 / 6.0)
            * (((n * n) % p) / p - 0.5)
            for n in range(p)
        )
        eps_p = 1.0 if p % 4 == 1 else 1j
        H_p = float(H_jacobi(p)) if p % 4 == 3 else 0.0
        term0 = (-0.5 - H_p) / (6.0 * p * p)
        term_half = -(p * p - 1.0) / (12.0 * p * p)
        inv_h = [0] + [pow(h, -1, p) for h in range(1, p)]
        cot_dual = 0j
        for k in range(1, p):
            salie_cot = sum(
                jacobi(h, p)
                * (0.5j / math.tan(math.pi * h / p))
                * cmath.exp(-2j * math.pi * ((k * k * inv_h[h]) % p) / p)
                for h in range(1, p)
            )
            cot_dual += (eps_p / (2.0 * (p ** 2.5) * (math.sin(math.pi * k / p) ** 2))) * salie_cot
        D_spectral = term0 + term_half + cot_dual.real
        err = abs(D_direct - D_spectral)
        max_err = max(max_err, err)
        assert err < 1e-11, f"Spectral dual mismatch at p={p}: err={err}"
        assert abs(cot_dual.imag) < 1e-11, f"Non-real imaginary part at p={p}: {cot_dual.imag}"
        checked += 1
        if p in (5, 7, 11, 13, 19, 23, 37, 47):
            print(f"  p={p:2d} ({p%4} mod 4): D_direct={D_direct:+.10f}, "
                  f"D_spectral={D_spectral:+.10f}, |diff|={err:.2e}")
    print(f"[PASS] Spectral Salié-sum dual for D_{{2,1}}^{{(2)}}(p) verified on {checked} primes "
          f"(max |diff| = {max_err:.2e})")


def verify_all_lag_invariance(max_d: int = 150):
    def third_term(d: int, k: int) -> int:
        u_k = (2 * k * k) % d
        return sum((n * n) % d for n in range(d) if (2 * k * n + k * k) % d < u_k)

    checked = 0
    for d in range(3, max_d + 1, 2):
        if not is_squarefree(d):
            continue
        hs = H_sum_sqfree(d)
        k = 0
        while 2 * (k + 1) * (k + 1) < d:
            if k <= 1 or math.gcd(k * (k * k - 1), d) == 1:
                ck = sieve_cov(d, k)
                if k == 0:
                    rk = (Fraction(d * d - 1, 6 * d * d)
                          - Fraction(2 * (d - 1), d * d)
                          + Fraction(2 * third_term(d, 1), d * d))
                elif k == 1:
                    rk = (-Fraction(d * d - 1, 12 * d * d)
                          - Fraction(2 * (d - 1), d * d)
                          + Fraction(third_term(d, 2) - 2 * third_term(d, 1), d * d))
                else:
                    rk = (-Fraction(2 * (d - 1), d * d)
                          + Fraction(third_term(d, k + 1) - 2 * third_term(d, k) + third_term(d, k - 1), d * d))
                lhs = ck - Fraction(4, d * d) * hs
                assert lhs == rk, f"All-lag invariance mismatch at d={d}, k={k}: {lhs} != {rk}"
                checked += 1
            k += 1
    assert checked >= 200
    print(f"[PASS] Universal all-lag class-number invariance C_k(d) - 4*H_sum(d)/d^2 = R_k(d) "
          f"verified across {checked} admissible (d, k) pairs for odd sqf d <= {max_d}")


def main():
    verify_universal_Sk(60)
    verify_hurwitz_reciprocity(12)
    verify_all_lag_invariance(150)
    verify_third_term_and_lag_laws()
    verify_dual_prime_families_and_avg()
    verify_moments_and_bernoulli(105)
    verify_spectral_salie_dual()
    print("\nALL BREAKTHROUGH 14 VERIFICATIONS PASSED WITH EXIT CODE 0.")


if __name__ == "__main__":
    main()
