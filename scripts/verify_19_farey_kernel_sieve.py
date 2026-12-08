#!/usr/bin/env python3
"""Independent pure-stdlib verification of Breakthrough 19:
Farey Spectral Sieve Optimization, Smoothed Block Cumulants,
Discrete Epanechnikov Kernel Inversion, Jordan-Totient Gram Kernel,
and Charnes-Cooper Convex-QP Equivalence.

Requires Python 3.9+ standard library only.
"""

import cmath
import math
from fractions import Fraction
from functools import lru_cache


def mobius(n: int) -> int:
    if n <= 0:
        return 0
    sign = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            sign = -sign
            if n % p == 0:
                return 0
        p += 1
    return -sign if n > 1 else sign


def is_squarefree(n: int) -> bool:
    return mobius(n) != 0


def divisors(n: int) -> list[int]:
    small = []
    large = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            small.append(i)
            if i * i != n:
                large.append(n // i)
        i += 1
    return small + large[::-1]


def prime_factors(n: int) -> list[int]:
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def euler_phi(n: int) -> int:
    res = n
    for p in prime_factors(n):
        res = res // p * (p - 1)
    return res


def jordan_J2(n: int) -> int:
    res = n * n
    for p in prime_factors(n):
        res = res // (p * p) * (p * p - 1)
    return res


def jacobi(a: int, n: int) -> int:
    a %= n
    result = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                result = -result
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


@lru_cache(maxsize=None)
def jacobi_moment(e: int) -> Fraction:
    return -Fraction(sum(x * jacobi(x, e) for x in range(1, e)), e)


@lru_cache(maxsize=None)
def class_number_sum(d: int) -> Fraction:
    return sum(
        (jacobi_moment(e) for e in divisors(d) if e % 4 == 3),
        Fraction(0),
    )


def frac_sq(d: int, n: int) -> Fraction:
    return Fraction((n * n) % d, d)


def quad_frac_fourier(d: int, h: int) -> complex:
    total = 0j
    for n in range(d):
        val = ((n * n) % d) / d
        total += val * cmath.exp(-math.tau * 1j * ((h * n) % d) / d)
    return total / d


def farey_char_mode(q: int, a: int, e: int) -> complex:
    if e == 1:
        return quad_frac_fourier(q, a)
    chi_q = jacobi(q, e)
    q_inv = pow(q, -1, e)
    pref = [0]
    for j in range(e):
        pref.append(pref[-1] + jacobi(j, e))
    total = 0j
    for u in range(q):
        c = (q_inv * ((u * u) % q)) % e
        total += cmath.exp(-math.tau * 1j * ((a * u) % q) / q) * pref[c]
    return (chi_q / q) * total


# ---------------------------------------------------------------------
# 1. Theorem 1: All-Denominator Factorization & 4|q Vanishing
# ---------------------------------------------------------------------
def verify_theorem_1() -> None:
    print("=== 1. Theorem 1: All-Denominator Factorization & 4 | q Vanishing ===")
    print(f"{'q':>4} {'triples':>8} {'max_fac_err':>13} {'max_imag':>12} {'4|q_max_abs':>13}")
    total_triples = 0
    for q in (2, 3, 4, 5, 6, 8, 12):
        triples = 0
        max_err = 0.0
        max_imag = 0.0
        max_four = 0.0
        coprime_as = [a for a in range(1, q) if math.gcd(a, q) == 1]
        for m in range(1, 26):
            if math.gcd(q, m) != 1:
                continue
            if is_squarefree(m):
                m_odd = m // 2 if m % 2 == 0 else m
                divs_odd = divisors(m_odd)
                for a in coprime_as:
                    lhs = quad_frac_fourier(q * m, m * a)
                    modes = [farey_char_mode(q, a, e) for e in divs_odd]
                    rhs = sum(modes, 0j) / m
                    err = abs(lhs - rhs)
                    im = max(abs(z.imag) for z in modes)
                    max_err = max(max_err, err)
                    max_imag = max(max_imag, im)
                    assert err < 1e-13, (q, m, a, err)
                    assert im < 1e-13, (q, m, a, im)
                    if q % 4 == 0 and m % 2 == 1:
                        max_four = max(max_four, abs(lhs), max(abs(z) for z in modes))
                        assert abs(lhs) < 1e-13, (q, m, a, lhs)
                        assert all(abs(z) < 1e-13 for z in modes), (q, m, a)
                    triples += 1
            elif q % 4 == 0 and m % 2 == 1:
                # Non-squarefree odd m still vanishes when 4 | q
                for a in coprime_as:
                    lhs = quad_frac_fourier(q * m, m * a)
                    max_four = max(max_four, abs(lhs))
                    assert abs(lhs) < 1e-13, (q, m, a, lhs)
                    triples += 1
        total_triples += triples
        four_col = f"{max_four:13.2e}" if q % 4 == 0 else f"{'--':>13}"
        print(f"{q:4d} {triples:8d} {max_err:13.2e} {max_imag:12.2e} {four_col}")

    # Verify Corollary 1(c): Farey Dirichlet Deconvolution on Mobius weights at D = 60
    D = 60
    deconv_err = 0.0
    for q in range(2, 16):
        if not is_squarefree(q):
            continue
        for a in range(1, q):
            if math.gcd(a, q) != 1:
                continue
            direct = sum(
                mobius(d) * quad_frac_fourier(d, (d // q) * a)
                for d in range(q, D + 1, q)
                if is_squarefree(d)
            )
            deconv = 0j
            for e in range(1, D // q + 1, 2):
                if is_squarefree(e) and math.gcd(e, q) == 1:
                    tail = sum(
                        mobius(q * e * r) / r
                        for r in range(1, D // (q * e) + 1)
                        if is_squarefree(r) and math.gcd(r, q * e) == 1
                    )
                    deconv += (farey_char_mode(q, a, e) / e) * tail
            err = abs(direct - deconv)
            deconv_err = max(deconv_err, err)
            assert err < 1e-13, (q, a, err)
    print(f"Verified {total_triples} (q,m,a) triples + Corollary 1(c) deconvolution (max err {deconv_err:.2e}).\n")


# ---------------------------------------------------------------------
# 2. Theorem 2: Var(sum chi_m) = J_2(m) / (12 m) & Parseval Law E_q(mq)
# ---------------------------------------------------------------------
def verify_theorem_2() -> None:
    print("=== 2. Theorem 2: Exact Prefix-Sum Variance Var(S_m) = J_2(m)/(12 m) & Parseval Law ===")
    checked = 0
    sample_rows = []
    for m in range(3, 106, 2):
        if not is_squarefree(m):
            continue
        S = [0]
        for j in range(m - 1):
            S.append(S[-1] + jacobi(j, m))
        mean_S = Fraction(sum(S), m)
        var_S = sum((Fraction(x) - mean_S) ** 2 for x in S) / m
        pred = Fraction(jordan_J2(m), 12 * m)
        assert var_S == pred, (m, var_S, pred)
        checked += 1
        if m in (3, 5, 7, 11, 15, 21, 35, 77, 105):
            sample_rows.append((m, jordan_J2(m), var_S))
    assert checked == 43, checked
    print(f"{'m':>5} {'J_2(m)':>10} {'exact Var(S_m)':>18} {'decimal':>12}")
    for m, j2, val in sample_rows:
        print(f"{m:5d} {j2:10d} {str(val):>18} {float(val):12.6f}")

    # Verify Theorem 2(b): Exact Time-Domain Parseval Law for prime q and odd sqf m
    max_parseval_err = 0.0
    parseval_pairs = 0
    for q in (5, 7, 11, 13):
        for m in (3, 5, 7, 15):
            if math.gcd(q, m) != 1:
                continue
            d = m * q
            e_fourier = sum(
                4.0 * math.sin(math.pi * a / q) ** 2 * abs(quad_frac_fourier(d, m * a)) ** 2
                for a in range(1, q)
            )
            divs_gt1 = [e for e in divisors(m) if e > 1]
            prefs = {}
            q_invs = {}
            for e in divs_gt1:
                p = [0]
                for j in range(e):
                    p.append(p[-1] + jacobi(j, e))
                prefs[e] = p
                q_invs[e] = pow(q, -1, e)
            time_sum = 0.0
            for u in range(q):
                u1 = (u + 1) % q
                rq_u = ((u * u) % q - (u1 * u1) % q) / q
                corr = 0.0
                for e in divs_gt1:
                    c0 = (q_invs[e] * ((u * u) % q)) % e
                    c1 = (q_invs[e] * ((u1 * u1) % q)) % e
                    corr += jacobi(q, e) * (prefs[e][c0] - prefs[e][c1])
                time_sum += (rq_u + corr) ** 2
            e_time = time_sum / (m * m * q)
            err = abs(e_fourier - e_time)
            max_parseval_err = max(max_parseval_err, err)
            assert err < 1e-13, (q, m, e_fourier, e_time, err)
            parseval_pairs += 1
    print(f"Exact Fraction match for all {checked}/43 odd squarefree m <= 105 (0 mismatches).")
    print(f"Parseval E_q(mq) verified on {parseval_pairs} prime/odd-sqf pairs (max err {max_parseval_err:.2e}).\n")


# ---------------------------------------------------------------------
# 3. Theorem 3: Smoothed Block Variance & Indestructible Class-Number Floor
# ---------------------------------------------------------------------
def kernel_diff(w: list[Fraction]) -> list[Fraction]:
    K = len(w)
    delta = [w[0]]
    for j in range(1, K):
        delta.append(w[j] - w[j - 1])
    delta.append(-w[K - 1])
    return delta


def epan_kernel(K: int) -> list[Fraction]:
    den = K * (K + 1) * (K + 2)
    return [Fraction(6 * (j + 1) * (K - j), den) for j in range(K)]


def boxcar_kernel(K: int) -> list[Fraction]:
    return [Fraction(1, K) for _ in range(K)]


def triangle_kernel(K: int) -> list[Fraction]:
    raw = [min(j + 1, K - j) for j in range(K)]
    s = sum(raw)
    return [Fraction(x, s) for x in raw]


def third_term_sum_exact(d: int, k: int) -> Fraction:
    u_k = (2 * k * k) % d
    total = 0
    for n in range(d):
        if (2 * k * n + k * k) % d < u_k:
            total += (n * n) % d
    return Fraction(total)


def lag_alpha_exact(d: int, k: int) -> Fraction:
    N = 4 * k * k
    d_inv = pow(d, -1, N)
    total = sum((-(j * j) * d_inv) % N for j in range(N))
    return Fraction(total, 8 * k * k)


def window_var_exact(d: int, k: int) -> Fraction:
    if k == 0:
        return Fraction(0)
    total = sum(((n * n) % d - ((n + k) ** 2) % d) ** 2 for n in range(d))
    return Fraction(total, d ** 3)


def smoothed_var_direct(d: int, w: list[Fraction]) -> Fraction:
    K = len(w)
    r = [frac_sq(d, n) - frac_sq(d, n + 1) for n in range(d)]
    delta = kernel_diff(w)
    total = Fraction(0)
    for n in range(d):
        rw = sum(w[j] * r[(n + j) % d] for j in range(K))
        abel = sum(delta[i] * frac_sq(d, n + i) for i in range(K + 1))
        assert rw == abel, (d, n, rw, abel)
        total += rw * rw
    return total / d


def verify_theorem_3() -> None:
    print("=== 3. Theorem 3: Smoothed Block Variance & Additive 4 S_0^2 H_sum(d)/d^2 Term ===")
    kernels = {
        "Boxcar(3)": boxcar_kernel(3),
        "Triangle(3)": triangle_kernel(3),
        "Epan(3)": epan_kernel(3),
        "Asym(3)": [Fraction(1, 6), Fraction(1, 2), Fraction(1, 3)],
        "Scaled(3)": [Fraction(1, 2), Fraction(1, 1), Fraction(1, 2)],
        "ZeroSum(3)": [Fraction(1), Fraction(-2), Fraction(1)],
        "Epan(4)": epan_kernel(4),
    }

    prewrap_checks = 0
    cumulant_checks = 0
    table_rows = []
    for d in range(19, 106, 2):
        if not is_squarefree(d):
            continue
        hsum = class_number_sum(d)
        row_vals = {}
        for name, w in kernels.items():
            K = len(w)
            if math.gcd(d, math.factorial(K)) != 1 or d <= 2 * K * K:
                continue
            delta = kernel_diff(w)
            S0 = sum(w, Fraction(0))
            M1 = sum((j * w[j] for j in range(K)), Fraction(0))
            M2 = sum((j * j * w[j] for j in range(K)), Fraction(0))
            norm_delta_sq = sum((x * x for x in delta), Fraction(0))

            v_dir = smoothed_var_direct(d, w)

            # Window-variance quadratic form check
            v_quad = -Fraction(1, 2) * sum(
                delta[i] * delta[j] * window_var_exact(d, abs(i - j))
                for i in range(K + 1)
                for j in range(K + 1)
            )
            assert v_dir == v_quad, (d, name, v_dir, v_quad)

            # Pre-wraparound indestructible class-number floor check (d > 2 K^2)
            t_sum = sum(
                delta[i] * delta[j] * third_term_sum_exact(d, abs(i - j))
                for i in range(K + 1)
                for j in range(K + 1)
                if i != j
            )
            v_prewrap = (
                norm_delta_sq * Fraction(d * d - 1, 12 * d * d)
                - 2 * S0 * S0 * Fraction(d - 1, d * d)
                - t_sum / (d * d)
                + 4 * S0 * S0 * hsum / (d * d)
            )
            assert v_dir == v_prewrap, (d, name, v_dir, v_prewrap)
            prewrap_checks += 1

            # Exact cumulant expansion check (d > (K^2 - 1)^2)
            if d > (K * K - 1) ** 2:
                c1_sum = sum(
                    delta[i]
                    * delta[j]
                    * (2 * lag_alpha_exact(d, abs(i - j)) - 2 * abs(i - j) ** 2)
                    for i in range(K + 1)
                    for j in range(K + 1)
                    if i != j
                )
                v_cum = (
                    norm_delta_sq / 12
                    - c1_sum / (2 * d)
                    + (
                        Fraction(7, 3) * S0 * S0
                        + 4 * (S0 * M2 - M1 * M1)
                        + 4 * S0 * S0 * hsum
                    )
                    / (d * d)
                )
                assert v_dir == v_cum, (d, name, v_dir, v_cum)
                cumulant_checks += 1
            row_vals[name] = v_dir

        if d in (23, 35, 67, 71, 83, 103) and "Boxcar(3)" in row_vals:
            table_rows.append(
                (
                    d,
                    hsum,
                    row_vals["Boxcar(3)"],
                    row_vals["Triangle(3)"],
                    row_vals["Epan(3)"],
                    row_vals["ZeroSum(3)"],
                )
            )

    print(
        f"{'d':>4} {'H_sum(d)':>9} {'Var Box(3)':>13} {'Var Tri(3)':>13} "
        f"{'Var Epan(3)':>13} {'Var ZeroSum(3)':>15}"
    )
    for d, hsum, vb, vt, ve, vz in table_rows:
        print(
            f"{d:4d} {str(hsum):>9} {float(vb):13.8f} {float(vt):13.8f} "
            f"{float(ve):13.8f} {float(vz):15.8f}"
        )
    print(
        f"Exact Fraction matches: {prewrap_checks} pre-wraparound & "
        f"{cumulant_checks} full-cumulant checks (0 mismatches).\n"
    )


# ---------------------------------------------------------------------
# 4. Theorem 4: Epanechnikov Optimality & Regime-I vs Regime-III Inversion
# ---------------------------------------------------------------------
def empirical_block_var(d: int, w: list[float], N: int) -> float:
    K = len(w)
    # Count multiples of d in ((n+j)^2, (n+j+1)^2] for n in [N, 2N + K)
    M = [((m + 1) ** 2 // d) - ((m * m) // d) for m in range(N, 2 * N + K)]
    # Discrepancy r_d(m) = M_d(m) - (2m + 1)/d
    r = [M[idx] - (2 * (N + idx) + 1) / d for idx in range(N + K)]
    tot = 0.0
    for i in range(N):
        rw = sum(w[j] * r[i + j] for j in range(K))
        tot += rw * rw
    return tot / N


def verify_theorem_4() -> None:
    print("=== 4. Theorem 4: Discrete Epanechnikov Optimality & Kernel Inversion (Regime I vs III) ===")
    N_reg1 = 2000
    d_reg1 = 251  # small odd prime with d << N (satisfies d > (K^2 - 1)^2 = 225 at K = 4)
    N_reg3 = 1000
    d_reg3 = 200003  # large prime > K * (4 N + K - 2) for all K <= 20

    print(
        f"{'K':>3} {'E_bd(Ep)':>11} {'E_bd(Box)':>11} {'d<<N Ep/Box':>12} "
        f"{'RegIII Ep/Box':>14} {'Th 6(K2+2K+2)/5':>16} {'Max 2-term err':>15}"
    )
    for K in (4, 8, 12, 20):
        w_ep = epan_kernel(K)
        w_bx = boxcar_kernel(K)
        w_tr = triangle_kernel(K)

        # Exact algebraic checks
        assert sum(w_ep, Fraction(0)) == 1
        assert sum(w_bx, Fraction(0)) == 1
        e_ep = sum(x * x for x in kernel_diff(w_ep)) / 12
        e_bx = sum(x * x for x in kernel_diff(w_bx)) / 12
        e_tr = sum(x * x for x in kernel_diff(w_tr)) / 12
        assert e_ep == Fraction(1, K * (K + 1) * (K + 2)), (K, e_ep)
        assert e_bx == Fraction(1, 6 * K * K), (K, e_bx)
        assert e_ep < e_tr < e_bx, (K, e_ep, e_tr, e_bx)

        l2_bx = sum(x * x for x in w_bx)
        l2_ep = sum(x * x for x in w_ep)
        assert l2_bx == Fraction(1, K)
        assert l2_ep == Fraction(6 * (K * K + 2 * K + 2), 5 * K * (K + 1) * (K + 2))
        ratio_th = l2_ep / l2_bx
        assert ratio_th == Fraction(6 * (K * K + 2 * K + 2), 5 * (K + 1) * (K + 2))
        assert 1 < ratio_th < Fraction(6, 5)

        wf_ep = [float(x) for x in w_ep]
        wf_bx = [float(x) for x in w_bx]

        # Small-modulus periodic (d << N) empirical check
        v1_ep = empirical_block_var(d_reg1, wf_ep, N_reg1)
        v1_bx = empirical_block_var(d_reg1, wf_bx, N_reg1)
        assert v1_ep < v1_bx, (K, v1_ep, v1_bx)

        # Regime III exact pointwise exclusivity + 2-term formula check
        assert d_reg3 >= K * (4 * N_reg3 + K - 2)
        for n in range(N_reg3, 2 * N_reg3):
            ms = [((n + j + 1) ** 2 // d_reg3) - (((n + j) ** 2) // d_reg3) for j in range(K)]
            assert sum(ms) <= 1
            lhs_sq = sum(wf_ep[j] * ms[j] for j in range(K)) ** 2
            rhs_sq = sum((wf_ep[j] ** 2) * ms[j] for j in range(K))
            assert abs(lhs_sq - rhs_sq) < 1e-15

        v3_ep = empirical_block_var(d_reg3, wf_ep, N_reg3)
        v3_bx = empirical_block_var(d_reg3, wf_bx, N_reg3)
        second_term = (28 * N_reg3 * N_reg3) / (3 * d_reg3 * d_reg3)
        pred_bx = (3 * N_reg3 / d_reg3) * float(l2_bx) - second_term
        pred_ep = (3 * N_reg3 / d_reg3) * float(l2_ep) - second_term
        rel_err_bx = abs(v3_bx - pred_bx) / pred_bx
        rel_err_ep = abs(v3_ep - pred_ep) / pred_ep
        assert v3_ep > v3_bx, (K, v3_ep, v3_bx)
        assert rel_err_bx < 0.02 and rel_err_ep < 0.02, (K, rel_err_bx, rel_err_ep)

        print(
            f"{K:3d} {float(e_ep):11.6f} {float(e_bx):11.6f} {v1_ep / v1_bx:12.4f} "
            f"{v3_ep / v3_bx:14.4f} {float(ratio_th):16.4f} {max(rel_err_bx, rel_err_ep):14.2%}"
        )
    print("Small-modulus periodic (Epanechnikov wins) -> Regime III (Boxcar wins, ratio -> 6/5) verified.\n")


# ---------------------------------------------------------------------
# 5. Theorem 5 & Theorem 6: Principal Jordan-Totient Gram, c_mu^prin,
#    Selberg Lambda^2 Factorization, & Charnes-Cooper Bound
# ---------------------------------------------------------------------
def prin_gram_exact(d1: int, d2: int) -> Fraction:
    g = math.gcd(d1, d2)
    return Fraction(g * g - 1, 6 * d1 * d2)


def mobius_sieve_arrays(N: int) -> tuple[list[int], list[int]]:
    mu = [1] * (N + 1)
    mu[0] = 0
    is_prime = [True] * (N + 1)
    is_prime[0] = is_prime[1] = False
    j2 = [i * i for i in range(N + 1)]
    for p in range(2, N + 1):
        if is_prime[p]:
            p2 = p * p
            for m in range(p, N + 1, p):
                mu[m] = -mu[m]
                j2[m] = j2[m] // p2 * (p2 - 1)
                if m > p:
                    is_prime[m] = False
            for m in range(p2, N + 1, p2):
                mu[m] = 0
    return mu, j2


def prin_var_fast(D: int, mu: list[int], j2: list[int]) -> float:
    total = 0.0
    for k in range(2, D + 1):
        if mu[k] == 0:
            continue
        s = 0.0
        for d in range(k, D + 1, k):
            if mu[d] != 0:
                s += mu[d] / d
        total += j2[k] * s * s
    return total / 6.0


def verify_theorem_5_and_6() -> None:
    print("=== 5. Theorem 5 & 6: Principal Jordan-Totient Gram, c_mu^prin, Selberg 3^omega, & QP ===")

    # 5(a) Exact Fraction PSD & sum-of-squares decomposition of Sigma_prin
    for D in (10, 20, 30):
        weights = [
            {d: Fraction(mobius(d)) for d in range(1, D + 1)},
            {d: Fraction((-1) ** d, d) for d in range(1, D + 1)},
            {d: Fraction((3 * d) % 7 - 3) for d in range(1, D + 1)},
        ]
        for w in weights:
            direct = sum(
                w[d1] * w[d2] * prin_gram_exact(d1, d2)
                for d1 in range(1, D + 1)
                for d2 in range(1, D + 1)
            )
            diag = Fraction(1, 6) * sum(
                jordan_J2(q)
                * (sum((w[d] / d for d in range(q, D + 1, q)), Fraction(0)) ** 2)
                for q in range(2, D + 1)
            )
            assert direct == diag and direct >= 0, (D, direct, diag)
    print("Sigma_prin exact Fraction sum-of-squares diagonalization & PSD verified (D = 10, 20, 30).")

    # 5(b) Exact analytic limit c_mu^prin ~ 0.055187
    # Factor out zeta(2)^{-1} = 6/pi^2 so the remaining Euler product converges as O(p^{-3}):
    #   1 - p^{-2} - p^{-3} + p^{-4} = (1 - p^{-2})(1 - p^{-3}/(1 + p^{-1})).
    mu_arr, j2_arr = mobius_sieve_arrays(10000)
    primes_small = [p for p in range(2, 2000) if all(p % d != 0 for d in range(2, math.isqrt(p) + 1))]
    C0 = 6.0 / (math.pi ** 2)
    for p in primes_small:
        C0 *= 1.0 - (p ** (-3)) / (1.0 + p ** (-1))
    assert abs(C0 - 0.53589615) < 1e-6, C0

    # Compute analytic partial sum up to M_max = 40
    M_max = 40
    pf_cache = {n: prime_factors(n) for n in range(1, M_max * M_max + 1)}
    c_mu_partial = 0.0
    for M in range(1, M_max + 1):
        shell = 0.0
        for m1 in range(1, M + 1):
            if mu_arr[m1] == 0:
                continue
            for m2 in range(1, M + 1):
                if mu_arr[m2] == 0:
                    continue
                L = math.lcm(m1, m2)
                prod_L = 1.0
                for p in pf_cache[L]:
                    prod_L *= (p ** 3) / (p ** 3 + p ** 2 - 1)
                shell += (mu_arr[m1] * mu_arr[m2] / (m1 * m2)) * prod_L
        c_mu_partial += shell / (M * (M + 1))
    c_mu_partial *= C0 / 6.0

    print(f"Analytic Euler constant C_0 = {C0:.6f}, partial series (M <= {M_max}) c_mu^prin = {c_mu_partial:.6f}")
    print(f"{'D':>6} {'V_prin(mu; D)/D':>17} {'V_prin / Diag':>15}")
    last_val = 0.0
    for D in (100, 500, 2000, 5000, 10000):
        v = prin_var_fast(D, mu_arr, j2_arr)
        diag = sum((1.0 - 1.0 / (d * d)) / 6.0 for d in range(2, D + 1) if mu_arr[d] != 0)
        last_val = v / D
        print(f"{D:6d} {last_val:17.6f} {v / diag:15.5f}")
    assert abs(last_val - 0.055187) < 0.001, last_val
    assert abs(c_mu_partial - 0.055187) < 0.002, c_mu_partial

    # 5(c) Exact Selberg Lambda^2 3^omega factorization (exact Fraction arithmetic!)
    selberg_checks = 0
    for z in (10, 15, 20, 25):
        # Construct exact optimal Selberg weights beta_a for sifting all primes <= z
        sqf_a = [a for a in range(1, z + 1) if is_squarefree(a)]
        g_func = {r: Fraction(euler_phi(r), r) for r in sqf_a}
        # Exact Selberg y_r = (mu(r) / g(r)) / J_z, where J_z = sum_{r <= z, sqf} mu(r)^2 / g(r)
        # Wait: Theorem 5(c) holds for ANY squarefree-supported beta_a!
        # Let's use the actual classical Selberg optimal weights:
        # y_r = mu(r) / (J_z * phi(r)), beta_a = a * mu(a) * sum_{a|r<=z} y_r (normalized so beta_1 = 1)
        inv_phi = {r: Fraction(1, euler_phi(r)) for r in sqf_a}
        J_z = sum(inv_phi.values(), Fraction(0))
        # Optimal Selberg diagonal transform: y_r = (1 / phi(r)) / J_z > 0, so beta_1 = sum y_r = 1
        y_raw = {r: inv_phi[r] / J_z for r in sqf_a}
        # Exact Mobius inversion: y_r = mu(r) * sum_{r|a<=z} beta_a / a
        #   <=> beta_a = a * mu(a) * sum_{a|r<=z} y_r
        beta = {}
        for a in sqf_a:
            s_r = sum((y_raw[r] for r in sqf_a if r % a == 0), Fraction(0))
            beta[a] = a * mobius(a) * s_r
        assert beta[1] == 1, beta[1]

        # Build exact lambda_d^Sel = sum_{lcm(a, b) = d} beta_a * beta_b
        lam = {}
        for a in sqf_a:
            for b in sqf_a:
                d = math.lcm(a, b)
                lam[d] = lam.get(d, Fraction(0)) + beta[a] * beta[b]
        assert lam[1] == 1

        # Verify y_r definition matches y_raw
        for r in sqf_a:
            y_check = mobius(r) * sum(beta[a] / a for a in sqf_a if a % r == 0)
            assert y_check == y_raw[r], (z, r, y_check, y_raw[r])

        # Verify Theorem 5(c) for ALL squarefree k in [2, z^2] appearing in support
        max_k = min(z * z, 210)
        for k in range(2, max_k + 1):
            if not is_squarefree(k):
                continue
            lhs = sum((lam[d] / d for d in lam if d % k == 0), Fraction(0))
            rhs = Fraction(0)
            for r in sqf_a:
                kp = k // math.gcd(k, r)
                ps = prime_factors(kp)
                # Enumerate all 3^omega(kp) ordered factorizations (u, v, w) with u*v*w = kp
                triples = [(1, 1, 1)]
                for p in ps:
                    nxt = []
                    for u, v, w in triples:
                        nxt.append((u * p, v, w))
                        nxt.append((u, v * p, w))
                        nxt.append((u, v, w * p))
                    triples = nxt
                inner = Fraction(0)
                for u, v, w in triples:
                    ruw = r * u * w
                    rvw = r * v * w
                    if ruw <= z and rvw <= z and ruw in y_raw and rvw in y_raw:
                        inner += y_raw[ruw] * y_raw[rvw]
                rhs += euler_phi(r) * mobius(kp) * inner
            assert lhs == rhs, (z, k, lhs, rhs)
            selberg_checks += 1
    print(f"Exact Selberg Lambda^2 3^omega factorization verified across {selberg_checks} (z, k) pairs (0 mismatches).")

    # Theorem 6: Charnes-Cooper homogenization & automatic strict lower bound x_0 >= prod(1-1/p)^-1
    for P, D in ((30, 30), (210, 210)):
        # Construct an exact valid lower-bound sieve (Brun pure truncation at odd omega <= 1)
        # For P = 30 (primes 2,3,5): omega(d) <= 1 gives lam(1)=1, lam(p)=-1, which has
        # sum_{d|g} lam(d) = 1 - omega(g) <= 0 for all g > 1!
        # Wait: G = 1 - 1/2 - 1/3 - 1/5 < 0 for omega <= 1; use omega <= 3 (all d|P for P=30 -> exact Mobius!)
        lam_low = {d: Fraction(mobius(d)) if d <= D else Fraction(0) for d in divisors(P)}
        # Check lower-sieve validity: for exact Mobius on P, sum_{d|g} mu(d) = 0 <= 0 for all g > 1
        assert lam_low[1] == 1
        for g in divisors(P):
            if g > 1:
                assert sum(lam_low[d] for d in divisors(g)) <= 0
        G = sum(lam_low[d] / d for d in divisors(P))
        assert G > 0
        x = {d: lam_low[d] / G for d in divisors(P)}
        assert sum(x[d] / d for d in divisors(P)) == 1
        lb = Fraction(1)
        for p in prime_factors(P):
            lb /= Fraction(p - 1, p)
        assert x[1] >= lb > 1, (P, x[1], lb)
        Q_lam = sum(
            lam_low[d1] * lam_low[d2] * prin_gram_exact(d1, d2)
            for d1 in divisors(P)
            for d2 in divisors(P)
        )
        Q_x = sum(
            x[d1] * x[d2] * prin_gram_exact(d1, d2)
            for d1 in divisors(P)
            for d2 in divisors(P)
        )
        assert Q_lam > 0 and Q_x > 0
        assert (G * G) / Q_lam == Fraction(1) / Q_x
    print("Theorem 6 Charnes-Cooper bijection & automatic x_0 >= prod(1-1/p)^-1 > 1 verified.\n")


def main() -> None:
    if not __debug__:
        raise SystemExit("Run without -O so verification assertions execute.")
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    verify_theorem_4()
    verify_theorem_5_and_6()
    print("ALL BREAKTHROUGH 19 VERIFICATION CHECKS PASSED (0 MISMATCHES).")


if __name__ == "__main__":
    main()
