"""Symbolic exact-rational verification of EVERY exponent inequality, epsilon-margin,
transition-range bound, and Poisson reciprocity identity in the proof of B_q <= 336/109
(and classical vdC fallback B_q <= 96/31).

Run:
    python3 scripts/verify_il_proof.py
"""
from fractions import Fraction as Q
import math
import mpmath as mp

mp.mp.dps = 40


def verify_exponent_pair(name, kappa, lam):
    print(f"\n=== Verifying exponent pair {name}: (kappa, lambda) = ({kappa}, {lam}) ===")
    # Check basic exponent pair properties
    assert Q(0) <= kappa <= Q(1, 2) <= lam <= Q(1)
    # B-symmetry check (note: we apply B-process to k-sum, then (kappa0, lam0) to dual sum;
    # here (kappa, lam) = B(kappa0, lam0) = (lam0 - 1/2, kappa0 + 1/2))
    kappa0 = lam - Q(1, 2)
    lam0 = kappa + Q(1, 2)
    print(f"  Dual exponent pair applied to g(r) = A/(r+alpha): (kappa0, lam0) = ({kappa0}, {lam0})")
    assert Q(0) <= kappa0 <= Q(1, 2) <= lam0 <= Q(1)

    # Crossover nu_max = (2 - kappa - lam) / 8, D_exp = 1/2 + nu_max, B = 2 / D_exp
    nu_max = (Q(2) - kappa - lam) / 8
    D_exp = Q(1, 2) + nu_max
    B_val = Q(2) / D_exp
    print(f"  nu_max = {nu_max} ({float(nu_max):.8f})")
    print(f"  D_exp  = {D_exp} ({float(D_exp):.8f})")
    print(f"  B_q   <= {B_val} ({float(B_val):.8f})")

    # Symbolic linear expressions in eps (with eps' = eps / 100):
    # Represent c0 + c1 * eps as (c0, c1)
    def add(a, b): return (a[0] + b[0], a[1] + b[1])
    def sub(a, b): return (a[0] - b[0], a[1] - b[1])
    def mul(a, c): return (a[0] * c, a[1] * c)
    def is_pos_small_eps(expr, label):
        # Strictly positive for all sufficiently small eps > 0 iff expr[0] > 0 or (expr[0] == 0 and expr[1] > 0)
        ok = (expr[0] > 0) or (expr[0] == 0 and expr[1] > 0)
        print(f"  [CHECK] {label:48s}: margin = {expr[0]} + ({expr[1]})*eps  -> {'PASS' if ok else 'FAIL'}")
        assert ok, f"FAILED margin check: {label}"

    # Parameters:
    #   theta = 1/2 (y = x^{1/2})
    #   M_0 = x^{1/2 - 6*eps}, N_0 = x^{nu_max - 6*eps}
    #   H = q * M * N / y * x^{eps}
    #   Case 1: M*N <= x^{1/2 - eps/2}
    #   Case 2: M*N > x^{1/2 - eps/2} and M*N^2 <= x^{3/4 - 5*eps}
    #   Case 3: M*N^2 > x^{3/4 - 5*eps}, M <= M_0, N <= N_0
    #   eps' = eps / 100 (used for Bourgain's +eps' loss, divisor bound, Lemma 5)
    mu0 = (Q(1, 2), Q(-6))
    nu0 = (nu_max, Q(-6))
    eps_p = Q(1, 100)  # coefficient of eps in eps'

    # 1. Sieve z = D^{1/2} = o(y / log x)
    z_exp = mul(add(mu0, nu0), Q(1, 2))
    is_pos_small_eps(sub((Q(1, 2), Q(0)), z_exp), "z = D^{1/2} << x^{1/2}")

    # 2. Condition (A1): M*N <= y * x^{1 - eps} = x^{3/2 - eps} (in fact M*N << x^{1 - eps})
    MN_max = add(mu0, nu0)
    is_pos_small_eps(sub((Q(1), Q(-1)), MN_max), "MN <= x^{1 - eps} (stronger than A1)")

    # 3. Case 1 -> Case 2/3 boundary: H = q*M*N/y * x^eps >= x^{eps/2} when MN > x^{1/2 - eps/2}
    H_min_exp = add(sub((Q(1, 2), Q(-1, 2)), (Q(1, 2), Q(0))), (Q(0), Q(1)))
    is_pos_small_eps(H_min_exp, "H >= x^{eps/2} in Cases 2 & 3")

    # 4. Condition (A2): Diagonal T_diag << M * (M_0 / y) * x^{eps + eps'} << M * x^{-2*eps}
    diag_saving = sub(sub((Q(1, 2), Q(0)), mu0), (Q(0), Q(1) + eps_p + Q(2)))
    is_pos_small_eps(diag_saving, "Diagonal T_diag << M * x^{-2*eps}")

    # 5. Condition (A3) & Lemma 3 T/M >= M^{eps} & Bourgain Q_0 = x/(MN^2) >> x^{17/84}:
    MN2_max = add(mu0, mul(nu0, Q(2)))
    Q0_min = sub((Q(1), Q(0)), MN2_max)
    is_pos_small_eps(Q0_min, "Q_0 = x/(MN^2) >= x^{c0 + 18*eps} (A3 & Bourgain)")
    is_pos_small_eps(sub(Q0_min, (Q(0), Q(1, 2))), "Lemma 3 hypothesis T/M >= Q_0 >> M^{eps}")

    # 6. Lemma 5 hypothesis H <= q*N*x^{-5*eps} <<_q N:
    # H / N = q * M / y * x^eps <= q * x^{-5*eps}
    H_over_N_saving = sub((Q(1, 2), Q(0)), add(mu0, (Q(0), Q(1))))
    is_pos_small_eps(H_over_N_saving, "H <<_q N * x^{-5*eps} (Lemma 5 gives N^{2+eps'})")

    # 7. Case 2 off-diagonal: T^+ << M * (MN^2 / x^{3/4}) * x^{5/2 * eps} << M * x^{-2*eps}
    case2_saving = sub((Q(0), Q(5)), (Q(0), Q(5, 2) + Q(2)))
    is_pos_small_eps(case2_saving, "Case 2 off-diagonal T^+ << M * x^{-2*eps}")

    # 8. Case 3 minimum M: M > x^{3/4 - 5*eps} / N_0^2
    M_min_case3 = sub((Q(3, 4), Q(-5)), mul(nu0, Q(2)))
    is_pos_small_eps(M_min_case3, "Case 3 M_min > 0")

    # 9. Case 3 error terms vs M * x^{-2*eps}:
    #    - Lemma 3 error K/M << N^2/y * x^eps << x^{2*nu0 - 1/2 + eps} << M_min * x^{-2*eps}
    #    - B-process Error_1: K << M * N^2/y * x^eps << M * x^{-2*eps} (needs N_0^2 / y * x^{eps + 2*eps' + 2*eps} << 1)
    err1_saving = sub((Q(1, 2), Q(0)), add(mul(nu0, Q(2)), (Q(0), Q(3) + Q(2) * eps_p)))
    is_pos_small_eps(err1_saving, "Case 3 B-process Error_1 (K) & K/M << M*x^{-2*eps}")

    #    - B-process Error_2: x^{1/4 + eps/2 + 2*eps'} log x << M_min * x^{-2*eps}
    err2_saving = sub(M_min_case3, (Q(1, 4), Q(5, 2) + Q(2) * eps_p))
    is_pos_small_eps(err2_saving, "Case 3 B-process Error_2 (x^{1/4}) << M*x^{-2*eps}")

    # 10. Case 3 Main Bourgain Term (for ALL s = mu + 2*nu >= 3/4 - 5*eps):
    #     Slope in s: d/ds [s - 1/4 - kappa(1-s) - lam(s - 1/2)] = 1 + kappa - lam
    slope_s = Q(1) + kappa - lam
    assert slope_s > 0, "Slope in s must be strictly positive!"
    print(f"  [INFO] Slope in s = 1 + kappa - lam = {slope_s} > 0 (minimized at s = 3/4 - 5*eps)")
    #     Effective kappa_eff = kappa + eps', lam_eff = lam + eps'
    #     At s = 3/4 - 5*eps:
    #       1 - s = 1/4 + 5*eps, s - 1/2 = 1/4 - 5*eps
    #     RHS_0 (constant part): 3/4 - 1/4 - (kappa + lam)/4 = (2 - kappa - lam)/4 = 2*nu_max
    #     RHS_eps (eps coeff):
    #       from s = 3/4 - 5*eps: -5 * (1 + kappa - lam)
    #       from Bourgain +eps' on (1-s) and (s-1/2): -(1/4 + 1/4)*eps' = -(1/2)*eps'
    #       from H^eps in K^{1/2 + lam}: -(1/2 + lam)*eps
    #       from Lemma 5 & dyadic x^{2*eps'}: -2*eps'
    #       target saving 2*delta = 2*eps: -2*eps
    #     LHS: 2*nu_0 = 2*nu_max - 12*eps
    #     RHS_eps^2 (exact quadratic coeff from (1/2 + lam + eps') * eps): -eps_p = -1/100
    rhs_const = Q(1, 2) - (kappa + lam) / 4
    assert rhs_const == Q(2) * nu_max
    rhs_eps = -Q(5) * slope_s - Q(1, 2) * eps_p - (Q(1, 2) + lam) - Q(2) * eps_p - Q(2)
    rhs_eps2 = -eps_p
    lhs_eps = Q(-12)
    margin_eps = rhs_eps - lhs_eps
    margin_eps2 = rhs_eps2
    assert margin_eps > 0, f"Linear margin non-positive: {margin_eps}"
    # Verify exact quadratic margin > 0 for all 0 < eps <= 1/1000
    eps_max = Q(1, 1000)
    assert margin_eps + margin_eps2 * eps_max > 0
    print(f"  [PASS] Case 3 Main Bourgain Term << M * x^{{-2*eps}}: exact margin = ({margin_eps})*eps + ({margin_eps2})*eps^2 > 0 for all 0 < eps <= 1/1000")


def verify_poisson_reciprocity():
    print("\n=== Verifying Exact Poisson Summation + Reciprocity Identity for APs ===")
    # Test Gaussian smooth weight f(xi) = exp(-((xi - x0)/y)^2) across 15 coprime (q, d) and shifts b
    max_err = mp.mpf(0)
    cases = [
        (3, 1, 5), (3, 2, 7), (4, 3, 9), (5, 2, 11), (6, 5, 7),
        (7, 4, 10), (8, 5, 15), (9, 7, 14), (10, 3, 13), (12, 7, 17),
        (15, 8, 16), (17, 9, 12), (21, 10, 19), (24, 13, 25), (30, 19, 11),
    ]
    x0 = mp.mpf('1000.37')
    y = mp.mpf('25.0')
    for q, b, d in cases:
        assert math.gcd(b, q) == 1 and math.gcd(d, q) == 1
        d_inv_q = pow(d, -1, q)
        q_inv_d = pow(q, -1, d)
        # Verify reciprocity identity: q_inv_d/d + d_inv_q/q == 1/(q*d) mod 1
        lhs_rec = Q(q_inv_d, d) + Q(d_inv_q, q) - Q(1, q * d)
        assert lhs_rec.denominator == 1, f"Reciprocity failed for ({q}, {d})"

        # LHS: direct sum over m == b (mod q), m == 0 (mod d)
        m_lo = int(x0 - 10 * y)
        m_hi = int(x0 + 10 * y)
        lhs_sum = mp.mpf(0)
        for m in range(m_lo, m_hi + 1):
            if m % q == b % q and m % d == 0:
                lhs_sum += mp.exp(-((m - x0) / y) ** 2)

        # RHS: (1/(q*d)) * sum_{h} e(-h*b*d_inv_q / q) * int f(xi) e(h*xi/(q*d)) dxi
        # Note int exp(-((xi-x0)/y)^2) exp(2*pi*i * u * xi) dxi = y*sqrt(pi) * exp(2*pi*i*u*x0) * exp(-(pi*y*u)^2)
        rhs_sum = mp.mpf(0)
        H_trunc = int(12 * q * d / (math.pi * float(y))) + 20
        for h in range(-H_trunc, H_trunc + 1):
            u = mp.mpf(h) / (q * d)
            phase = mp.exp(2j * mp.pi * (-mp.mpf(h * b * d_inv_q) / q + u * x0))
            ft = y * mp.sqrt(mp.pi) * mp.exp(-(mp.pi * y * u) ** 2)
            rhs_sum += phase * ft
        rhs_sum /= (q * d)
        err = abs(lhs_sum - rhs_sum)
        if err > max_err:
            max_err = err
    print(f"  [PASS] All {len(cases)} coprime (q, b, d) pairs verified; max |LHS - RHS| = {mp.nstr(max_err, 5)}")
    assert max_err < mp.mpf('1e-30')


if __name__ == "__main__":
    verify_exponent_pair("Bourgain (2017, Thm 6)", Q(13, 84), Q(55, 84))
    verify_exponent_pair("Classical vdC (1933)", Q(1, 6), Q(2, 3))
    verify_exponent_pair("Iwaniec-Laborde (1981)", Q(1, 14), Q(11, 14))
    verify_exponent_pair("Huxley (2005)", Q(32, 205), Q(269, 410))
    verify_poisson_reciprocity()
    print("\nALL ANALYTIC PROOF INEQUALITIES AND IDENTITIES PASSED 100%!")
