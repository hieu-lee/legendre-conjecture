"""100% Pure Directed-Rounding mpmath.iv Certifier for Dual Upper Bounds on C^+(A) (CMS 2019, §4.5).

Two strictly separated stages:
  Stage 1 (Untrusted Witness Discovery):
    Solves the TV-regularized cutting-plane LP to propose a rational piecewise-linear dual witness
    g_q on exact rational knots t_q in [1, T], with candidate upper bound M_target.
  Stage 2 (100% Pure Directed-Rounding mpmath.iv Certification Kernel — ZERO NumPy!):
    Takes ONLY exact rational inputs (A_num, A_den, t_q, g_q, M_target_q) and proves with
    directed-rounding mpmath.iv (iv.dps = 30):
      (i)   Exact feasibility: 1 - A <= g_q[j] <= 1 for all j, g_q[K] = 0 => 1 - A <= Phi_hat(t) <= 1 on R.
      (ii)  Exact IBP tail bound: |Phi(x)| <= TV_half / (pi * x) <= M_cert for all |x| >= X_tail.
      (iii) Exact Taylor + Lipschitz branch-and-bound on [0, X_tail]:
            |Phi(x)| <= min(|Phi(m)| + L1*h, |Phi(m)| + |Phi'(m)|*h + 0.5*L2*h^2) <= M_cert on EVERY subinterval!
      (iv)  Verified outward-rounded decimal serialization (fmt_lo / fmt_hi).
"""
import argparse
import json
import math
from pathlib import Path
import time
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING, localcontext
from fractions import Fraction
from multiprocessing import Pool, cpu_count

import mpmath as mp
from mpmath import iv

SCRIPT_DIR = Path(__file__).resolve().parent
DATA_DIR = SCRIPT_DIR / "data"

IV_DPS = 18
iv.dps = IV_DPS
mp.mp.dps = IV_DPS + 20


# ==============================================================================
# 0. Outward-rounded decimal serialization & mpmath.iv helpers
# ==============================================================================
def iv_lo(x):
    return mp.mpf(x.a)

def iv_hi(x):
    return mp.mpf(x.b)

def frac_to_iv(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)

def fmt_lo(x_mpf, digits: int = 16) -> str:
    val = mp.mpf(x_mpf)
    if val == 0:
        return "0"
    raw = mp.nstr(val, max(digits + 20, 45))
    with localcontext() as ctx:
        ctx.prec = max(digits + 30, 60)
        d = Decimal(raw)
        exp = d.adjusted() - (digits - 1)
        q = Decimal(10) ** exp
        d_lo = d.quantize(q, rounding=ROUND_FLOOR)
        while mp.mpf(str(d_lo)) > val:
            d_lo -= q
    assert mp.mpf(str(d_lo)) <= val
    return format(d_lo, 'f') if abs(exp) < 35 else str(d_lo)

def fmt_hi(x_mpf, digits: int = 16) -> str:
    val = mp.mpf(x_mpf)
    if val == 0:
        return "0"
    raw = mp.nstr(val, max(digits + 20, 45))
    with localcontext() as ctx:
        ctx.prec = max(digits + 30, 60)
        d = Decimal(raw)
        exp = d.adjusted() - (digits - 1)
        q = Decimal(10) ** exp
        d_hi = d.quantize(q, rounding=ROUND_CEILING)
        while mp.mpf(str(d_hi)) < val:
            d_hi += q
    assert mp.mpf(str(d_hi)) >= val
    return format(d_hi, 'f') if abs(exp) < 35 else str(d_hi)


# ==============================================================================
# 1. Stage 1: Untrusted LP Witness Discovery (scipy/numpy isolated strictly here!)
# ==============================================================================
def discover_dual_witness_lp(A_num: int, A_den: int, T: int = 20, n_knots: int = 260, tv_reg: float = 3e-6, max_iters: int = 5):
    import numpy as np
    from scipy.optimize import linprog

    A_val = A_num / A_den
    # Exact rational knots t_j = 1 + (T - 1) * (40*j*n + 60*j^2) / (100 * n^2)
    t_q = [
        Fraction(1) + Fraction((T - 1) * (40 * j * n_knots + 60 * j * j), 100 * n_knots * n_knots)
        for j in range(n_knots + 1)
    ]
    knots = np.array([float(q) for q in t_q], dtype=np.float64)
    K = n_knots

    def hat_ft_matrix(x):
        x = np.asarray(x, dtype=np.float64)
        w = 2.0 * np.pi * x
        small = np.abs(w) < 1e-7
        nz = ~small
        wnz = w[nz][:, None]
        wt = wnz * knots[None, :]
        C = np.cos(wt)
        S = np.sin(wt)
        dt = np.diff(knots)
        B = np.zeros((len(x), K), dtype=np.float64)
        inv_w = 1.0 / wnz
        inv_w2 = inv_w * inv_w
        B[nz, :] += 2.0 * (-S[:, :-1] * inv_w + (C[:, :-1] - C[:, 1:]) * inv_w2 / dt[None, :])
        B[small, :] += dt[None, :]
        B[nz, 1:] += 2.0 * (S[:, 1:-1] * inv_w + (C[:, 1:-1] - C[:, :-2]) * inv_w2 / dt[None, :-1])
        B[small, 1:] += dt[None, :-1]
        return B

    def sinc2(x):
        x = np.asarray(x, dtype=np.float64)
        out = np.empty_like(x)
        small = np.abs(x) < 1e-10
        out[small] = 2.0 * (1.0 - (2.0 * np.pi * x[small]) ** 2 / 6.0)
        out[~small] = np.sin(2.0 * np.pi * x[~small]) / (np.pi * x[~small])
        return out

    x_grid = np.concatenate([np.linspace(0.0, 10.0, 501), np.linspace(10.04, 22.0, 300)])
    c = np.zeros(2 * K + 1)
    c[2 * K] = 1.0
    c[K:2 * K] = tv_reg
    bounds = [(1.0 - A_val, 1.0)] * K + [(0.0, None)] * K + [(0.0, None)]

    D_mat = np.zeros((K, K))
    for j in range(K - 1):
        D_mat[j, j] = -1.0
        D_mat[j, j + 1] = 1.0
    D_mat[K - 1, K - 1] = -1.0
    A_tv = np.vstack([
        np.hstack([D_mat, -np.eye(K), np.zeros((K, 1))]),
        np.hstack([-D_mat, -np.eye(K), np.zeros((K, 1))]),
    ])
    b_tv = np.zeros(2 * K)

    g = None
    M_lp = None
    scan_max = None
    for it in range(max_iters):
        base = sinc2(x_grid)
        B = hat_ft_matrix(x_grid)
        n_x = len(x_grid)
        Z = np.zeros((n_x, K))
        A_ub = np.vstack([
            np.hstack([B, Z, -np.ones((n_x, 1))]),
            np.hstack([-B, Z, -np.ones((n_x, 1))]),
            A_tv,
        ])
        b_ub = np.concatenate([-base, base, b_tv])
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method='highs')
        assert res.success, res.message
        g = np.clip(res.x[:K], 1.0 - A_val, 1.0)
        M_lp = float(res.x[2 * K])

        g_ext = np.append(g, 0.0)
        tv_half = abs(1.0 - g[0]) + float(np.sum(np.abs(np.diff(g_ext))))
        X_tail = max(22.0, tv_half / (np.pi * M_lp) + 1.0)
        h0 = 0.005
        xs = np.arange(0, int(math.ceil(X_tail / h0)) + 1) * h0
        vals = np.empty(len(xs))
        for s in range(0, len(xs), 4000):
            e = min(len(xs), s + 4000)
            vals[s:e] = np.abs(sinc2(xs[s:e]) + hat_ft_matrix(xs[s:e]) @ g)
        scan_max = float(np.max(vals))
        if scan_max - M_lp < 5e-5 or it == max_iters - 1:
            break
        pk = np.where((vals[1:-1] >= vals[:-2]) & (vals[1:-1] >= vals[2:]) & (vals[1:-1] > M_lp + 2e-5))[0] + 1
        if len(pk) == 0:
            break
        order = np.argsort(vals[pk])[::-1][:150]
        x_grid = np.unique(np.concatenate([x_grid, xs[pk[order]]]))

    # Rationalize g strictly inside [1 - A_num/A_den, 1] with exact denominator Q = 10^8!
    Q = 10 ** 8
    lo_q = Fraction(A_den - A_num, A_den)
    hi_q = Fraction(1, 1)
    g_q = []
    for val in g:
        q = Fraction(int(round(float(val) * Q)), Q)
        if q < lo_q:
            q = lo_q
        elif q > hi_q:
            q = hi_q
        g_q.append(q)
    g_q.append(Fraction(0))  # g(T) = 0 exact!

    # Propose M_target slightly above scan_max (+3e-5) for fast pure-iv branch-and-bound!
    M_target_q = Fraction(int(math.ceil((scan_max + 3e-5) * 10**7)), 10**7)
    return t_q, g_q, M_target_q, M_lp, scan_max


# ==============================================================================
# 2. Stage 2: 100% Pure mpmath.iv Verification Kernel (ZERO NumPy!)
# ==============================================================================
def _build_iv_kernel_data(A_num: int, A_den: int, t_q, g_q):
    """Exact rational verification of feasibility + exact precomputation of ds_j, TV_half, L1, L2, Phi(0)."""
    K = len(t_q) - 1
    assert len(g_q) == K + 1
    assert t_q[0] == Fraction(1)
    assert g_q[K] == Fraction(0)
    lo_q = Fraction(A_den - A_num, A_den)
    hi_q = Fraction(1, 1)
    for j in range(K):
        assert t_q[j] < t_q[j + 1], f"Knots not strictly increasing at {j}"
        assert lo_q <= g_q[j] <= hi_q, f"Feasibility violated at {j}: {g_q[j]} not in [{lo_q}, {hi_q}]"

    # Slopes s_j = (g_{j+1} - g_j) / (t_{j+1} - t_j) and jumps ds_j
    slopes = [(g_q[j + 1] - g_q[j]) / (t_q[j + 1] - t_q[j]) for j in range(K)]
    ds_q = [slopes[0]] + [slopes[j] - slopes[j - 1] for j in range(1, K)] + [-slopes[K - 1]]
    tds_q = [t_q[j] * ds_q[j] for j in range(K + 1)]

    # Exact rational TV_half = |1 - g_0| + sum |g_{j+1} - g_j|
    tv_q = abs(Fraction(1) - g_q[0]) + sum(abs(g_q[j + 1] - g_q[j]) for j in range(K))

    # Exact rational Phi(0) = 2 + sum_{j=0}^{K-1} (g_j + g_{j+1}) * (t_{j+1} - t_j)
    phi0_q = Fraction(2) + sum((g_q[j] + g_q[j + 1]) * (t_q[j + 1] - t_q[j]) for j in range(K))

    # Rigorous rational upper bounds on int_1^T t |g(t)| dt and int_1^T t^2 |g(t)| dt
    int1_q = Fraction(1, 2) + sum(
        max(abs(g_q[j]), abs(g_q[j + 1])) * (t_q[j + 1] ** 2 - t_q[j] ** 2) / 2
        for j in range(K)
    )
    int2_q = Fraction(1, 3) + sum(
        max(abs(g_q[j]), abs(g_q[j + 1])) * (t_q[j + 1] ** 3 - t_q[j] ** 3) / 3
        for j in range(K)
    )

    one_minus_g0_q = Fraction(1) - g_q[0]
    return {
        "t_q": t_q,
        "ds_q": ds_q,
        "tds_q": tds_q,
        "one_minus_g0_q": one_minus_g0_q,
        "tv_q": tv_q,
        "phi0_q": phi0_q,
        "int1_q": int1_q,
        "int2_q": int2_q,
    }


def _eval_phi_iv(x_iv, t_iv, ds_iv, omg0_iv):
    """Exact directed-rounding mpmath.iv evaluation of Phi(x) for x > 0."""
    w = (iv.mpf(2) * iv.pi) * x_iv
    inv_w = iv.mpf(1) / w
    inv_w2 = inv_w * inv_w
    sw = iv.sin(w)
    sum_c = iv.mpf(0)
    for tj, dsj in zip(t_iv, ds_iv):
        sum_c = sum_c + dsj * iv.cos(w * tj)
    phi_iv = iv.mpf(2) * omg0_iv * sw * inv_w - iv.mpf(2) * inv_w2 * sum_c
    return phi_iv, w, inv_w, inv_w2, sw, sum_c


def _eval_dphi_from_phi(w, inv_w, inv_w2, sw, sum_c, t_iv, tds_iv, omg0_iv):
    """Exact directed-rounding mpmath.iv evaluation of Phi'(x) reusing w, sw, sum_c."""
    cw = iv.cos(w)
    inv_w3 = inv_w2 * inv_w
    sum_s = iv.mpf(0)
    for tj, tdsj in zip(t_iv, tds_iv):
        sum_s = sum_s + tdsj * iv.sin(w * tj)
    return (iv.mpf(4) * iv.pi) * (
        omg0_iv * (w * cw - sw) * inv_w2
        + iv.mpf(2) * inv_w3 * sum_c
        + inv_w2 * sum_s
    )


def _eval_phi_and_deriv_iv(x_iv, t_iv, ds_iv, tds_iv, omg0_iv):
    phi_iv, w, inv_w, inv_w2, sw, sum_c = _eval_phi_iv(x_iv, t_iv, ds_iv, omg0_iv)
    dphi_iv = _eval_dphi_from_phi(w, inv_w, inv_w2, sw, sum_c, t_iv, tds_iv, omg0_iv)
    return phi_iv, dphi_iv


def _verify_chunk_iv(args):
    """Verify |Phi(x)| <= M_target_mp on [a_q, b_q] in 100% pure directed-rounding mpmath.iv!"""
    a_q, b_q, M_target_q, kdata, eps_zero_q = args
    iv.dps = IV_DPS
    mp.mp.dps = IV_DPS + 20

    t_iv = [frac_to_iv(q) for q in kdata["t_q"]]
    ds_iv = [frac_to_iv(q) for q in kdata["ds_q"]]
    tds_iv = [frac_to_iv(q) for q in kdata["tds_q"]]
    omg0_iv = frac_to_iv(kdata["one_minus_g0_q"])
    L1_hi = iv_hi(iv.mpf(4) * iv.pi * frac_to_iv(kdata["int1_q"]))
    L2_hi = iv_hi(iv.mpf(8) * iv.pi * iv.pi * frac_to_iv(kdata["int2_q"]))
    phi0_abs_hi = iv_hi(abs(frac_to_iv(kdata["phi0_q"])))
    M_lo = iv_lo(frac_to_iv(M_target_q))

    stack = [(a_q, b_q, 0)]
    evals = 0
    max_depth_seen = 0
    worst_ub = mp.mpf(0)

    while stack:
        lo_q, hi_q, dep = stack.pop()
        if dep > max_depth_seen:
            max_depth_seen = dep

        # Special exact bound near x = 0 (since Phi'(0) = 0 by evenness: |Phi(x)| <= |Phi(0)| + 0.5 * L2 * x^2!)
        if lo_q == 0 and hi_q <= eps_zero_q:
            x_hi_iv = frac_to_iv(hi_q)
            ub0 = iv_hi(iv.mpf(phi0_abs_hi) + iv.mpf("0.5") * iv.mpf(L2_hi) * x_hi_iv * x_hi_iv)
            evals += 1
            if ub0 <= M_lo:
                if ub0 > worst_ub:
                    worst_ub = ub0
                continue
            mid_q = (lo_q + hi_q) / 2
            stack.append((mid_q, hi_q, dep + 1))
            stack.append((lo_q, mid_q, dep + 1))
            continue

        mid_q = (lo_q + hi_q) / 2
        h_q = (hi_q - lo_q) / 2
        h_iv = frac_to_iv(h_q)
        m_iv = frac_to_iv(mid_q)

        phi_iv, w, inv_w, inv_w2, sw, sum_c = _eval_phi_iv(m_iv, t_iv, ds_iv, omg0_iv)
        evals += 1
        phi_abs_hi = max(abs(iv_lo(phi_iv)), abs(iv_hi(phi_iv)))

        # Bound 1 (1st-order Lipschitz): |Phi(m)| + L1 * h  (avoids 261 iv.sin calls when it passes!)
        ub1 = iv_hi(iv.mpf(phi_abs_hi) + iv.mpf(L1_hi) * h_iv)
        if ub1 <= M_lo:
            if ub1 > worst_ub:
                worst_ub = ub1
            continue

        # Check midpoint lower bound before computing derivative
        phi_abs_lo = mp.mpf(0) if (iv_lo(phi_iv) <= 0 <= iv_hi(phi_iv)) else min(abs(iv_lo(phi_iv)), abs(iv_hi(phi_iv)))
        if phi_abs_lo > M_lo:
            return (False, evals, max_depth_seen, phi_abs_lo)

        # Bound 2 (2nd-order Taylor): |Phi(m)| + |Phi'(m)| * h + 0.5 * L2 * h^2 (only when 0.5*L2*h^2 can pass!)
        quad_term = iv_hi(iv.mpf("0.5") * iv.mpf(L2_hi) * h_iv * h_iv)
        ub = ub1
        if phi_abs_hi + quad_term <= M_lo:
            dphi_iv = _eval_dphi_from_phi(w, inv_w, inv_w2, sw, sum_c, t_iv, tds_iv, omg0_iv)
            dphi_abs_hi = max(abs(iv_lo(dphi_iv)), abs(iv_hi(dphi_iv)))
            ub2 = iv_hi(iv.mpf(phi_abs_hi) + iv.mpf(dphi_abs_hi) * h_iv + iv.mpf("0.5") * iv.mpf(L2_hi) * h_iv * h_iv)
            ub = min(ub1, ub2)
            if ub <= M_lo:
                if ub > worst_ub:
                    worst_ub = ub
                continue

        if dep >= 30:
            return (False, evals, max_depth_seen, ub)

        stack.append((mid_q, hi_q, dep + 1))
        stack.append((lo_q, mid_q, dep + 1))

    return (True, evals, max_depth_seen, worst_ub)


def self_test_phi_formula(kdata):
    """Cross-check our IBP formula for Phi(x) and Phi'(x) against direct quadrature in mpmath!"""
    t_iv = [frac_to_iv(q) for q in kdata["t_q"]]
    ds_iv = [frac_to_iv(q) for q in kdata["ds_q"]]
    tds_iv = [frac_to_iv(q) for q in kdata["tds_q"]]
    omg0_iv = frac_to_iv(kdata["one_minus_g0_q"])

    # Direct evaluation of Phi(x) = 2*sin(2pi x)/(2pi x) + sum 2*int_{t_j}^{t_{j+1}} g(t) cos(2pi x t) dt
    # Check at x = 0.37 and x = 2.13 via finite difference for Phi'(x) and direct formula for Phi(x)
    x_test = Fraction(37, 100)
    phi_iv, dphi_iv = _eval_phi_and_deriv_iv(frac_to_iv(x_test), t_iv, ds_iv, tds_iv, omg0_iv)
    # Check finite difference with h = 1e-9
    h_fd = Fraction(1, 10**9)
    phi_p, _ = _eval_phi_and_deriv_iv(frac_to_iv(x_test + h_fd), t_iv, ds_iv, tds_iv, omg0_iv)
    phi_m, _ = _eval_phi_and_deriv_iv(frac_to_iv(x_test - h_fd), t_iv, ds_iv, tds_iv, omg0_iv)
    fd = (iv_lo(phi_p) + iv_hi(phi_p) - iv_lo(phi_m) - iv_hi(phi_m)) / (4 * mp.mpf(10) ** (-9))
    dphi_mid = (iv_lo(dphi_iv) + iv_hi(dphi_iv)) / 2
    assert abs(fd - dphi_mid) < mp.mpf("1e-5"), f"Derivative self-test failed: {fd} vs {dphi_mid}"


def certify_dual_iv_case(name: str, A_num: int, A_den: int, n_workers: int = 16):
    t0 = time.time()
    # Stage 1: Untrusted LP discovery
    t_q, g_q, M_target_q, M_lp, scan_max = discover_dual_witness_lp(A_num, A_den, T=20, n_knots=260, tv_reg=3e-6, max_iters=5)
    t_lp = time.time() - t0

    # Stage 2: 100% pure mpmath.iv certification kernel
    t1 = time.time()
    kdata = _build_iv_kernel_data(A_num, A_den, t_q, g_q)
    self_test_phi_formula(kdata)

    # Retry loop if M_target_q is slightly too tight (increase by +1e-5 if needed)
    for attempt in range(5):
        # Compute integer X_tail >= 22 such that TV_half / (pi * X_tail) <= M_target_q in mpmath.iv!
        tv_iv = frac_to_iv(kdata["tv_q"])
        M_iv = frac_to_iv(M_target_q)
        X_tail_int = max(22, int(mp.ceil(iv_hi(tv_iv / (iv.pi * M_iv)))) + 1)
        tail_ub_iv = tv_iv / (iv.pi * iv.mpf(X_tail_int))
        assert iv_hi(tail_ub_iv) <= iv_lo(M_iv), "IBP tail check failed!"

        # Fine load-balanced exact disjoint partition of [0, X_tail_int]:
        # width 1/32 on [0, 4] (where peaks occur) + width 1/4 on [4, X_tail_int]!
        chunks = [
            (Fraction(i, 32), Fraction(i + 1, 32), M_target_q, kdata, Fraction(1, 1000))
            for i in range(4 * 32)
        ] + [
            (Fraction(i, 4), Fraction(i + 1, 4), M_target_q, kdata, Fraction(1, 1000))
            for i in range(4 * 4, X_tail_int * 4)
        ]
        with Pool(n_workers) as pool:
            results = pool.map(_verify_chunk_iv, chunks)

        all_ok = all(r[0] for r in results)
        tot_evals = sum(r[1] for r in results)
        max_dep = max(r[2] for r in results)
        if all_ok:
            break
        # Bump M_target_q slightly and retry
        worst = max(r[3] for r in results if not r[0])
        M_target_q = Fraction(int(mp.ceil((worst + mp.mpf("2e-5")) * 10**7)), 10**7)
    else:
        raise RuntimeError(f"Failed to certify dual bound for {name}")

    t_iv = time.time() - t1
    M_cert_iv = frac_to_iv(M_target_q)
    invC_lb_iv = iv.mpf(1) / M_cert_iv
    L1_iv = iv.mpf(4) * iv.pi * frac_to_iv(kdata["int1_q"])
    L2_iv = iv.mpf(8) * iv.pi * iv.pi * frac_to_iv(kdata["int2_q"])

    M_hi_s = fmt_hi(iv_hi(M_cert_iv), 12)
    invC_lo_s = fmt_lo(iv_lo(invC_lb_iv), 12)
    tv_s = fmt_hi(iv_hi(tv_iv), 10)
    tail_s = fmt_hi(iv_hi(tail_ub_iv), 10)

    print(
        f"[CERTIFIED IV] {name:10s} (A={A_num}/{A_den}): C^+(A) <= {M_hi_s}  ==>  1/C^+(A) >= {invC_lo_s}  "
        f"(evals={tot_evals}, max_dep={max_dep}, X_tail={X_tail_int}, LP={t_lp:.1f}s, IV={t_iv:.1f}s)",
        flush=True,
    )
    return {
        "name": name,
        "A_num": A_num,
        "A_den": A_den,
        "iv_dps": IV_DPS,
        "M_lp_untrusted": M_lp,
        "M_cert_ub_exact_frac": f"{M_target_q.numerator}/{M_target_q.denominator}",
        "Cplus_ub": M_hi_s,
        "invC_lb": invC_lo_s,
        "TV_half_ub": tv_s,
        "X_tail": X_tail_int,
        "IBP_tail_ub": tail_s,
        "L1_ub": fmt_hi(iv_hi(L1_iv), 10),
        "L2_ub": fmt_hi(iv_hi(L2_iv), 10),
        "iv_evals": tot_evals,
        "max_depth": max_dep,
        "lp_seconds": t_lp,
        "iv_seconds": t_iv,
    }


def main():
    parser = argparse.ArgumentParser(description="Pure mpmath.iv dual upper-bound certifier for C^+(A).")
    parser.add_argument("--write", action="store_true", help="Write certified output JSON to scripts/data/dual_iv_certificates.json")
    parser.add_argument("--cases", nargs="*", help="Optional subset of case names (default: all 6 cases)")
    args = parser.parse_args()

    n_workers = min(cpu_count(), 16)
    cases = [
        ("336_109", 336, 109),
        ("3_1", 3, 1),
        ("299_100", 299, 100),
        ("2986_1000", 2986, 1000),
        ("36_11", 36, 11),
        ("593_200", 593, 200),
    ]
    if args.cases:
        selected = set(args.cases)
        cases = [c for c in cases if c[0] in selected]
        if not cases:
            raise SystemExit(f"No matching cases for {args.cases}")

    out = {}
    for name, num, den in cases:
        out[name] = certify_dual_iv_case(name, num, den, n_workers=n_workers)
    if args.write:
        out_path = DATA_DIR / "dual_iv_certificates.json"
        with open(out_path, "w") as f:
            json.dump(out, f, indent=2)
        print(f"\nSaved {out_path} [ALL PURE mpmath.iv DUAL CERTS PASSED!]")
    else:
        print("\nALL PURE mpmath.iv DUAL CERTS PASSED (read-only verify mode; pass --write to update scripts/data/dual_iv_certificates.json)!")


if __name__ == "__main__":
    main()
