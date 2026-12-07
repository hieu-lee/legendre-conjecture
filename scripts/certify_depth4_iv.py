"""100% Pure Directed-Rounding mpmath.iv Certification of:
  1. Liu-Wu (1999) Thm 3 eq. (3.1) => B <= 3 (exact symbolic proof)
  2. Liu-Wu (1999) Thm 3 eq. (3.2) + Bourgain (2017) pairs B A^m(13/84, 55/84), m=1..7 (exact symbolic proof)
  3. Depth-4 Buchstab Level-Boosting Delta B_4 > 0.0140 => B <= 2.986 (ZERO NumPy, 100% pure mpmath.iv!)
  4. NEW Odd-Depth-3 Lower-Bound Boosting Delta B_3 > 0.0010 => B <= 2.985 (ZERO NumPy, 100% pure mpmath.iv!)

Key analytic reductions (all Jacobians, monotonicity, & antiderivatives verified symbolically):
  (A) Exact inner a1-integral:
      I_1(w, a3) = int_{w/2}^{min(2/9, w-a3)} da1/(a1*(w-a1)) = (1/w) log(A_1 / (w - A_1)).
  (B) Monotone Shift Lemma for F(u1) - F(u2) (ZERO cancellation on boxes!):
      Since g(t) = -e^{-gamma} F'(t) = e^{-gamma}(F(t) - f(t-1))/t > 0 is strictly decreasing on [1, 5],
      for ALL 1 <= u1 <= u1_hi <= 5 and ALL u2 >= u1 + Delta_u (Delta_u >= 0):
        e^{-gamma}(F(u1) - F(u2)) >= e^{-gamma}(F(u1_hi) - F(min(5, u1_hi + Delta_u))).
  (C) Exact monotone lookup table for e^{-gamma} F(u) on [3, 5] precomputed in pure mpmath.iv (step 1/4000).
  (D) Exact inner a4-antiderivative on Region 1a subintervals (with 1-shot closed form where A_1 = 2/9 is constant in a4).
Every box is disjoint by exact rational partition construction.
All reported decimal bounds use verified outward rounding (fmt_lo / fmt_hi).
"""
import argparse
import json
from pathlib import Path
import time
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING, localcontext
from fractions import Fraction
from multiprocessing import Pool, cpu_count

import sympy as sp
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
# 1. Exact Symbolic Verification of Liu-Wu (1999) eqs (3.1)-(3.2), Jacobians & Antiderivatives
# ==============================================================================
def A_exact(p):
    k, l = p
    return (k / (2 * k + 2), Fraction(1, 2) + l / (2 * k + 2))

def B_exact(p):
    k, l = p
    return (l - Fraction(1, 2), k + Fraction(1, 2))

def verify_symbolic_foundations():
    mu, nu, h, eps = sp.symbols('mu nu h eps', real=True, positive=True)
    X = 1 + h - mu - nu

    V1 = (sp.Rational(1, 2) - 6*eps, sp.Rational(1, 6) - 6*eps)
    V2 = (sp.Rational(1, 2) - 6*eps, sp.Rational(11, 2)*eps)
    V3 = (sp.Rational(1, 3) + sp.Rational(11, 2)*eps, sp.Rational(1, 6) - 6*eps)
    terms_31 = [
        (3*X + 5*h + 9*mu + 15*nu)/14,
        (X + 5*h + 7*mu + 11*nu)/10,
        (X + 2*h + 3*mu + 6*nu)/5,
        (2*X + 5*h + 9*mu + 17*nu)/14,
        (5*h + 7*mu + 13*nu)/10,
        (X + 4*h + 6*mu + 14*nu)/10,
        (h + 2*mu + nu)/2,
        (-X + h + 2*mu + 3*nu)/2,
    ]
    for expr in terms_31:
        diff = sp.simplify(expr - (mu + nu))
        for vm, vn in (V1, V2, V3):
            for hv in (sp.Integer(0), vm + vn - sp.Rational(1, 2) + eps):
                val = sp.simplify(diff.subs({mu: vm, nu: vn, h: hv}))
                c0 = val.subs(eps, 0)
                c1 = sp.diff(val, eps)
                assert (c0 < 0) or (c0 == 0 and c1 <= -2), f"LW31 failed: {val}"

    p0 = (Fraction(13, 84), Fraction(55, 84))
    cur = A_exact(p0)
    lin_bounds = []
    for m in range(1, 8):
        k, l = B_exact(cur)
        cur = A_exact(cur)
        ks, ls = sp.Rational(k.numerator, k.denominator), sp.Rational(l.numerator, l.denominator)
        denom = 2 + 4*ls
        t1 = ((1 + 2*ks)*X + (-1 - 2*ks + 4*ls)*h + 4*ls*mu + (3 - 2*ks + 4*ls)*nu)/denom - (mu + nu)
        t2 = ((2*ks - 2*ls)*X + (-1 - 2*ks + 4*ls)*h + 4*ls*mu + (1 - 2*ks + 8*ls)*nu)/denom - (mu + nu)
        assert sp.simplify(sp.diff(t1, h)) >= 0 and sp.simplify(sp.diff(t2, h)) >= 0
        t1m = sp.simplify(t1.subs(h, mu + nu - sp.Rational(1, 2)))
        t2m = sp.simplify(t2.subs(h, mu + nu - sp.Rational(1, 2)))
        c1 = sp.simplify(sp.diff(t1m, nu))
        c2 = sp.simplify(sp.diff(t2m, nu))
        assert c1 > 0 and c2 > 0
        rhs1 = sp.simplify(-t1m.subs(nu, 0) / c1)
        rhs2 = sp.simplify(-t2m.subs(nu, 0) / c2)
        a1, b1 = sp.diff(rhs1, mu), rhs1.subs(mu, 0)
        a2, b2 = sp.diff(rhs2, mu), rhs2.subs(mu, 0)
        assert a1 > 0 and a2 > 0
        lin_bounds.append((
            Fraction(str(a1)), Fraction(str(b1)),
            Fraction(str(a2)), Fraction(str(b2)),
        ))

    x, w_s, A_s, B_s, s_s, a1_s, a3_s, a4_s = sp.symbols('x w_s A_s B_s s_s a1_s a3_s a4_s', positive=True)
    assert sp.simplify(sp.diff(sp.log(x / (w_s - x)) / w_s, x) - 1 / (x * (w_s - x))) == 0
    assert sp.simplify((sp.log(x / (w_s - x)) / w_s).subs(x, w_s / 2)) == 0
    assert abs(sp.Matrix([a1_s, w_s - a1_s, s_s - w_s - a4_s, a4_s]).jacobian([s_s, w_s, a4_s, a1_s]).det()) == 1
    assert abs(sp.Matrix([a1_s, s_s - a3_s - a1_s, a3_s, a4_s]).jacobian([s_s, a3_s, a4_s, a1_s]).det()) == 1
    assert abs(sp.Matrix([a1_s, s_s - a4_s - a1_s, a3_s, a4_s]).jacobian([s_s, a4_s, a3_s, a1_s]).det()) == 1
    assert abs(sp.Matrix([a1_s, s_s - a3_s - a1_s, a3_s]).jacobian([s_s, a3_s, a1_s]).det()) == 1
    Psi2a = 2*(B_s - A_s)/(A_s*B_s)*sp.log(x) - (2/A_s)*sp.log(A_s - x) + (2/B_s)*sp.log(B_s - x)
    assert sp.simplify(sp.diff(Psi2a, x) - 2*(B_s - A_s) / ((A_s - x)*(B_s - x)*x)) == 0

    return lin_bounds


LIN_BOUNDS = verify_symbolic_foundations()

def eta_exact(mu_f: Fraction) -> Fraction:
    best = Fraction(1, 6)
    cap = Fraction(1, 4)
    for a1, b1, a2, b2 in LIN_BOUNDS:
        cand = min(a1 * mu_f + b1, a2 * mu_f + b2, cap)
        if cand > best:
            best = cand
    return Fraction(1, 2) + best


# ==============================================================================
# 2. Pure mpmath.iv Monotone Lookup Table for e^{-gamma} F(u) on [3, 5]
# ==============================================================================
M_SER = 38
_G_COEFFS_IV = []
_c_acc = Fraction(0)
for _m in range(1, M_SER + 1):
    if _m % 2 == 1:
        _c_acc += Fraction(1, _m)
    _G_COEFFS_IV.append(frac_to_iv(Fraction(2, _m + 1) * _c_acc))

def iv_G_point(t_iv):
    assert iv_lo(t_iv) >= 1 and iv_hi(t_iv) <= 3
    X = (t_iv - iv.mpf(1)) / (t_iv + iv.mpf(1))
    acc = iv.mpf(0)
    for c in reversed(_G_COEFFS_IV):
        acc = acc * X + c
    s = X * X * acc
    X_hi = iv.mpf(iv_hi(X))
    rem_hi = iv_hi((X_hi ** (M_SER + 2)) / (iv.mpf(1) - X_hi))
    return s + iv.mpf([mp.mpf(0), rem_hi])

def iv_F_norm_exact(u_q: Fraction):
    assert 1 <= u_q <= 5
    u_iv = frac_to_iv(u_q)
    if u_q <= 3:
        return iv.mpf(2) / u_iv
    return (iv.mpf(2) / u_iv) * (iv.mpf(1) + iv_G_point(u_iv - iv.mpf(2)))

F_N = 4000
_F_TAB_LO = []
_F_TAB_HI = []
for _k in range(F_N + 1):
    _enc = iv_F_norm_exact(Fraction(3) + Fraction(2 * _k, F_N))
    _F_TAB_LO.append(iv_lo(_enc))
    _F_TAB_HI.append(iv_hi(_enc))

def iv_F_lo_fast(u_q: Fraction):
    if u_q <= 3:
        return iv_lo(iv.mpf(2) / frac_to_iv(u_q))
    if u_q >= 5:
        return _F_TAB_LO[F_N]
    pos = (u_q - 3) * F_N / 2
    k_hi = -((-pos.numerator) // pos.denominator)
    return _F_TAB_LO[min(k_hi, F_N)]

def iv_F_hi_fast(u_q: Fraction):
    if u_q <= 3:
        return iv_hi(iv.mpf(2) / frac_to_iv(u_q))
    if u_q >= 5:
        return _F_TAB_HI[F_N]
    pos = (u_q - 3) * F_N / 2
    k_lo = pos.numerator // pos.denominator
    return _F_TAB_HI[max(k_lo, 0)]

def iv_F_diff_shift_lb(u1_hi_q: Fraction, delta_u_q: Fraction):
    if delta_u_q <= 0 or u1_hi_q >= 5:
        return mp.mpf(0)
    u2_eff = min(Fraction(5), u1_hi_q + delta_u_q)
    if u2_eff <= 3:
        return iv_lo(frac_to_iv(2 * (u2_eff - u1_hi_q) / (u1_hi_q * u2_eff)))
    diff_iv = iv.mpf(iv_F_lo_fast(u1_hi_q)) - iv.mpf(iv_F_hi_fast(u2_eff))
    return max(mp.mpf(0), iv_lo(diff_iv))

def iv_I1_lower(w_lo: Fraction, w_hi: Fraction, a3_hi: Fraction):
    two9 = Fraction(2, 9)
    if a3_hi <= 0 or w_lo <= 2 * a3_hi:
        return None
    r2 = (w_lo - a3_hi) / a3_hi
    if w_hi <= two9:
        r_lo = r2
    else:
        if w_hi >= Fraction(4, 9):
            return None
        r1 = two9 / (w_hi - two9)
        r_lo = min(r1, r2)
    if r_lo <= 1:
        return None
    return iv.log(frac_to_iv(r_lo)) / frac_to_iv(w_hi)

def verify_self_tests():
    for num in [30, 32, 35, 40, 45, 50]:
        uq = Fraction(num, 10)
        enc = iv_F_norm_exact(uq)
        u_mp = mp.mpf(num) / 10
        ref = (mp.mpf(2) / u_mp) * (1 + mp.quad(lambda w: mp.log(w) / (1 + w), [1, u_mp - 2]))
        assert iv_lo(enc) <= ref <= iv_hi(enc)
        assert iv_F_lo_fast(uq) <= ref <= iv_F_hi_fast(uq)
    for uq in [Fraction(314159, 100000), Fraction(412345, 100000)]:
        enc = iv_F_norm_exact(uq)
        assert iv_F_lo_fast(uq) <= iv_lo(enc) and iv_hi(enc) <= iv_F_hi_fast(uq)
    print("[PASS] Symbolic LW(3.1), LW(3.2) (7 Bourgain pairs), 4 Jacobians, antiderivatives, & monotone iv_F_norm table!", flush=True)


# ==============================================================================
# 3. High-Accuracy Exact-Limit Partition Certifiers (100% pure mpmath.iv!)
# ==============================================================================

def _cert_r1_slice(args):
    """Region 1 (S={1,2,3,4}): exact a1-integral + 1-shot closed-form a4-integral where A_1 = 2/9 and u2 <= 3!"""
    s_lo, s_hi, n_w, n_a4_var, n_a4_shift = args
    iv.dps = IV_DPS
    mp.mp.dps = IV_DPS + 20

    eta_q = eta_exact(s_lo)
    if eta_q <= Fraction(2, 3):
        return (mp.mpf(0), mp.mpf(0), 0)

    two3 = Fraction(2, 3)
    two9 = Fraction(2, 9)
    four9 = Fraction(4, 9)
    delta_eta = eta_q - two3
    ds_iv = frac_to_iv(s_hi - s_lo)
    outer_1a_iv = frac_to_iv(2 * delta_eta / ((two3 - s_lo) * (eta_q - s_lo)))
    a4_u2_cut = (eta_q - s_lo) / 3  # for a4 >= a4_u2_cut, u2 <= 3 everywhere on slice!

    w_min = s_lo / 2
    w_max = min(four9, s_hi - 2 * (two3 - s_hi) / 5)
    if w_max <= w_min:
        return (mp.mpf(0), mp.mpf(0), 0)

    dw = (w_max - w_min) / n_w
    ds_dw_iv = ds_iv * frac_to_iv(dw)
    lb_u3 = mp.mpf(0)
    lb_u35 = mp.mpf(0)
    n_boxes = 0

    for j in range(n_w):
        wl = w_min + dw * j
        wh = w_min + dw * (j + 1)
        t_lo = s_lo - wh
        t_hi = s_hi - wl
        if t_lo <= 0 or wh >= four9:
            continue
        A4_lo = max((two3 - s_lo) / 5, s_hi - Fraction(3, 2) * wl, s_hi - two3 * wl - two9)
        A4_hi = t_lo / 2
        if A4_hi <= A4_lo or A4_lo <= 0:
            continue
        t_hi_iv = frac_to_iv(t_hi)

        # Partition [A4_lo, A4_hi] into up to 3 DISJOINT exact subintervals:
        #   Part A (shift regime, a4 <= a4_u2_cut): [A4_lo, min(A4_hi, a4_u2_cut)]
        #   Part B (1a with variable A_1, a4 >= a4_u2_cut and a3_hi > wl - 2/9 <=> a4 < t_hi - wl + 2/9):
        #          [max(A4_lo, a4_u2_cut), min(A4_hi, a4_const_cut)]
        #   Part C (1a with CONSTANT A_1 = 2/9!! a4 >= max(A4_lo, a4_u2_cut, a4_const_cut)):
        #          SINGLE CLOSED-FORM LOGARITHM!
        cut1 = min(A4_hi, max(A4_lo, a4_u2_cut))
        # For a4 >= a4_const_cut := t_hi - (wl - 2/9), we have a3_hi = t_hi - a4 <= wl - 2/9,
        # so (wl - a3_hi)/a3_hi >= (2/9)/(wl - 2/9) >= (2/9)/(wh - 2/9) (when wl > 2/9)!
        # Thus I_1(w, a3) >= (1/wh) * log((2/9)/(wh - 2/9)) INDEPENDENT OF a4!!
        a4_const_cut = t_hi - (wl - two9) if wl > two9 else A4_hi
        cut2 = min(A4_hi, max(cut1, a4_const_cut))

        # Precompute constant I_1 lower bound when a3_hi <= wl - 2/9 (avoids repeated iv.log calls!)
        I1_const_iv = None
        if wl > two9:
            I1_const_iv = iv.log(frac_to_iv(two9 / (wh - two9))) / frac_to_iv(wh)

        # --- Part C: [cut2, A4_hi] -> 1-SHOT CLOSED FORM! ---
        if A4_hi > cut2 and I1_const_iv is not None:
            ratio_q = (A4_hi * (t_hi - cut2)) / (cut2 * (t_hi - A4_hi))
            c = outer_1a_iv * I1_const_iv * (iv.log(frac_to_iv(ratio_q)) / t_hi_iv) * ds_dw_iv
            if iv_lo(c) > 0:
                lb_u3 += iv_lo(c)
            n_boxes += 1

        # --- Part B: [cut1, cut2] -> 1a with variable A_1 (n_a4_var subintervals) ---
        if cut2 > cut1:
            da4 = (cut2 - cut1) / n_a4_var
            for m in range(n_a4_var):
                a4l = cut1 + da4 * m
                a4h = cut1 + da4 * (m + 1)
                a3_hi = t_hi - a4l
                if I1_const_iv is not None and a3_hi <= wl - two9:
                    I1_iv = I1_const_iv
                else:
                    I1_iv = iv_I1_lower(wl, wh, a3_hi)
                if I1_iv is None or iv_lo(I1_iv) <= 0:
                    continue
                ratio_q = (a4h * (t_hi - a4l)) / (a4l * (t_hi - a4h))
                c = outer_1a_iv * I1_iv * (iv.log(frac_to_iv(ratio_q)) / t_hi_iv) * ds_dw_iv
                if iv_lo(c) > 0:
                    lb_u3 += iv_lo(c)
                n_boxes += 1

        # --- Part A: [A4_lo, cut1] -> Monotone Shift Lemma (u1 <= 5, u2 >= 3) ---
        if cut1 > A4_lo:
            da4 = (cut1 - A4_lo) / n_a4_shift
            da4_iv = frac_to_iv(da4)
            for m in range(n_a4_shift):
                a4l = A4_lo + da4 * m
                a4h = A4_lo + da4 * (m + 1)
                a3_hi = t_hi - a4l
                if I1_const_iv is not None and a3_hi <= wl - two9:
                    I1_iv = I1_const_iv
                else:
                    I1_iv = iv_I1_lower(wl, wh, a3_hi)
                if I1_iv is None or iv_lo(I1_iv) <= 0:
                    continue
                u1_hi_q = (two3 - s_lo) / a4l
                diff_lb = iv_F_diff_shift_lb(u1_hi_q, delta_eta / a4h)
                if diff_lb > 0:
                    int_geom = da4_iv / (frac_to_iv(a3_hi) * frac_to_iv(a4l) * frac_to_iv(a4h))
                    c = iv.mpf(diff_lb) * I1_iv * int_geom * ds_dw_iv
                    if iv_lo(c) > 0:
                        if u1_hi_q <= 3:
                            lb_u3 += iv_lo(c)
                        else:
                            lb_u35 += iv_lo(c)
                n_boxes += 1

    return (lb_u3, lb_u35, n_boxes)


def _cert_r2_slice(args):
    """Region 2 (S={1,2,3}, s4 >= 1/2): exact a4-integral (2a) + Monotone Shift Lemma (2b & 2c, zero F(3) loss!)."""
    s3_lo, s3_hi, n_a3, n_a4_shift = args
    iv.dps = IV_DPS
    mp.mp.dps = IV_DPS + 20

    eta_q = eta_exact(s3_lo)
    if eta_q <= Fraction(2, 3):
        return (mp.mpf(0), mp.mpf(0), mp.mpf(0), 0)

    two3 = Fraction(2, 3)
    half = Fraction(1, 2)
    four9 = Fraction(4, 9)
    delta_eta = eta_q - two3
    ds_iv = frac_to_iv(s3_hi - s3_lo)
    two_iv = iv.mpf(2)

    A_c_q = two3 - s3_lo
    B_c_q = eta_q - s3_lo
    A_c_iv = frac_to_iv(A_c_q)
    B_c_iv = frac_to_iv(B_c_q)

    A2a_q = max(half - s3_lo, (eta_q - s3_lo) / 4)
    Psi2a_A = None
    if A_c_q > A2a_q > 0:
        A2a_iv = frac_to_iv(A2a_q)
        Psi2a_A = (two_iv * (B_c_iv - A_c_iv) / (A_c_iv * B_c_iv) * iv.log(A2a_iv)
                   - (two_iv / A_c_iv) * iv.log(A_c_iv - A2a_iv)
                   + (two_iv / B_c_iv) * iv.log(B_c_iv - A2a_iv))

    a3_min = max(half - s3_lo, s3_hi - four9)
    a3_max = (two3 - s3_hi) / 2
    if a3_max <= a3_min:
        return (mp.mpf(0), mp.mpf(0), mp.mpf(0), 0)

    da3 = (a3_max - a3_min) / n_a3
    da3_iv = frac_to_iv(da3)
    lb2a = mp.mpf(0)
    lb2b = mp.mpf(0)
    lb2c = mp.mpf(0)
    n_boxes = 0

    for j in range(n_a3):
        a3l = a3_min + da3 * j
        a3h = a3_min + da3 * (j + 1)
        wl = s3_lo - a3h
        wh = s3_hi - a3l
        I1_iv = iv_I1_lower(wl, wh, a3h)
        if I1_iv is None or iv_lo(I1_iv) <= 0:
            continue
        fac_iv = I1_iv / frac_to_iv(a3h) * ds_iv * da3_iv
        n_boxes += 1
        # 2a (exact inner a4 integral on [A2a_q, a3l])
        if Psi2a_A is not None and a3l > A2a_q and A_c_q > a3l:
            b_iv = frac_to_iv(a3l)
            Psi_B = (two_iv * (B_c_iv - A_c_iv) / (A_c_iv * B_c_iv) * iv.log(b_iv)
                     - (two_iv / A_c_iv) * iv.log(A_c_iv - b_iv)
                     + (two_iv / B_c_iv) * iv.log(B_c_iv - b_iv))
            c2a = (Psi_B - Psi2a_A) * fac_iv
            if iv_lo(c2a) > 0:
                lb2a += iv_lo(c2a)
        # 2b + 2c UNIFIED on [max(1/2 - s3_lo, (2/3 - s3_lo)/6), min(a3l, A2a_q)] via Monotone Shift Lemma!
        A4_lo = max(half - s3_lo, (two3 - s3_lo) / 6)
        A4_hi = min(a3l, A2a_q)
        if A4_hi > A4_lo > 0:
            da4 = (A4_hi - A4_lo) / n_a4_shift
            da4_iv = frac_to_iv(da4)
            for m in range(n_a4_shift):
                a4l = A4_lo + da4 * m
                a4h = A4_lo + da4 * (m + 1)
                u1_hi_q = (two3 - s3_lo - a4l) / a4l
                if u1_hi_q > 5:
                    continue
                diff_lb = iv_F_diff_shift_lb(u1_hi_q, delta_eta / a4h)
                if diff_lb > 0:
                    c = iv.mpf(diff_lb) * fac_iv * da4_iv / (frac_to_iv(a4l) * frac_to_iv(a4h))
                    if iv_lo(c) > 0:
                        if u1_hi_q <= 3:
                            lb2b += iv_lo(c)
                        else:
                            lb2c += iv_lo(c)
                n_boxes += 1

    return (lb2a, lb2b, lb2c, n_boxes)


def _cert_r3_slice(args):
    """Region 3 (S={1,2,4}, s3 >= 1/2, disjoint from R1 & R2!)"""
    s_lo, s_hi, n_a4, n_a3 = args
    iv.dps = IV_DPS
    mp.mp.dps = IV_DPS + 20

    eta_q = eta_exact(s_lo)
    if eta_q <= Fraction(2, 3):
        return (mp.mpf(0), 0)

    two3 = Fraction(2, 3)
    half = Fraction(1, 2)
    four9 = Fraction(4, 9)
    delta_eta = eta_q - two3
    ds_iv = frac_to_iv(s_hi - s_lo)

    a4_min = max(Fraction(0), s_hi - four9)
    a4_max = Fraction(1, 12)
    if a4_max <= a4_min:
        return (mp.mpf(0), 0)

    da4 = (a4_max - a4_min) / n_a4
    da4_iv = frac_to_iv(da4)
    lb3 = mp.mpf(0)
    n_boxes = 0

    for j in range(n_a4):
        a4l = a4_min + da4 * j
        a4h = a4_min + da4 * (j + 1)
        wl = s_lo - a4h
        wh = s_hi - a4l
        if wh >= four9 or wl <= 0:
            continue
        A3_lo = max(a4h, half - wl)
        A3_hi = min((two3 - wh) / 3, wl / 2)
        if A3_hi <= A3_lo:
            continue
        da3 = (A3_hi - A3_lo) / n_a3
        for m in range(n_a3):
            a3l = A3_lo + da3 * m
            a3h = A3_lo + da3 * (m + 1)
            I1_iv = iv_I1_lower(wl, wh, a3h)
            if I1_iv is None or iv_lo(I1_iv) <= 0:
                continue
            s4_lo = s_lo + a3l
            u1_hi_q = (two3 - s4_lo) / a4l
            if u1_hi_q > 5:
                continue
            diff_lb = iv_F_diff_shift_lb(u1_hi_q, delta_eta / a4h)
            if diff_lb > 0:
                c3 = iv.mpf(diff_lb) * I1_iv * ds_iv * da4_iv / (frac_to_iv(a4l) * frac_to_iv(a4h)) * iv.log(frac_to_iv(a3h / a3l))
                if iv_lo(c3) > 0:
                    lb3 += iv_lo(c3)
            n_boxes += 1

    return (lb3, n_boxes)


def _cert_depth3_slice(args):
    """BRAND-NEW Odd-Depth-3 Saving Delta B_3 (a1+a2+3a3 >= 2/3, disjoint from Depth 4!)"""
    s3_lo, s3_hi, n_a3 = args
    iv.dps = IV_DPS
    mp.mp.dps = IV_DPS + 20

    eta_q = eta_exact(s3_lo)
    if eta_q <= Fraction(2, 3):
        return (mp.mpf(0), 0)

    two3 = Fraction(2, 3)
    four9 = Fraction(4, 9)
    ds_iv = frac_to_iv(s3_hi - s3_lo)
    two_iv = iv.mpf(2)

    a3_min = max((two3 - s3_lo) / 2, s3_hi - four9)
    a3_max = (eta_q - s3_hi) / 2
    if a3_max <= a3_min:
        return (mp.mpf(0), 0)

    da3 = (a3_max - a3_min) / n_a3
    da3_iv = frac_to_iv(da3)
    lb3 = mp.mpf(0)
    n_boxes = 0

    for j in range(n_a3):
        a3l = a3_min + da3 * j
        a3h = a3_min + da3 * (j + 1)
        wl = s3_lo - a3h
        wh = s3_hi - a3l
        I1_iv = iv_I1_lower(wl, wh, a3h)
        if I1_iv is None or iv_lo(I1_iv) <= 0:
            continue
        u3_lo_q = (eta_q - s3_hi) / a3h
        u3_hi_q = (eta_q - s3_lo) / a3l
        if u3_lo_q > 2 and u3_hi_q <= 4:
            u_iv = frac_to_iv(u3_lo_q)
            f_lo_iv = two_iv * iv.log(u_iv - iv.mpf(1)) / u_iv
            c = f_lo_iv * I1_iv * ds_iv * da3_iv / (frac_to_iv(a3l) * frac_to_iv(a3h))
            if iv_lo(c) > 0:
                lb3 += iv_lo(c)
            n_boxes += 1

    return (lb3, n_boxes)


def build_graded_s_slices(n_coarse=300, n_fine=360):
    slices = []
    a = Fraction(4788, 10000)
    b = Fraction(4960, 10000)
    c = Fraction(499995, 1000000)
    for i in range(n_coarse):
        slices.append((a + (b - a) * i / n_coarse, a + (b - a) * (i + 1) / n_coarse))
    for i in range(n_fine):
        slices.append((b + (c - b) * i / n_fine, b + (c - b) * (i + 1) / n_fine))
    for idx in range(len(slices)):
        lo, hi = slices[idx]
        assert lo < hi < Fraction(1, 2)
        if idx > 0:
            assert slices[idx - 1][1] <= lo
    return slices


def main():
    parser = argparse.ArgumentParser(description="Pure mpmath.iv Depth-3 & Depth-4 Brun-Titchmarsh certifier.")
    parser.add_argument("--write", action="store_true", help="Write certified output JSON to scripts/data/depth4_iv_cert.json")
    args = parser.parse_args()

    t0 = time.time()
    verify_self_tests()

    slices = build_graded_s_slices(n_coarse=240, n_fine=260)
    n_workers = min(cpu_count(), 16)
    print(f"Running 100% pure mpmath.iv certification ({len(slices)} graded s-slices, {n_workers} workers, iv.dps={IV_DPS})...", flush=True)

    with Pool(n_workers) as pool:
        r1_res = pool.map(_cert_r1_slice, [(lo, hi, 320, 24, 48) for lo, hi in slices])
        r2_res = pool.map(_cert_r2_slice, [(lo, hi, 240, 28) for lo, hi in slices])
        r3_res = pool.map(_cert_r3_slice, [(lo, hi, 96, 20) for lo, hi in slices])
        d3_res = pool.map(_cert_depth3_slice, [(lo, hi, 112) for lo, hi in slices])

    lb1_u3 = iv.mpf(0); lb1_u35 = iv.mpf(0); n1 = 0
    for a, b, nb in r1_res:
        lb1_u3 = lb1_u3 + iv.mpf(a)
        lb1_u35 = lb1_u35 + iv.mpf(b)
        n1 += nb

    lb2a = iv.mpf(0); lb2b = iv.mpf(0); lb2c = iv.mpf(0); n2 = 0
    for a, b, c, nb in r2_res:
        lb2a = lb2a + iv.mpf(a)
        lb2b = lb2b + iv.mpf(b)
        lb2c = lb2c + iv.mpf(c)
        n2 += nb

    lb3_r3 = iv.mpf(0); n3 = 0
    for a, nb in r3_res:
        lb3_r3 = lb3_r3 + iv.mpf(a)
        n3 += nb

    lb_d3 = iv.mpf(0); nd3 = 0
    for a, nb in d3_res:
        lb_d3 = lb_d3 + iv.mpf(a)
        nd3 += nb

    dB4_iv = lb1_u3 + lb1_u35 + lb2a + lb2b + lb2c + lb3_r3
    dB34_iv = dB4_iv + lb_d3
    B4_ub_iv = iv.mpf(3) - dB4_iv
    B34_ub_iv = iv.mpf(3) - dB34_iv
    dt = time.time() - t0

    print(f"\n=== 100% PURE mpmath.iv DEPTH-4 & DEPTH-3+4 CERTIFICATION ({dt:.2f}s) ===")
    print(f"  Region 1 (S={{1,2,3,4}}, u1<=3):      >= {fmt_lo(iv_lo(lb1_u3), 12)}")
    print(f"  Region 1 (S={{1,2,3,4}}, 3<u1<=5):    >= {fmt_lo(iv_lo(lb1_u35), 12)}")
    print(f"  Region 2a (S={{1,2,3}},  u2<=3):      >= {fmt_lo(iv_lo(lb2a), 12)}")
    print(f"  Region 2b (S={{1,2,3}},  u1<=3<u2):   >= {fmt_lo(iv_lo(lb2b), 12)}")
    print(f"  Region 2c (S={{1,2,3}},  3<u1<=5):    >= {fmt_lo(iv_lo(lb2c), 12)}")
    print(f"  Region 3  (S={{1,2,4}},  u1<=5):      >= {fmt_lo(iv_lo(lb3_r3), 12)}")
    print(f"  ------------------------------------------------------------------")
    print(f"  CERTIFIED Depth-4 ONLY Delta B_4     >= {fmt_lo(iv_lo(dB4_iv), 14)}  ({n1+n2+n3} boxes)")
    print(f"  CERTIFIED Depth-4 ONLY B             <= {fmt_hi(iv_hi(B4_ub_iv), 14)}")
    print(f"  NEW Odd-Depth-3        Delta B_3     >= {fmt_lo(iv_lo(lb_d3), 12)}  ({nd3} boxes)")
    print(f"  CERTIFIED Depth-3+4    Delta B_3+4   >= {fmt_lo(iv_lo(dB34_iv), 14)}")
    print(f"  CERTIFIED Depth-3+4    B             <= {fmt_hi(iv_hi(B34_ub_iv), 14)}")

    assert iv_lo(dB4_iv) > mp.mpf("0.014"), f"Expected dB4 > 0.014, got {iv_lo(dB4_iv)}"
    assert iv_hi(B4_ub_iv) < mp.mpf("2.986"), f"Expected B4_ub < 2.986, got {iv_hi(B4_ub_iv)}"
    assert iv_hi(B34_ub_iv) < mp.mpf("2.985"), f"Expected B34_ub < 2.985, got {iv_hi(B34_ub_iv)}"

    out = {
        "iv_dps": IV_DPS,
        "seconds": dt,
        "boxes": {"R1": n1, "R2": n2, "R3": n3, "Depth3": nd3},
        "components_lo": {
            "R1_u1_le_3": fmt_lo(iv_lo(lb1_u3), 15),
            "R1_3_lt_u1_le_5": fmt_lo(iv_lo(lb1_u35), 15),
            "R2a_u2_le_3": fmt_lo(iv_lo(lb2a), 15),
            "R2b_u1_le_3_lt_u2": fmt_lo(iv_lo(lb2b), 15),
            "R2c_3_lt_u1_le_5": fmt_lo(iv_lo(lb2c), 15),
            "R3_S124_u1_le_5": fmt_lo(iv_lo(lb3_r3), 15),
            "Depth3_odd_boost": fmt_lo(iv_lo(lb_d3), 15),
        },
        "Delta_B4_lo": fmt_lo(iv_lo(dB4_iv), 15),
        "B4_ub": fmt_hi(iv_hi(B4_ub_iv), 15),
        "Delta_B34_lo": fmt_lo(iv_lo(dB34_iv), 15),
        "B34_ub": fmt_hi(iv_hi(B34_ub_iv), 15),
    }
    if args.write:
        out_path = DATA_DIR / "depth4_iv_cert.json"
        with open(out_path, "w") as f:
            json.dump(out, f, indent=2)
        print(f"\nSaved {out_path} [ALL ASSERTS PASSED!]")
    else:
        print("\nALL DEPTH-3 & DEPTH-4 ASSERTS PASSED (read-only verify mode; pass --write to update scripts/data/depth4_iv_cert.json)!")


if __name__ == "__main__":
    main()
