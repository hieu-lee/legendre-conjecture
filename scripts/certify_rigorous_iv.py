"""100% Rigorous Sturm + Directed-Rounding Interval Arithmetic (mpmath.iv) Certifier
for the Fourier Extremal Constant C^+(A) and RH/GRH Prime-Gap Upper Bounds.

ZERO unverified root grids.
ZERO tail truncations (exact symbolic antiderivatives all the way to +infinity).
ZERO floating-point trust in the proof (exact Fraction/int Sturm sequences + mpmath.iv at 120 dps).

Run:
    python3 scripts/certify_rigorous_iv.py [--write]
"""
import argparse
from fractions import Fraction
from math import gcd
from functools import reduce
import json
from pathlib import Path
import mpmath as mp
from mpmath import iv

SCRIPT_DIR = Path(__file__).resolve().parent
DATA_DIR = SCRIPT_DIR / "data"

# Work at 120 decimal digits in directed-rounding interval arithmetic
IV_DPS = 120
iv.dps = IV_DPS
mp.mp.dps = IV_DPS + 20


# ==============================================================================
# 1. Exact rational polynomial arithmetic & Sturm's theorem (ZERO floats!)
# ==============================================================================

def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    return poly_trim(res)


def poly_scale(a, c):
    if c == 0:
        return [Fraction(0)]
    return poly_trim([x * c for x in a])


def poly_mul_x(a):
    if a == [0]:
        return [Fraction(0)]
    return [Fraction(0)] + list(a)


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_eval_exact(p, x):
    """Horner evaluation in exact Fraction arithmetic."""
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_primitive_int(p):
    """Convert nonzero p in Q[u] to a primitive integer polynomial in Z[u] with
    a STRICTLY POSITIVE rational scaling factor (preserving sign everywhere on R!)."""
    p = poly_trim(p)
    assert any(c != 0 for c in p), "Zero polynomial passed to poly_primitive_int"
    # LCM of denominators (> 0)
    den_lcm = 1
    for c in p:
        d = c.denominator
        den_lcm = den_lcm // gcd(den_lcm, d) * d
    ints = [int(c * den_lcm) for c in p]
    g = reduce(gcd, (abs(x) for x in ints if x != 0))
    assert g > 0
    return [x // g for x in ints]


def poly_rem_q(a, b):
    """Exact polynomial remainder a mod b in Q[u]."""
    r = [Fraction(x) for x in poly_trim(a)]
    b = [Fraction(x) for x in poly_trim(b)]
    db = len(b) - 1
    assert b[-1] != 0
    while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
        shift = (len(r) - 1) - db
        coef = r[-1] / b[-1]
        for i in range(db + 1):
            r[shift + i] -= coef * b[i]
        r = poly_trim(r)
    return r


def poly_eval_int_sign(p_int, x_frac):
    """Exact sign (-1, 0, +1) of integer polynomial p_int at rational x_frac = num/den (den > 0).
    Uses homogeneous Horner in pure Python integers (very fast!)."""
    num = x_frac.numerator
    den = x_frac.denominator
    # p(num/den) * den^d = sum_{i=0}^d p_i * num^i * den^{d-i}, same sign since den > 0!
    d = len(p_int) - 1
    acc = p_int[d]
    den_pow = 1
    for i in range(d - 1, -1, -1):
        den_pow *= den
        acc = acc * num + p_int[i] * den_pow
    if acc > 0:
        return 1
    elif acc < 0:
        return -1
    return 0


def build_sturm_chain(p_q):
    """Build exact primitive-integer Sturm sequence for p_q in Q[u].
    Asserts squarefreeness (last nonzero polynomial has degree 0)."""
    p0 = poly_primitive_int(p_q)
    assert len(p0) > 1, "Polynomial must be nonconstant"
    p1 = poly_primitive_int([Fraction(p0[i] * i) for i in range(1, len(p0))])
    chain = [p0, p1]
    while len(chain[-1]) > 1:
        r = poly_rem_q(chain[-2], chain[-1])
        if len(r) == 1 and r[0] == 0:
            raise ValueError("Polynomial is NOT squarefree (repeated root detected)!")
        neg_r = [-c for c in r]
        chain.append(poly_primitive_int(neg_r))
    # Last term is a nonzero constant => gcd(p0, p0') = 1 => strictly squarefree!
    assert len(chain[-1]) == 1 and chain[-1][0] != 0
    return chain


def sign_changes(signs):
    nz = [s for s in signs if s != 0]
    return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)


def sturm_variations(chain, x_frac):
    """Exact number of sign changes of Sturm chain at rational x_frac (or +inf if None)."""
    if x_frac is None:
        signs = [1 if p[-1] > 0 else -1 for p in chain]
    else:
        signs = [poly_eval_int_sign(p, x_frac) for p in chain]
    return sign_changes(signs)


def cauchy_root_bound(p_int):
    """Exact integer M > 0 such that all roots of p_int satisfy |r| < M."""
    lead = abs(p_int[-1])
    max_other = max(abs(c) for c in p_int[:-1]) if len(p_int) > 1 else 0
    return 1 + (max_other // lead) + 1


def isolate_all_positive_roots(p_q, target_width=Fraction(1, 10**55)):
    """Using exact Sturm's theorem over Q, prove the EXACT count and isolate EVERY
    positive real root of p_q on (0, +inf) into disjoint rational intervals [lo, hi]
    of width <= target_width.

    Returns (chain, intervals, sign_sequence) where:
      - intervals = [(lo_1, hi_1), ..., (lo_r, hi_r)] with 0 < lo_1 < hi_1 < lo_2 < ... < hi_r
      - sign_sequence = [s_0, s_1, ..., s_r] in {-1, +1} giving the provably constant sign
        of p_q on (0, r_1), (r_1, r_2), ..., (r_r, +inf).
    """
    chain = build_sturm_chain(p_q)
    p0 = chain[0]
    assert poly_eval_int_sign(p0, Fraction(0)) != 0, "Root at 0!"

    v0 = sturm_variations(chain, Fraction(0))
    v_inf = sturm_variations(chain, None)
    total_pos_roots = v0 - v_inf

    R = Fraction(cauchy_root_bound(p0))
    assert poly_eval_int_sign(p0, R) != 0
    vR = sturm_variations(chain, R)
    assert vR == v_inf, f"Cauchy bound check failed: V(R)={vR} != V(+inf)={v_inf}"

    # Step 1: Isolate each root into a bracket with Sturm count == 1
    brackets = []

    def split_interval(a, b, va, vb):
        cnt = va - vb
        if cnt == 0:
            return
        if cnt == 1:
            brackets.append((a, b))
            return
        # Bisect at midpoint (avoiding hitting an exact root if any)
        m = (a + b) / 2
        if poly_eval_int_sign(p0, m) == 0:
            # Exact rational root found! Perturb slightly to keep endpoints nonzero
            m = (2 * a + b) / 3
            assert poly_eval_int_sign(p0, m) != 0
        vm = sturm_variations(chain, m)
        split_interval(a, m, va, vm)
        split_interval(m, b, vm, vb)

    split_interval(Fraction(0), R, v0, vR)
    assert len(brackets) == total_pos_roots

    # Step 2: Refine each single-root bracket by pure sign bisection to width <= target_width!
    # Since p0 is squarefree and has exactly 1 root in (a, b), p0(a) and p0(b) MUST have opposite signs!
    refined = []
    for a, b in brackets:
        sa = poly_eval_int_sign(p0, a)
        sb = poly_eval_int_sign(p0, b)
        assert sa * sb == -1, "Single-root bracket does not have opposite endpoint signs!"
        while b - a > target_width:
            m = (a + b) / 2
            sm = poly_eval_int_sign(p0, m)
            if sm == 0:
                # Exact rational root! Shrink bracket around m while keeping nonzero endpoints
                eps = target_width / 4
                a_new = max(a, m - eps)
                b_new = min(b, m + eps)
                assert poly_eval_int_sign(p0, a_new) == sa
                assert poly_eval_int_sign(p0, b_new) == sb
                a, b = a_new, b_new
                break
            elif sm == sa:
                a = m
            else:
                b = m
        # Final Sturm re-verification on the refined bracket!
        assert poly_eval_int_sign(p0, a) * poly_eval_int_sign(p0, b) == -1
        assert sturm_variations(chain, a) - sturm_variations(chain, b) == 1
        refined.append((a, b))

    # Step 3: Verify strict disjointness and ZERO roots on all gaps!
    assert len(refined) == total_pos_roots
    if total_pos_roots > 0:
        assert Fraction(0) < refined[0][0]
        assert sturm_variations(chain, Fraction(0)) - sturm_variations(chain, refined[0][0]) == 0
        for i in range(total_pos_roots - 1):
            assert refined[i][1] < refined[i + 1][0]
            assert sturm_variations(chain, refined[i][1]) - sturm_variations(chain, refined[i + 1][0]) == 0
        assert sturm_variations(chain, refined[-1][1]) - v_inf == 0

    # Step 4: Certify exact sign on each gap (0, r_1), (r_1, r_2), ..., (r_r, +inf)
    signs = []
    signs.append(poly_eval_int_sign(p0, Fraction(0)))
    for i in range(total_pos_roots - 1):
        mid = (refined[i][1] + refined[i + 1][0]) / 2
        s = poly_eval_int_sign(p0, mid)
        assert s != 0 and s == -signs[-1]
        signs.append(s)
    s_inf = 1 if p0[-1] > 0 else -1
    if total_pos_roots > 0:
        assert s_inf == -signs[-1]
        signs.append(s_inf)
    else:
        assert s_inf == signs[0]

    return chain, refined, signs


# ==============================================================================
# 2. Exact Laguerre polynomials L_k^{(-1/2)}(v) in Q[v] & self-certified antiderivative
# ==============================================================================

def build_laguerre_basis_exact(D):
    """Build exact L_k^{(-1/2)}(v) in Q[v] by 3-term recurrence AND cross-check
    every coefficient against the closed-form formula."""
    L = [[Fraction(1)]]
    if D >= 1:
        L.append([Fraction(1, 2), Fraction(-1)])
    for k in range(1, D):
        # (k+1) L_{k+1} = (2k + 1/2 - v) L_k - (k - 1/2) L_{k-1}
        t1 = poly_scale(L[k], Fraction(2 * k) + Fraction(1, 2))
        t2 = poly_mul_x(L[k])
        t3 = poly_scale(L[k - 1], Fraction(k) - Fraction(1, 2))
        Lk1 = poly_scale(poly_sub(poly_sub(t1, t2), t3), Fraction(1, k + 1))
        L.append(Lk1)

    # Independent verification against explicit sum formula:
    #   L_k^{(-1/2)}(v) = sum_{j=0}^k (-1)^j / ((k-j)! j!) * prod_{m=j}^{k-1} (m + 1/2) * v^j
    for k in range(D + 1):
        fac = [1] * (k + 1)
        for m in range(1, k + 1):
            fac[m] = fac[m - 1] * m
        expected = []
        for j in range(k + 1):
            poch = Fraction(1)
            for m in range(j, k):
                poch *= Fraction(2 * m + 1, 2)
            coef = Fraction((-1) ** j, fac[k - j] * fac[j]) * poch
            expected.append(coef)
        assert L[k] == expected, f"Laguerre check failed at k={k}"
    return L


def build_exact_antiderivative(P_q):
    """Given P(v) = sum_{k=0}^D p_k v^k in Q[v], construct exact rational Gamma_P in Q
    and exact rational polynomial S_P(u) in Q[u] such that:
      I_P(Z) := (2/sqrt(pi)) int_0^Z P(2 z^2) e^{-z^2} dz
              = Gamma_P * erf(Z) - (2/sqrt(pi)) * Z * S_P(Z^2) * e^{-Z^2}.
    Then SELF-CERTIFY by exact polynomial differentiation in Q[u]:
      Gamma_P + (2u - 1) S_P(u) - 2u S_P'(u) == P(2u) identically!
    """
    D = len(P_q) - 1
    # For each k >= 0, compute (gamma_k, R_k(u)) where:
    #   (2/sqrt(pi)) int_0^Z z^{2k} e^{-z^2} dz = gamma_k * erf(Z) - (2/sqrt(pi)) * Z * R_k(Z^2) * e^{-Z^2}.
    # Base k=0: gamma_0 = 1, R_0(u) = 0.
    # Step k>=1: int_0^Z z^{2k} e^{-z^2} dz = -(1/2) Z^{2k-1} e^{-Z^2} + ((2k-1)/2) int_0^Z z^{2k-2} e^{-z^2} dz
    #   => gamma_k = ((2k-1)/2) gamma_{k-1},
    #      R_k(u) = (1/2) u^{k-1} + ((2k-1)/2) R_{k-1}(u).
    gammas = [Fraction(1)]
    Rs = [[Fraction(0)]]
    for k in range(1, D + 1):
        c = Fraction(2 * k - 1, 2)
        gammas.append(c * gammas[-1])
        mono = [Fraction(0)] * (k - 1) + [Fraction(1, 2)]
        Rs.append(poly_add(mono, poly_scale(Rs[-1], c)))

    Gamma_P = Fraction(0)
    S_P = [Fraction(0)]
    for k, pk in enumerate(P_q):
        scale = pk * (Fraction(2) ** k)
        Gamma_P += scale * gammas[k]
        S_P = poly_add(S_P, poly_scale(Rs[k], scale))

    # SELF-CERTIFICATION via Fundamental Theorem of Calculus in exact Q[u]!
    # RHS = P(2u) = sum p_k 2^k u^k
    P_2u = poly_trim([P_q[k] * (Fraction(2) ** k) for k in range(len(P_q))])
    # LHS = Gamma_P + (2u - 1) S_P(u) - 2u S_P'(u)
    Sp = poly_deriv(S_P)
    lhs = poly_add([Gamma_P], poly_sub(poly_scale(poly_mul_x(S_P), Fraction(2)), S_P))
    lhs = poly_sub(lhs, poly_scale(poly_mul_x(Sp), Fraction(2)))
    assert lhs == P_2u, "EXACT ANTIDERIVATIVE DERIVATIVE CHECK FAILED!"
    return Gamma_P, S_P


# ==============================================================================
# 3. Provable directed-rounding mpmath.iv enclosure of erf(z) (ZERO external black boxes!)
# ==============================================================================

def iv_lo(x):
    return mp.mpf((x + iv.mpf(0))._mpi_[0])


def iv_hi(x):
    return mp.mpf((x + iv.mpf(0))._mpi_[1])


def frac_to_iv(q):
    """Exact directed-rounding interval enclosure of a Fraction q."""
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def iv_erf_point(x_mpf):
    """Rigorous directed-rounding interval enclosure of erf(x) for exact nonnegative mpf x >= 0.
    Uses ONLY iv.exp, iv.sqrt, iv.pi, and elementary interval ops:
      - For 0 <= x <= 18: all-positive Kummer series
          erf(x) = (2/sqrt(pi)) e^{-x^2} sum_{n>=0} 2^n x^{2n+1} / (2n+1)!!
        with exact geometric upper bound on the tail.
      - For x > 18: alternating asymptotic expansion for erfc(x) with exact remainder
        sign and magnitude bounded by the first omitted term.
    """
    x = iv.mpf(x_mpf)
    assert iv_lo(x) >= 0
    if iv_hi(x) == 0:
        return iv.mpf(0)

    two = iv.mpf(2)
    sqrt_pi = iv.sqrt(iv.pi)

    if iv_hi(x) <= 18:
        x2 = x * x
        two_x2 = two * x2
        term = x  # n = 0: 2^0 x^1 / 1!! = x
        total = term
        n = 0
        thresh = mp.mpf(10) ** (-(IV_DPS + 20))
        while True:
            n += 1
            denom = iv.mpf(2 * n + 1)
            term = term * two_x2 / denom
            total = total + term
            ratio = two_x2 / iv.mpf(2 * n + 3)
            if iv_hi(ratio) < mp.mpf('0.4') and iv_hi(term) < thresh:
                # Exact tail <= next_term / (1 - ratio) = (term * ratio) / (1 - ratio)
                tail_hi = (term * ratio) / (iv.mpf(1) - ratio)
                tail_iv = iv.mpf([mp.mpf(0), iv_hi(tail_hi)])
                total = total + tail_iv
                break
        res = (two / sqrt_pi) * iv.exp(-x2) * total
        lo = max(mp.mpf(0), iv_lo(res))
        hi = min(mp.mpf(1), iv_hi(res))
        return iv.mpf([lo, hi])
    else:
        # Alternating asymptotic series for erfc(x):
        #   erfc(x) = (e^{-x^2} / (x sqrt(pi))) * (sum_{k=0}^{K-1} (-1)^k (2k-1)!!/(2x^2)^k + R_K(x))
        # Take EVEN K <= floor(x^2): then 0 <= R_K(x) <= (2K-1)!!/(2x^2)^K!
        K = min(160, int(mp.floor(iv_lo(x) ** 2)))
        if K % 2 == 1:
            K -= 1
        assert K >= 2 and K % 2 == 0
        x2 = x * x
        two_x2 = two * x2
        term = iv.mpf(1)
        total = term
        for k in range(1, K):
            term = -term * iv.mpf(2 * k - 1) / two_x2
            total = total + term
        rem_bound = abs(term) * iv.mpf(2 * K - 1) / two_x2
        total = total + iv.mpf([mp.mpf(0), iv_hi(rem_bound)])
        erfc_iv = (iv.exp(-x2) / (x * sqrt_pi)) * total
        res = iv.mpf(1) - erfc_iv
        lo = max(mp.mpf(0), iv_lo(res))
        hi = min(mp.mpf(1), iv_hi(res))
        return iv.mpf([lo, hi])


def iv_erf(z_iv):
    """Rigorous enclosure of erf([a, b]) for 0 <= a <= b using monotonicity of erf."""
    assert iv_lo(z_iv) >= 0
    lo_iv = iv_erf_point(iv_lo(z_iv))
    hi_iv = iv_erf_point(iv_hi(z_iv))
    return iv.mpf([iv_lo(lo_iv), iv_hi(hi_iv)])


def eval_antideriv_iv(Gamma_P, S_P, z_iv):
    """Evaluate I_P(Z) = Gamma_P * erf(Z) - (2/sqrt(pi)) * Z * S_P(Z^2) * e^{-Z^2} in mpmath.iv."""
    u = z_iv * z_iv
    # Horner evaluation of S_P(u) in mpmath.iv
    acc = iv.mpf(0)
    for c in reversed(S_P):
        acc = acc * u + frac_to_iv(c)
    g_iv = frac_to_iv(Gamma_P)
    return g_iv * iv_erf(z_iv) - (iv.mpf(2) / iv.sqrt(iv.pi)) * z_iv * acc * iv.exp(-u)


# ==============================================================================
# 4. Self-test iv_erf against mpmath.erf
# ==============================================================================

def verify_iv_erf():
    test_pts = [mp.mpf(s) for s in ['0', '0.01', '0.5', '1', '2.5', '5', '10', '15', '17.9', '18.1', '20', '30']]
    max_width = mp.mpf(0)
    for x in test_pts:
        enc = iv_erf(iv.mpf(x))
        ref = mp.erf(x)
        assert iv_lo(enc) <= ref <= iv_hi(enc), f"iv_erf enclosure failed at x={x}: {enc} vs {ref}"
        w = iv_hi(enc) - iv_lo(enc)
        if w > max_width:
            max_width = w
    print(f"[PASS] iv_erf self-test across {len(test_pts)} points in [0, 30]; max interval width = {mp.nstr(max_width, 5)}")


# ==============================================================================
# 5. Full Sturm + mpmath.iv Certification Pipeline for a Rational Laguerre Witness
# ==============================================================================

def certify_witness(name, A_num, A_den, c_str_list, do_quad_crosscheck=True):
    D = len(c_str_list) - 1
    c_q = [Fraction(s) for s in c_str_list]
    L_basis = build_laguerre_basis_exact(D)

    # Exact rational polynomials P(v) and Q(w)
    P_q = [Fraction(0)]
    Q_q = [Fraction(0)]
    for k in range(D + 1):
        P_q = poly_add(P_q, poly_scale(L_basis[k], c_q[k]))
        Q_q = poly_add(Q_q, poly_scale(L_basis[k], ((-1) ** k) * c_q[k]))

    # Exact F(0) = P(0)
    F0_q = P_q[0]
    assert F0_q > 0

    # Exact self-certified symbolic antiderivatives
    Gamma_P, S_P = build_exact_antiderivative(P_q)
    Gamma_Q, S_Q = build_exact_antiderivative(Q_q)

    # Exact Sturm global root isolation on ALL of (0, +inf)!
    chain_P, rts_P, signs_P = isolate_all_positive_roots(P_q)
    chain_Q, rts_Q, signs_Q = isolate_all_positive_roots(Q_q)

    # Rigorous enclosure of w_cut = 2*pi in Q (exact rational bracket [q_lo, q_hi] around 2*pi)
    two_pi_iv = iv.mpf(2) * iv.pi
    scale_10 = 10 ** 50
    q_lo = Fraction(int(mp.floor(iv_lo(two_pi_iv) * scale_10)), scale_10)
    q_hi = Fraction(int(mp.ceil(iv_hi(two_pi_iv) * scale_10)), scale_10)
    assert iv_hi(frac_to_iv(q_lo)) < iv_lo(two_pi_iv) and iv_hi(two_pi_iv) < iv_lo(frac_to_iv(q_hi))

    # Certify via Sturm that Q has ZERO roots in [q_lo, q_hi] (strict separation from 2*pi!)
    assert poly_eval_int_sign(chain_Q[0], q_lo) != 0
    assert poly_eval_int_sign(chain_Q[0], q_hi) != 0
    assert sturm_variations(chain_Q, q_lo) - sturm_variations(chain_Q, q_hi) == 0

    # Partition roots of Q into those < 2*pi and those > 2*pi
    rts_Q_tail = []
    idx_cut = 0
    for j, (lo, hi) in enumerate(rts_Q):
        if hi < q_lo:
            idx_cut = j + 1
        elif lo > q_hi:
            rts_Q_tail.append((lo, hi))
        else:
            raise AssertionError("Root of Q intersects [q_lo, q_hi] around 2*pi!")
    # Sign of Q on [2*pi, first tail root] is signs_Q[idx_cut]
    assert poly_eval_int_sign(chain_Q[0], q_hi) == signs_Q[idx_cut]
    tail_signs_Q = signs_Q[idx_cut:]
    assert len(tail_signs_Q) == len(rts_Q_tail) + 1

    # --- Compute ||F||_1 in true directed-rounding mpmath.iv ---
    L1_iv = iv.mpf(signs_P[-1]) * frac_to_iv(Gamma_P)
    for i, (lo, hi) in enumerate(rts_P):
        v_iv = iv.mpf([iv_lo(frac_to_iv(lo)), iv_hi(frac_to_iv(hi))])
        z_iv = iv.sqrt(v_iv / iv.mpf(2))
        I_zi = eval_antideriv_iv(Gamma_P, S_P, z_iv)
        L1_iv = L1_iv + iv.mpf(signs_P[i] - signs_P[i + 1]) * I_zi
    assert iv_lo(L1_iv) > 0

    # --- Compute int_{|t|>=1} Fhat(t)_+ dt in true directed-rounding mpmath.iv ---
    W_pts_iv = [iv.sqrt(iv.pi)]
    for (lo, hi) in rts_Q_tail:
        w_iv = iv.mpf([iv_lo(frac_to_iv(lo)), iv_hi(frac_to_iv(hi))])
        W_pts_iv.append(iv.sqrt(w_iv / iv.mpf(2)))

    I_vals_Q = [eval_antideriv_iv(Gamma_Q, S_Q, w_z) for w_z in W_pts_iv] + [frac_to_iv(Gamma_Q)]
    tail_pos_iv = iv.mpf(0)
    for j, sgn in enumerate(tail_signs_Q):
        seg = I_vals_Q[j + 1] - I_vals_Q[j]
        if sgn == 1:
            assert iv_lo(seg) >= 0, f"Positive segment has negative lower bound: {seg}"
            tail_pos_iv = tail_pos_iv + seg
        else:
            assert iv_hi(seg) <= 0, f"Negative segment has positive upper bound: {seg}"

    # --- Compute certified C^+(A) and 1/C^+(A) in mpmath.iv ---
    A_iv = iv.mpf(A_num) / iv.mpf(A_den)
    F0_iv = frac_to_iv(F0_q)
    num_iv = F0_iv - A_iv * tail_pos_iv
    assert iv_lo(num_iv) > 0
    Cplus_iv = num_iv / L1_iv
    invC_iv = L1_iv / num_iv

    # --- Optional independent numerical cross-check (Fourier transform + raw scipy quad) ---
    ft_err = None
    quad_diff = None
    if do_quad_crosscheck:
        import numpy as np
        from scipy.integrate import quad
        P_fl = [float(c) for c in P_q]
        Q_fl = [float(c) for c in Q_q]

        def eval_poly_fl(coeffs, u):
            acc = 0.0
            for c in reversed(coeffs):
                acc = acc * u + c
            return acc

        def F_fl(x):
            return eval_poly_fl(P_fl, 2.0 * np.pi * x * x) * np.exp(-np.pi * x * x)

        def Fh_fl(t):
            return eval_poly_fl(Q_fl, 2.0 * np.pi * t * t) * np.exp(-np.pi * t * t)

        ft_errs = []
        for t_test in [0.7, 1.35, 2.8]:
            ft_num, _ = quad(lambda x: 2.0 * F_fl(x) * np.cos(2.0 * np.pi * x * t_test), 0.0, 12.0, limit=300, epsabs=1e-12, epsrel=1e-12)
            ft_errs.append(abs(ft_num - Fh_fl(t_test)))
        ft_err = max(ft_errs)

        L1_q, _ = quad(lambda x: 2.0 * abs(F_fl(x)), 0.0, 12.0, limit=600, epsabs=1e-12, epsrel=1e-12)
        tp_q, _ = quad(lambda t: 2.0 * max(Fh_fl(t), 0.0), 1.0, 12.0, limit=600, epsabs=1e-12, epsrel=1e-12)
        C_q = (F_fl(0.0) - (A_num / A_den) * tp_q) / L1_q
        quad_diff = abs(C_q - float(iv_lo(Cplus_iv)))

    L1_lo_s, L1_hi_s = fmt_lo(iv_lo(L1_iv), 40), fmt_hi(iv_hi(L1_iv), 40)
    tp_lo_s, tp_hi_s = fmt_lo(iv_lo(tail_pos_iv), 40), fmt_hi(iv_hi(tail_pos_iv), 40)
    Cp_lo_s, Cp_hi_s = fmt_lo(iv_lo(Cplus_iv), 40), fmt_hi(iv_hi(Cplus_iv), 40)
    iC_lo_s, iC_hi_s = fmt_lo(iv_lo(invC_iv), 40), fmt_hi(iv_hi(invC_iv), 40)
    Cp_lo20 = fmt_lo(iv_lo(Cplus_iv), 20)
    iC_hi20 = fmt_hi(iv_hi(invC_iv), 20)

    # Self-verify every serialized decimal encloses the true binary interval
    assert mp.mpf(L1_lo_s) <= iv_lo(L1_iv) and iv_hi(L1_iv) <= mp.mpf(L1_hi_s)
    assert mp.mpf(tp_lo_s) <= iv_lo(tail_pos_iv) and iv_hi(tail_pos_iv) <= mp.mpf(tp_hi_s)
    assert mp.mpf(Cp_lo_s) <= iv_lo(Cplus_iv) and iv_hi(Cplus_iv) <= mp.mpf(Cp_hi_s)
    assert mp.mpf(iC_lo_s) <= iv_lo(invC_iv) and iv_hi(invC_iv) <= mp.mpf(iC_hi_s)
    assert mp.mpf(Cp_lo20) <= iv_lo(Cplus_iv) and iv_hi(invC_iv) <= mp.mpf(iC_hi20)

    print(f"\n==================== CERTIFIED: {name} (A = {A_num}/{A_den}, D = {D}) ====================")
    print(f"  P(v) exact degree = {len(P_q)-1}, squarefree = TRUE, total positive roots on (0,+inf) = {len(rts_P)}")
    print(f"  Q(w) exact degree = {len(Q_q)-1}, squarefree = TRUE, total positive roots on (0,+inf) = {len(rts_Q)} ({len(rts_Q_tail)} in (2*pi,+inf))")
    print(f"  F(0)          = {str(F0_q)}")
    print(f"  ||F||_1      in [{L1_lo_s}, {L1_hi_s}]  (bin width {mp.nstr(iv_hi(L1_iv) - iv_lo(L1_iv), 5)})")
    print(f"  I_+(Fhat)    in [{tp_lo_s}, {tp_hi_s}]  (bin width {mp.nstr(iv_hi(tail_pos_iv) - iv_lo(tail_pos_iv), 5)})")
    print(f"  J(F)         in [{Cp_lo_s}, {Cp_hi_s}]  (witness ratio enclosure)")
    print(f"  1/J(F)       in [{iC_lo_s}, {iC_hi_s}]  (witness reciprocal enclosure)")
    print(f"  >>> RIGOROUS GLOBAL LOWER BOUND: C^+({A_num}/{A_den}) >= {Cp_lo20}")
    print(f"  >>> RIGOROUS GLOBAL UPPER BOUND: 1/C^+({A_num}/{A_den}) <= {iC_hi20}")
    if do_quad_crosscheck:
        print(f"  [Cross-check] max FT quad err = {ft_err:.3e}, raw quad |J_quad - J_iv| = {quad_diff:.3e}")

    return {
        "name": name,
        "A_num": A_num,
        "A_den": A_den,
        "D": D,
        "n_roots_F": len(rts_P),
        "n_roots_Fhat_all": len(rts_Q),
        "n_roots_Fhat_tail": len(rts_Q_tail),
        "roots_F_approx": [float((lo + hi) / 2) for lo, hi in rts_P],
        "roots_Fhat_tail_approx": [float((lo + hi) / 2) for lo, hi in rts_Q_tail],
        "F0": str(F0_q),
        "L1_lo": L1_lo_s,
        "L1_hi": L1_hi_s,
        "tail_pos_lo": tp_lo_s,
        "tail_pos_hi": tp_hi_s,
        "witness_J_lo": Cp_lo_s,
        "witness_J_hi": Cp_hi_s,
        "witness_invJ_lo": iC_lo_s,
        "witness_invJ_hi": iC_hi_s,
        "Cplus_lower_bound": Cp_lo_s,
        "invC_upper_bound": iC_hi_s,
        "Cplus_lower_bound_20": Cp_lo20,
        "invC_upper_bound_20": iC_hi20,
        "ft_crosscheck_err": ft_err,
        "quad_crosscheck_diff": quad_diff,
    }


def fmt_lo(x_mpf, digits: int = 40) -> str:
    """Format an exact decimal string strictly <= x_mpf (verified back in mp.mpf)."""
    from decimal import Decimal, ROUND_FLOOR, localcontext
    val = mp.mpf(x_mpf)
    if val == 0:
        return "0"
    raw = mp.nstr(val, max(digits + 30, 80))
    with localcontext() as ctx:
        ctx.prec = max(digits + 40, 100)
        d = Decimal(raw)
        exp = d.adjusted() - (digits - 1)
        q = Decimal(10) ** exp
        d_lo = d.quantize(q, rounding=ROUND_FLOOR)
        while mp.mpf(str(d_lo)) > val:
            d_lo -= q
    assert mp.mpf(str(d_lo)) <= val
    return format(d_lo, 'f') if abs(exp) < 40 else str(d_lo)


def fmt_hi(x_mpf, digits: int = 40) -> str:
    """Format an exact decimal string strictly >= x_mpf (verified back in mp.mpf)."""
    from decimal import Decimal, ROUND_CEILING, localcontext
    val = mp.mpf(x_mpf)
    if val == 0:
        return "0"
    raw = mp.nstr(val, max(digits + 30, 80))
    with localcontext() as ctx:
        ctx.prec = max(digits + 40, 100)
        d = Decimal(raw)
        exp = d.adjusted() - (digits - 1)
        q = Decimal(10) ** exp
        d_hi = d.quantize(q, rounding=ROUND_CEILING)
        while mp.mpf(str(d_hi)) < val:
            d_hi += q
    assert mp.mpf(str(d_hi)) >= val
    return format(d_hi, 'f') if abs(exp) < 40 else str(d_hi)


def main():
    parser = argparse.ArgumentParser(description="Sturm + 120-dps mpmath.iv Fourier witness certifier.")
    parser.add_argument("--write", action="store_true", help="Write certified output JSON to scripts/data/certificates.json")
    args = parser.parse_args()

    verify_iv_erf()
    with open(DATA_DIR / "witnesses.json") as f:
        witnesses = json.load(f)

    cert_results = {}
    for key in ["lw31_A_3_D40", "bourgain_336_109", "bourgain_336_109_D32", "vdc_96_31", "iwaniec82_36_11", "mv_4_1"]:
        w = witnesses[key]
        c_list = w.get("c_6dec") or w.get("c_7dec") or w.get("c_str")
        cert_results[key] = certify_witness(key, w["A_num"], w["A_den"], c_list, do_quad_crosscheck=(w["D"] <= 24))

    if args.write:
        out_path = DATA_DIR / "certificates.json"
        with open(out_path, "w") as f:
            json.dump(cert_results, f, indent=2)
        print(f"\nALL CERTIFICATES PASSED AND SAVED TO {out_path}!")
    else:
        print("\nALL CERTIFICATES PASSED (read-only verify mode; pass --write to update scripts/data/certificates.json)!")


if __name__ == "__main__":
    main()
