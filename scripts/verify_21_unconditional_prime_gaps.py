#!/usr/bin/env python3
"""Replay the exact exponent arithmetic and counterexamples used in Paper 21."""

import argparse
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import inf, lcm, nextafter
from pathlib import Path
import subprocess

if not __debug__:
    raise SystemExit("Run this verifier without -O so that assertions are enabled.")

HALF = Q(1, 2)
QUARTER = Q(1, 4)
ONE = Q(1)
POWERS = 80
SCALE = 2 * lcm(*range(1, POWERS + 1))


def exponent_translations():
    # A monomial T^b N^c V^d becomes b*tau + (c+d)*a - d*w.
    catalogs = {
        "Huxley": (
            [(0, 2, -2), (1, 4, -6)],
            [(0, 0, 2), (1, -2, 6)],
        ),
        "Jutila (k=3)": (
            [(0, 2, -2), (1, Q(10, 3), Q(-16, 3)), (1, 18, -24)],
            [(0, 0, 2), (1, -2, Q(16, 3)), (1, -6, 24)],
        ),
        "Guth–Maynard (Theorem 1.1)": (
            [(0, 2, -2), (0, Q(18, 5), -4), (1, Q(12, 5), -4)],
            [(0, 0, 2), (0, Q(-2, 5), 4), (1, Q(-8, 5), 4)],
        ),
        "Chen–Gupta–Li (Theorem 1.1, q=1)": (
            [(0, 2, -2), (HALF, 3, -4), (1, 2, -4), (1, Q(12, 5), -4)],
            [(0, 0, 2), (HALF, -1, 4), (1, -2, 4), (1, Q(-8, 5), 4)],
        ),
        "Zeta moments": (
            [(1, 2, -4), (2, 6, -12)],
            [(1, -2, 4), (2, -6, 12)],
        ),
    }
    for source, (monomials, expected) in catalogs.items():
        assert [(b, c + d, -d) for b, c, d in monomials] == expected, source
        for b, c, d in expected:
            assert d > 0 and c <= 0 and 1 + 2 * Q(c, d) >= 0, source
    # Prop. 12.1 has a mixed tau*sigma term. Compare coefficients in (tau,a,aw,tau*w/a).
    assert (Q(9, 5)-6, Q(-14, 5)+12, -12, 6) == (Q(-21, 5), Q(46, 5), -12, 6)
    for a, nu in product((Q(5, 12), Q(9, 20), HALF), (0, Q(7, 30), Q(3, 10))):
        sigma = 1 - nu
        assert HALF * (6 * sigma - Q(21, 5)) + a * (Q(46, 5) - 12 * sigma) == (
            Q(9, 5) * HALF - Q(14, 5) * a + (12*a - 6*HALF) * nu
        )
    for k in (1, 3, POWERS):
        for a, t in product((Q(1, 4), Q(7, 16)), (Q(1, 200), HALF)):
            for monomials, exponents in catalogs.values():
                for (b, c, d), (_, offset, slope) in zip(monomials, exponents):
                    w = (t - b * HALF - offset * k * a) / (slope * k)
                    assert b * HALF + c * k * a + d * k * (a-w) == t
                    assert 2*w-a == (2*(t-b*HALF)/(slope*k) -
                                     (1+2*Q(offset, slope))*a)
    # The length terms cancel when the two moment bounds and Bourgain are expressed in 2w-z.
    assert 1 + 2 * Q(-2, 4) == 1 + 2 * Q(-6, 12) == 0
    assert -2 * Q(13, 84) == Q(-13, 42)
    a, nu, t = Q(5, 12), QUARTER, HALF
    huxley = max(2*a*nu, t+a*(6*nu-2))
    gm = max(2*a*nu, a*(4*nu-Q(2, 5)), t+a*(4*nu-Q(8, 5)))
    cgl = max(2*a*nu, t/2+a*(4*nu-1), t+a*(4*nu-Q(8, 5)))
    assert cgl <= gm < huxley


def tiny_slopes():
    assert SCALE == (3516486066613672 << 64) + 305272273995966848
    terms = [0] + [SCALE // (2*k) for k in range(1, POWERS + 1)]
    assert all(terms[k] * (2*k) == SCALE for k in range(1, POWERS + 1))
    # A Huxley diagonal at the upper time edge implies the entire continuous inequality.
    edge = Q(1, 200)
    for a, t in product((QUARTER + edge, Q(5, 12)), (0, edge/2, edge)):
        assert (t-HALF+2*a)/6 >= t/2
    # Enumerate ordered multisets with branch bounds in integer units. Record the closest
    # strict undershoot to each threshold used by the direct and sparse strategies.
    for count, threshold in ((6, ONE), (5, HALF), (5, Q(3, 4)), (4, QUARTER)):
        closest = [int(threshold * SCALE)]

        def visit(left, first, difference):
            if difference <= 0:
                return
            closest[0] = min(closest[0], difference)
            if left:
                for k in range(first, POWERS + 1):
                    if left * terms[k] < difference - closest[0]:
                        break
                    visit(left-1, k, difference-terms[k])

        visit(count, 1, int(threshold * SCALE))
        gap = Q(closest[0], SCALE)
        assert gap > 0
        print(f"tiny-t: up to {count} powers, threshold {threshold}, strict undershoot {gap}")


def unit_simplex(box):
    return sum(a for a, _ in box) <= 1 <= sum(b for _, b in box)


def boundary_witnesses():
    requested = tuple((Q(a), Q(b)) for a, b in (
        (".400", ".405"), (".295", ".300"), (".195", ".200"), (".095", ".105")
    ))
    assert unit_simplex(requested)
    assert unit_simplex(requested[:2] + ((Q(".30"), Q(".31")),))
    assert not unit_simplex(requested[:3])
    assert unit_simplex(((HALF, HALF), (HALF, HALF)))
    # An ordered interior point of the odd child reached by the earlier grid.
    reached = ((Q(".4130746646933"), Q(".41366199804")),
               (Q(".2932586619733"), Q(".29384599532")),
               (Q(".2907549730907"), Q(".29384599532")))
    point = (Q(".4135"), Q(".2937"), Q(".2928"))
    assert point[0] > point[1] > point[2] and sum(point) == 1
    assert all(lo < a < hi for a, (lo, hi) in zip(point, reached))
    assert sum(lo for lo, _ in reached) + reached[-1][0] > 1
    assert unit_simplex(reached)
    a = float.fromhex("0x1.999999999999dp-4")
    b = nextafter(a, inf)
    assert 1/a == 1/b and 1/Q(a) - 1/Q(b) > 0
    assert nextafter(1/a, inf) - nextafter(1/b, -inf) > 0
    current = 0.05
    while current < 0.5 - 1e-12:
        last = min(current + 1/800, 0.5)
        current += 1/800
    assert HALF - Q(last) == Q(93, 2**54)
    # For 2 <= u <= 3 the logarithmic expression is bounded by the tangent
    # bound at u = 1+1/M, M=71/125. This is equivalent to log(1/M) <= M.
    m = Q(71, 125)
    for q, bound in ((1/m, m), (Q(7, 4), Q(4, 7))):
        v = (q-1)/(q+1)
        n = 16
        approximation = 2 * sum(v**(2*j+1)/(2*j+1) for j in range(n))
        tail = 2*v**(2*n+1)/((2*n+1)*(1-v*v))
        assert approximation + tail < bound


def initial_terms():
    # These are the limiting log_x lengths. Strict inequalities persist under
    # Information 4.15, including for the endpoint p<2*sqrt(x).
    transition = Q(12, 25)
    for rho in (Q(49, 1000), Q(1, 20)):
        delta = Q(1, 10000)
        cutoff = rho - delta
        target_b = HALF-rho + delta/4
        cap_b = HALF-delta/4
        cap_c = QUARTER+rho-delta/4
        # Both greedy insertions failing would force total exponent > 1+delta/2.
        assert QUARTER+cap_b+cap_c-cutoff == 1+delta/2
        # n=0, or n=1 below the Heath–Brown endpoint range.
        assert 0 < cutoff < transition < cap_b
        assert 1-QUARTER-cutoff > target_b > HALF-rho
        assert target_b+cutoff < cap_b
        # No zeta: two long products and an unused bounded R_i.
        assert transition > target_b
        assert 1-HALF-cutoff > target_b
        # One zeta near p ~ sqrt(x): a maximal packing has at most four
        # parts. Its largest part is at least p/4, while the rest fits B.
        assert 5*QUARTER/2 > HALF
        assert HALF-transition/4 < cap_b
        assert QUARTER < cap_c
        # When the one zeta comes from the decomposition of p, use H for C.
        assert HALF-QUARTER < cap_b
        assert 1-transition-QUARTER-cutoff > 0  # endpoint cutoff is below p
        # Raw prime times unrestricted cofactor near sqrt(x). The d terms
        # cancel between the classical mean value and the zeta fourth moment.
        edge = Q(9, 20)
        for t, d in product((Q(0), edge, HALF), (Q(0), Q(1, 50))):
            w_p = (t-d)/2
            w_h = t/4+Q(1, 8)+d/2
            assert w_p+w_h == 3*t/4+Q(1, 8)
            if t <= edge:
                assert w_p+w_h-t >= Q(1, 80)
            if t >= edge:
                assert w_p+w_h-(t+HALF-rho)/2 >= rho/2-Q(1, 80) > 0


def upstream_witnesses(source):
    if source is not None:
        raw = source.read_bytes()
        assert sha256(raw).hexdigest() == (
            "791ed7988dd71a6a29c504b5deca2fb2e7521fda73444aa97e1a4192dc0761f5"
        )
        assert b"w.push_back(0.75 + EPS - miSum);" in raw
        start = raw.index(b"bool okHZeta")
        assert b"j < n" in raw[start:raw.index(b"return false;", start)]
    rho, eps = Q(".07"), Q("1e-9")

    def assignments(lengths):
        for bits in product((0, 1), repeat=len(lengths)):
            b = sum(x for x, bit in zip(lengths, bits) if not bit)
            c = sum(x for x, bit in zip(lengths, bits) if bit)
            yield b, c

    def admissible(lengths):
        return any(b < HALF-eps and c < QUARTER+rho-eps
                   for b, c in assignments(lengths))

    p, q = Q(".35"), Q(".20")
    omitted = Q(".75") + eps - p - q
    assert admissible((p, q)) and not admissible((p, q, omitted))

    def cutoff(caps):
        if sum(caps) > Q(".75")-eps:
            return -1
        allowed = [rho-eps if c < QUARTER else QUARTER+rho-c-eps
                   for b, c in assignments(caps) if b < HALF-eps and c <= QUARTER+rho-eps]
        return max(allowed, default=-1)

    p, q = rho+Q(566, 3000), rho+Q(525, 3000)
    caps = (p+Q(1, 3000), q+Q(1, 3000))
    assert cutoff(caps + (caps[-1],)) > eps
    assert cutoff(caps + (q+Q(1, 400),)) == -1

    p, q = rho+Q(742, 3000), rho+Q(345, 3000)
    caps = (p+Q(1, 3000), q+Q(1, 3000))
    tick = Q(1, 400)
    second = cutoff(caps + (q+tick,))
    lower = q - 74*tick
    assert cutoff(caps + (caps[-1],)) > eps
    assert second == Q(7, 3000)-eps and lower == 0 < second < lower+tick
    print("upstream: omitted-factor, invalid-cutoff, and lower-clipping witnesses reproduced")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="audit the pinned ancillary C++ source")
    parser.add_argument("--checker", type=Path, help="also replay the compiled outward checker")
    parser.add_argument("--replay", action="store_true", help="run both full loss ledgers")
    args = parser.parse_args()
    if args.replay and args.checker is None:
        parser.error("--replay requires --checker")
    exponent_translations()
    tiny_slopes()
    boundary_witnesses()
    initial_terms()
    upstream_witnesses(args.upstream)
    if args.checker:
        checker = str(args.checker.resolve())
        subprocess.run([checker, "--self-test"], check=True)
        if args.replay:
            for rho, outer in (("49", "750"), ("50", "800")):
                run = subprocess.run(
                    [checker, rho, outer, "350"], capture_output=True, text=True, check=False
                )
                print(run.stdout, end="")
                assert run.returncode == 0, f"loss ledger for rho={rho} failed"
                result = dict(pair.split("=") for pair in run.stdout.split())
                assert result["exponent"] == f"{500+int(rho)}/1000"
                exact_upper = Q(float.fromhex(result["exact_upper_loss"]))
                assert 0 < exact_upper < 1 and Q(result["margin_lower"]) > 0
    print("Paper 21 exact checks passed.")


if __name__ == "__main__":
    main()
