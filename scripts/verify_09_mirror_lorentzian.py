#!/usr/bin/env python3
"""Reproducible verification for Breakthrough 09:
Pronic Mirror Duality, Lorentzian Hyperbolic Layer Phase Transition at sqrt(2) - 1,
and the Quadratic Jacobsthal Obstruction on I_n = (n^2, (n+1)^2).
"""

from collections import Counter
from math import gcd, isqrt, log, sqrt

if not __debug__:
    raise SystemExit("Run without Python optimization (-O / PYTHONOPTIMIZE) so assertions are active.")

EULER_GAMMA = 0.577215664901532860606512090082402431
C_L_EXACT = 2.0 * (sqrt(2.0) - 2.0 + EULER_GAMMA + log(sqrt(2.0) - 1.0))


def is_prime(m: int) -> bool:
    if m < 2:
        return False
    if m % 2 == 0:
        return m == 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            return False
        d += 2
    return True


def prime_factors(m: int) -> list[int]:
    facs = []
    d = 2
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        facs.append(m)
    return facs


def divisors(m: int) -> list[int]:
    small, large = [], []
    for d in range(1, isqrt(m) + 1):
        if m % d == 0:
            small.append(d)
            if d * d != m:
                large.append(m // d)
    return small + large[::-1]


def mirror(n: int, m: int) -> int:
    return 2 * n * n + 2 * n + 1 - m


def phase_threshold(n: int) -> int:
    """Exact threshold b0(n) = min {a >= 2 : a * (a + 2n + 1) >= n^2}."""
    b0 = max(2, isqrt(2 * n * n) - n)
    while b0 * (b0 + 2 * n + 1) < n * n:
        b0 += 1
    while b0 > 2 and (b0 - 1) * (b0 + 2 * n) >= n * n:
        b0 -= 1
    return b0


def occupied_layers_formula(n: int) -> tuple[int, int]:
    """Closed exact formula for L(n) for n >= 2, returning (b0, L(n))."""
    b0 = phase_threshold(n)
    n2 = n * n
    n2_2n = n2 + 2 * n
    merged = b0 + n2_2n // b0 - 2 * n
    islands = sum(n2_2n // a - n2 // a for a in range(2, b0))
    return b0, merged + islands


def verify_mirror_duality(limit: int = 200) -> None:
    print("=== 1. Pronic Mirror Duality & Sharp GCD Law (n <= 200) ===")
    equalities = []
    records = []
    for n in range(1, limit + 1):
        P = n * (n + 1)
        C = 2 * P + 1
        assert C == n * n + (n + 1) ** 2

        best_D, best_k = 1, 1
        for k in range(1, 2 * n + 1):
            m = n * n + k
            ms = mirror(n, m)
            assert n * n < ms < (n + 1) ** 2
            assert mirror(n, ms) == m
            assert m + ms == C
            assert m * ms == P * P + k * (2 * n + 1 - k)
            g = gcd(m, ms)
            assert g == gcd(C, abs(2 * k - (2 * n + 1)))
            for p in prime_factors(g):
                assert p % 4 == 1
            c = 2 * n - g
            assert g <= 2 * n - 1
            assert 2 * n <= (c + 1) * (c + 2)
            if k <= n and g > best_D:
                best_D, best_k = g, k

            # Biquadratic splitting check for primes p | m, p nmid n(n+1)
            for p in prime_factors(m):
                if P % p != 0:
                    assert p > 2
                    assert pow((-k) % p, (p - 1) // 2, p) == 1
                    assert pow((2 * n + 1 - k) % p, (p - 1) // 2, p) == 1

        # Exact divisor pair-count check for all d | C(n)
        for d in divisors(C):
            cnt = sum(1 for k in range(1, n + 1) if gcd(n * n + k, mirror(n, n * n + k)) % d == 0)
            assert cnt == ((2 * n - 1) // d + 1) // 2

        # Fermat mirror slice compositeness check
        if n >= 2:
            for t in range(1, min(isqrt(2 * n), n - 1) + 1):
                val = mirror(n, n * n + t * t)
                assert val == (n + 1 - t) * (n + 1 + t)
                assert not is_prime(val)

        # Next-level pronic layer r = 1 identity
        if n >= 2:
            mirror_prods = {m * mirror(n, m) for m in range(n * n + 1, n * n + n + 1)}
            pronic_r1 = set()
            for d in range(1, 2 * P + 1, 2):
                val4 = (2 * P + 1) ** 2 - d * d
                if 4 * P * P < val4 <= 4 * (P * P + 2 * P) and d + 4 <= 2 * P + 1:
                    pronic_r1.add(val4 // 4)
            assert mirror_prods == pronic_r1

        c_best = 2 * n - best_D
        is_eq = 2 * n == (c_best + 1) * (c_best + 2)
        if is_eq:
            equalities.append((n, best_D, c_best, best_k, C))
        if best_D > 1 and (not records or best_D > records[-1][1]):
            records.append((n, best_D, c_best, best_k, C, is_eq))

    print(f"Verified all mirror identities, sharp GCD bound, pair-count law,")
    print(f"biquadratic splitting, and Fermat slice for 1 <= n <= {limit}, plus I_P(n) layer-1 law for 2 <= n <= {limit}.")
    print(f"Exact equality instances 2n = (c+1)(c+2) for n <= {limit} ({len(equalities)} total):")
    print("  n    D    c   k      C(n)   C(n)/D")
    for n, D, c, k, C in equalities:
        print(f"  {n:3d}  {D:3d}  {c:2d}  {k:2d}  {C:7d}   {C // D:5d}")
    print(f"Record max mirror GCD values for n <= {limit}:")
    print("  n    D    c   k      C(n)   Equality?")
    for n, D, c, k, C, is_eq in records:
        print(f"  {n:3d}  {D:3d}  {c:2d}  {k:2d}  {C:7d}   {'YES' if is_eq else 'no'}")


def verify_lorentzian_layers() -> None:
    print("\n=== 2. Lorentzian Hyperbolic Layers & sqrt(2) - 1 Phase Transition ===")
    # Exhaustive check of bijection (forward + independent shell enumeration + inverse),
    # layer-size bound, layer r=2, and exact formula L(n) for n <= 400.
    total_pairs_checked = 0
    for n in range(2, 401):
        n2 = n * n
        n2_2n = n2 + 2 * n
        layers: dict[int, list[int]] = {}
        forward_shell: set[tuple[int, int]] = set()
        for a in range(2, n + 1):
            b_lo = n2 // a + 1
            b_hi = n2_2n // a
            for b in range(b_lo, b_hi + 1):
                assert a <= b and n2 < a * b <= n2_2n
                r = a + b - 2 * n
                d = b - a
                assert r >= 1 and d >= 1 and d + 4 <= 2 * n + r and (r + d) % 2 == 0
                assert (2 * n + r) ** 2 - d * d == 4 * a * b
                assert ((2 * n + r - d) // 2, (2 * n + r + d) // 2) == (a, b)
                layers.setdefault(r, []).append(d)
                forward_shell.add((r, d))
                total_pairs_checked += 1

        # Independently enumerate LorentzShell(n) directly from (r, d) constraints
        # for 2 <= n <= 120 and confirm exact set equality + inverse round-trip.
        if n <= 120:
            r_max = 2 + n2_2n // 2 - 2 * n
            direct_shell: set[tuple[int, int]] = set()
            for r in range(1, r_max + 1):
                s_val = 2 * n + r
                s2 = s_val * s_val
                # Need 4*n2 < s2 - d^2 <= 4*n2_2n, i.e., s2 - 4*n2_2n <= d^2 < s2 - 4*n2
                lo_sq = max(1, s2 - 4 * n2_2n)
                hi_sq = s2 - 4 * n2 - 1
                d_lo = isqrt(lo_sq - 1) + 1
                d_hi = min(s_val - 4, isqrt(hi_sq))
                if d_lo <= d_hi:
                    if (d_lo + r) % 2 != 0:
                        d_lo += 1
                    for d in range(d_lo, d_hi + 1, 2):
                        assert 4 * n2 < s2 - d * d <= 4 * n2_2n
                        a_inv = (s_val - d) // 2
                        b_inv = (s_val + d) // 2
                        assert 2 <= a_inv <= b_inv and n2 < a_inv * b_inv <= n2_2n
                        assert (a_inv + b_inv - 2 * n, b_inv - a_inv) == (r, d)
                        direct_shell.add((r, d))
            assert direct_shell == forward_shell, (n, len(direct_shell), len(forward_shell))

        s = isqrt(2 * n)
        for r, ds in layers.items():
            assert len(ds) <= s, (n, r, len(ds), s)

        if n >= 3:
            r2_prods = {((2 * n + 2) ** 2 - d * d) // 4 for d in layers.get(2, [])}
            fermat_mirrors = {mirror(n, n * n + t * t) for t in range(1, s + 1)}
            assert len(layers.get(2, [])) == s
            assert r2_prods == fermat_mirrors

        b0, L_form = occupied_layers_formula(n)
        assert len(layers) == L_form, (n, len(layers), L_form, b0)

        # Verify contiguous block [1, rowHi(b0)] and strict disjointness below b0
        hi_b0 = b0 + n2_2n // b0 - 2 * n
        for r in range(1, hi_b0 + 1):
            assert r in layers
        for a in range(2, b0):
            lo_a = a + n2 // a + 1 - 2 * n
            hi_next = (a + 1) + n2_2n // (a + 1) - 2 * n
            assert hi_next < lo_a

    print(
        f"Exhaustively verified bijection (forward + inverse for 2 <= n <= 120, "
        f"{total_pairs_checked:,} pairs through n = 400), |layer r| <= floor(sqrt(2n)),"
    )
    print("layer r=2 = Fermat mirrors, phase-transition merge/disjointness, and exact formula L(n).")

    # Multiplicity check for 2 <= n <= 100
    print("\n=== 3. Lorentzian Multiplicity Law: #{layers containing m} = d(m)/2 - 1 ===")
    mult_samples = {}
    for n in range(2, 101):
        dist = Counter()
        for m in range(n * n + 1, (n + 1) ** 2):
            ls = {a + m // a - 2 * n for a in range(2, n + 1) if m % a == 0}
            d_m = len(divisors(m))
            assert len(ls) == d_m // 2 - 1
            dist[len(ls)] += 1
        if n in (10, 25, 50, 100):
            mult_samples[n] = dist
    print("Verified #{layers containing m} = d(m)/2 - 1 for every m in I_n, 2 <= n <= 100.")
    print("  n   |I_n|  mult=0 (primes)  mult=1 (semiprimes/p^3)  mult>=2  max_mult  total_pairs")
    for n in (10, 25, 50, 100):
        dist = mult_samples[n]
        c0 = dist[0]
        c1 = dist[1]
        c2p = sum(v for k, v in dist.items() if k >= 2)
        mmax = max(dist)
        tot = sum(k * v for k, v in dist.items())
        print(f"  {n:3d}  {2*n:5d}  {c0:15d}  {c1:23d}  {c2p:7d}  {mmax:8d}  {tot:11d}")

    # Asymptotic check up to n = 10^6
    print(f"\n=== 4. Asymptotic Law for L(n) up to n = 10^6 (c_L = {C_L_EXACT:.12f}) ===")
    print("        n       b0   b0/n        L(n)   (L(n)-2n ln n)/n       delta_c   err / n^(2/3)")
    for n in [10, 50, 100, 500, 1000, 5000, 10_000, 50_000, 100_000, 500_000, 1_000_000]:
        b0, L = occupied_layers_formula(n)
        c_emp = (L - 2.0 * n * log(n)) / n
        delta = c_emp - C_L_EXACT
        raw_err = L - (2.0 * n * log(n) + C_L_EXACT * n)
        print(
            f"  {n:7d}  {b0:7d}  {b0/n:.5f}  {L:10d}     {c_emp:14.9f}  {delta:+12.9f}  {raw_err / (n ** (2/3)):+12.6f}"
        )


def verify_quadratic_jacobsthal() -> None:
    print("\n=== 5. Quadratic Jacobsthal Function J_sq(P_k) vs j(P_k) - 1 (k = 1..7) ===")
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    P = 1
    print("  k       P_k   p_{k+1}-2  J_sq(P_k)  j(P_k)-1  gap  quad_a  class_x  |QR|/P_k")
    for k in range(1, 8):
        P *= primes[k - 1]
        noncop = bytearray(P + 60)
        for p in primes[:k]:
            noncop[0::p] = b"\x01" * ((len(noncop) + p - 1) // p)
        runlen = [0] * P
        cur = 0
        for i in range(P + 59, 0, -1):
            cur = cur + 1 if noncop[i] else 0
            if i - 1 < P:
                runlen[i - 1] = cur
        j_minus_1 = max(runlen)
        best_x = runlen.index(j_minus_1)

        qrs = set()
        J_sq = -1
        best_a = 0
        for a in range(P // 2 + 1):
            sq = (a * a) % P
            qrs.add(sq)
            r = runlen[sq]
            if r > J_sq:
                J_sq = r
                best_a = a

        p_next = primes[k]
        assert J_sq >= p_next - 2
        assert J_sq <= j_minus_1
        if k <= 4:
            assert J_sq == j_minus_1 == p_next - 2, (k, J_sq, j_minus_1, p_next - 2)
        if k == 5:
            assert P == 2310 and J_sq == 12 and j_minus_1 == 13
            assert all(gcd(1872 * 1872 + t, 2310) > 1 for t in range(1, 13))
            assert all(gcd(113 + t, 2310) > 1 for t in range(1, 14))
            # Check all classical length-13 witnesses mod 2310
            c13 = [x for x in range(2310) if runlen[x] >= 13]
            assert c13 == [113, 2183]
            assert all(x % 3 == 2 for x in c13)
        print(
            f"  {k:1d}  {P:8d}  {p_next - 2:10d}  {J_sq:9d}  {j_minus_1:8d}  {j_minus_1 - J_sq:3d}"
            f"  {best_a:6d}  {best_x:7d}  {len(qrs)/P:8.4%}"
        )

    print("\nExplicit P_5 = 2310 strict separation witnesses:")
    print(f"  Quadratic L=12 witness a=1872 (1872^2 mod 2310 = {(1872**2)%2310}):")
    print("    " + ", ".join(f"k={t}:gcd={gcd(1872**2 + t, 2310)}" for t in range(1, 13)))
    print(f"    Next step k=13: gcd(1872^2 + 13, 2310) = {gcd(1872**2 + 13, 2310)}")
    print("  Classical L=13 extremal shifts mod 2310: x = 113 and x = 2183 (both == 2 mod 3, NQR!)")
    print("    x=113: " + ", ".join(f"k={t}:gcd={gcd(113 + t, 2310)}" for t in range(1, 14)))

    # Vanishing characterization on products of primes == 3 (mod 4)
    print("\nVanishing J_sq(P) = 0 on products of primes p == 3 (mod 4):")
    p3mod4 = [3, 7, 11, 19, 23]
    prod = 1
    for i, p in enumerate(p3mod4, 1):
        prod *= p
        # Check J_sq(prod) == 0 directly
        assert all(gcd(a * a + 1, prod) == 1 for a in range(prod))
        # Classical j(prod) - 1
        noncop = bytearray(prod + 30)
        for q in p3mod4[:i]:
            noncop[0::q] = b"\x01" * ((len(noncop) + q - 1) // q)
        best_c, cur = 0, 0
        for v in range(1, prod + 30):
            cur = cur + 1 if noncop[v] else 0
            if cur > best_c:
                best_c = cur
        assert best_c >= i
        print(f"  P = {'*'.join(map(str, p3mod4[:i])):14s} = {prod:6d}: J_sq(P) = 0, j(P) - 1 = {best_c} (>= {i})")


def main() -> None:
    verify_mirror_duality(200)
    verify_lorentzian_layers()
    verify_quadratic_jacobsthal()
    print("\nALL BREAKTHROUGH 09 CHECKS PASSED.")


if __name__ == "__main__":
    main()
