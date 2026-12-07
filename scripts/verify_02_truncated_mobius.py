#!/usr/bin/env python3
"""
Verification & Census Script for Breakthrough 02:
Truncated Möbius Self-Duality, Even-ω Annihilation, Mod-2 Prime Parity,
and Kruskal-Katona Bounds on Legendre Intervals I_n = (n^2, (n+1)^2).

Reproduces:
  1. Complete census of truncMobius(n, m) for all 1 <= n <= 1000 and m in I_n.
  2. Exact verification of:
     - truncMobius(n, m) == truncMobius(n, rad(m))
     - Self-duality: truncMobius(n, m) == -mu(m) * truncMobius(n, m) for squarefree m
     - Even-omega annihilation: truncMobius(n, m) == 0 for squarefree m with even omega(m)
     - Odd-omega composite parity: 2 | truncMobius(n, m) for squarefree composite m
     - Exact Mod-2 Prime Parity Law for every 1 <= n <= 1000
     - Universal Rough-Composite Annihilation (prime factor q > n => truncMobius = 0)
  3. Exact small-omega value distributions and histograms (omega = 1, 2, 3, 4, 5, 6, 7+):
     - Prime powers (omega = 1, composite): always 0
     - omega = 2 (squarefree: always 0; non-squarefree: in {-1, 0}, -1 iff q <= n < p*q)
     - omega = 3 (squarefree: in {-2, 0}, -2 iff p3 <= n; non-squarefree: in {-1, 0, 1}, NEVER -2)
     - omega = 4 (squarefree: always 0; non-squarefree: in {-1, 0, 1, 2, 3})
     - omega = 5 (squarefree: in {-2, 0, 2, 4, 6} by Kruskal-Katona self-dual bound)
  4. Exact first positive-defect thresholds:
     - All composites: <= 0 for all 1 <= n <= 14; first positive is n = 15, m = 240 (+1)
     - Squarefree composites: <= 0 for all 1 <= n <= 47; first positive is n = 48, m = 2310 (+2)
  5. Extremal witnesses & balanced central-binomial family:
     - n = 48, m = 2310 (omega=5, +2)
     - n = 225, m = 51051 (omega=5 balanced, +6 = C(4,2))
     - n = 14685, m = 215656441 (omega=7 balanced, -20 = -C(6,3))
     - n = 400598, m = 160479200167 (omega=7 skewed, +10)
     - Bonus balanced omega=9 witness (+70 = C(8,4))
  6. Exhaustive verification of the 2^[5] Kruskal-Katona shadow lemma.
"""

from __future__ import annotations

import itertools
import math
import sys
from collections import Counter, defaultdict

if not __debug__:
    raise SystemExit("Run without Python optimization (-O / PYTHONOPTIMIZE) so assertions are active.")


def sieve_spf(limit: int) -> list[int]:
    """Smallest prime factor sieve up to limit."""
    spf = list(range(limit + 1))
    spf[0] = 0
    if limit >= 1:
        spf[1] = 1
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factorize_with_spf(m: int, spf: list[int]) -> list[tuple[int, int]]:
    """Return [(p, e), ...] sorted by prime p."""
    res: list[tuple[int, int]] = []
    while m > 1:
        p = spf[m]
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        res.append((p, e))
    return res


def trunc_mobius_from_primes(n: int, primes: list[int]) -> int:
    """Compute sum_{d | rad(m), d <= n} mu(d) from distinct prime factors."""
    total = 0
    k = len(primes)
    # DFS over subsets of primes with product <= n
    def dfs(idx: int, prod: int, sign: int) -> None:
        nonlocal total
        total += sign
        for j in range(idx, k):
            nxt = prod * primes[j]
            if nxt <= n:
                dfs(j + 1, nxt, -sign)
            else:
                # primes is sorted ascending, so later primes also exceed n
                break

    if n >= 1:
        dfs(0, 1, 1)
    return total


def trunc_mobius_direct(n: int, m: int, spf: list[int]) -> int:
    """Direct definition: sum_{d | m, d <= n} mu(d) by enumerating all divisors of m."""
    facs = factorize_with_spf(m, spf)
    # Build all divisors of m with their mu values
    divs: list[tuple[int, int]] = [(1, 1)]
    for p, e in facs:
        new_divs: list[tuple[int, int]] = []
        for d, mu_d in divs:
            pw = 1
            for a in range(e + 1):
                if a == 0:
                    mu_pa = 1
                elif a == 1:
                    mu_pa = -1
                else:
                    mu_pa = 0
                new_divs.append((d * pw, mu_d * mu_pa))
                pw *= p
        divs = new_divs
    # Also verify the No Middle Divisor equivalences when m lies in I_n = (n^2, n^2 + 2n]
    if n * n < m <= n * n + 2 * n:
        for d, _ in divs:
            assert (d <= n) == (m // d > n) == (d * n < m), (n, m, d)
    return sum(mu_d for d, mu_d in divs if d <= n)


def verify_kk_shadow_fin5() -> None:
    """Exhaustively check the 2^[5] shadow lemma across all 2^10 triple families."""
    univ = list(range(5))
    triples = list(itertools.combinations(univ, 3))
    pairs = list(itertools.combinations(univ, 2))
    assert len(triples) == 10 and len(pairs) == 10

    # Check: every family A of >= 5 triples has 2-shadow of size >= 8
    min_shadow_by_a3: dict[int, int] = {}
    for mask in range(1 << 10):
        a3 = bin(mask).count("1")
        shadow: set[tuple[int, int]] = set()
        for i in range(10):
            if (mask >> i) & 1:
                t = triples[i]
                shadow.add((t[0], t[1]))
                shadow.add((t[0], t[2]))
                shadow.add((t[1], t[2]))
        sz = len(shadow)
        if a3 not in min_shadow_by_a3 or sz < min_shadow_by_a3[a3]:
            min_shadow_by_a3[a3] = sz
        if a3 >= 5:
            assert sz >= 8, f"Counterexample at a3={a3}, shadow={sz}"

    # Also verify the 3-triangle union lemma: any 3 distinct 3-subsets cover >= 6 pairs
    for T1, T2, T3 in itertools.combinations(triples, 3):
        covered = set(itertools.combinations(T1, 2))
        covered |= set(itertools.combinations(T2, 2))
        covered |= set(itertools.combinations(T3, 2))
        assert len(covered) >= 6

    print("[OK] Kruskal-Katona 2^[5] shadow table (a3 -> min |partial A|):")
    for a3 in range(11):
        print(f"     a3={a3:2d}: min_a2={min_shadow_by_a3[a3]:2d}, min(a2+a3)={min_shadow_by_a3[a3] + a3:2d}")


def verify_witnesses() -> None:
    """Verify the explicit extremal and balanced witnesses."""
    def check_witness(label: str, n: int, primes: list[int], expected: int) -> None:
        m = math.prod(primes)
        assert n * n < m <= n * n + 2 * n, f"{label}: {m} not in I_{n}"
        for p in primes:
            # Primality check
            assert p >= 2 and all(p % d != 0 for d in range(2, math.isqrt(p) + 1)), f"{p} not prime"
        assert len(set(primes)) == len(primes), f"{label}: primes not distinct"
        val = trunc_mobius_from_primes(n, sorted(primes))
        assert val == expected, f"{label}: got {val}, expected {expected}"
        print(
            f"[OK] Witness {label}: n={n}, m={m} = {'*'.join(map(str, primes))}, "
            f"omega={len(primes)}, T_n(m)={val:+d}"
        )

    # First non-squarefree positive defect: n=15, m=240 = 2^4 * 3 * 5
    val_240 = trunc_mobius_from_primes(15, [2, 3, 5])
    assert 15 * 15 < 240 <= 15 * 15 + 30 and val_240 == 1
    print(f"[OK] First non-squarefree positive defect: n=15, m=240 = 2^4*3*5, T_15(240)={val_240:+d}")

    check_witness("first-sqf-pos", 48, [2, 3, 5, 7, 11], 2)
    check_witness("balanced-omega5", 225, [3, 7, 11, 13, 17], 6)
    check_witness("balanced-omega7", 14685, [7, 11, 13, 17, 19, 23, 29], -20)
    check_witness("skewed-omega7", 400598, [11, 13, 17, 19, 23, 29, 5209], 10)

    # Verify balanced condition explicitly for omega=5 and omega=7
    # omega=5: max pair 13*17=221 <= 225 < 231 = 3*7*11
    assert 13 * 17 <= 225 < 3 * 7 * 11
    assert math.comb(4, 2) == 6
    # omega=7: max triple 19*23*29=12673 <= 14685 < 17017 = 7*11*13*17
    assert 19 * 23 * 29 <= 14685 < 7 * 11 * 13 * 17
    assert -math.comb(6, 3) == -20
    # omega=9 balanced witness: 13*17*19*23*29*31*37*41*43
    p9 = [13, 17, 19, 23, 29, 31, 37, 41, 43]
    m9 = math.prod(p9)
    n9 = math.isqrt(m9)
    assert n9 * n9 < m9 <= n9 * n9 + 2 * n9
    assert math.prod(p9[-4:]) <= n9 < math.prod(p9[:5])
    check_witness("balanced-omega9", n9, p9, 70)
    assert math.comb(8, 4) == 70


def run_census(max_n: int = 1000) -> None:
    max_m = max_n * max_n + 2 * max_n
    print(f"Sieving SPF up to {max_m:,} (covering all I_n for 1 <= n <= {max_n})...")
    spf = sieve_spf(max_m)

    # Histograms keyed by (omega, is_squarefree) -> Counter(T_n(m))
    hist: dict[tuple[int, bool], Counter[int]] = defaultdict(Counter)
    overall_comp_hist: Counter[int] = Counter()
    overall_sqf_comp_hist: Counter[int] = Counter()
    overall_nonsqf_hist: Counter[int] = Counter()

    total_integers = 0
    total_primes = 0
    total_sqf_composites = 0
    total_nonsqf = 0
    total_rough_composites = 0
    union_annihilated_sqf_comp = 0
    union_annihilated_all_comp = 0

    first_pos_all: tuple[int, int, int] | None = None
    first_pos_sqf: tuple[int, int, int] | None = None
    first_val_witness: dict[tuple[int, bool, int], tuple[int, int]] = {}

    # Track extremal sums and parity checks
    max_abs_sum_sqf = 0
    max_abs_sum_all = 0
    odd_parity_intervals = 0
    pos_sum_sqf_intervals = 0
    first_nonpos_sum_sqf: tuple[int, int, int] | None = None
    first_neg_sum_sqf: tuple[int, int, int] | None = None
    even_omega_sqf_total = 0

    for n in range(1, max_n + 1):
        lo = n * n + 1
        hi = n * n + 2 * n
        pi_n = 0
        sum_sqf = 0
        sum_all = 0

        for m in range(lo, hi + 1):
            total_integers += 1
            facs = factorize_with_spf(m, spf)
            primes = [p for p, _ in facs]
            omega = len(primes)
            is_sqf = all(e == 1 for _, e in facs)
            is_prime = (omega == 1 and is_sqf)

            val = trunc_mobius_from_primes(n, primes)

            # Spot-check direct definition for n <= 60 (all 3,660 integers)
            if n <= 60:
                val_direct = trunc_mobius_direct(n, m, spf)
                assert val == val_direct, f"Rad reduction mismatch at n={n}, m={m}"

            sum_all += val
            if is_sqf:
                sum_sqf += val
                mu_m = -1 if (omega % 2 == 1) else 1
                # Self-duality
                assert val == -mu_m * val, f"Self-duality failed at n={n}, m={m}"
                # Even-omega annihilation
                if omega % 2 == 0:
                    even_omega_sqf_total += 1
                    assert val == 0, f"Even-omega nonzero at n={n}, m={m}: {val}"

            if is_prime:
                total_primes += 1
                pi_n += 1
                assert val == 1, f"Prime T_n(p) != 1 at n={n}, p={m}: {val}"
            else:
                # Composite
                overall_comp_hist[val] += 1
                if is_sqf:
                    total_sqf_composites += 1
                    overall_sqf_comp_hist[val] += 1
                    assert val % 2 == 0, f"Odd T_n(m) on sqf composite n={n}, m={m}: {val}"
                    if val > 0 and first_pos_sqf is None:
                        first_pos_sqf = (n, m, val)
                else:
                    total_nonsqf += 1
                    overall_nonsqf_hist[val] += 1

                if val > 0 and first_pos_all is None:
                    first_pos_all = (n, m, val)

                # Universal rough-composite annihilation
                is_rough = primes[-1] > n
                if is_rough:
                    total_rough_composites += 1
                    assert val == 0, f"Rough composite nonzero at n={n}, m={m}: {val}"
                if is_rough or (is_sqf and omega % 2 == 0):
                    union_annihilated_all_comp += 1
                    if is_sqf:
                        union_annihilated_sqf_comp += 1

                # Exact small-omega theorems
                if omega == 1:
                    assert not is_sqf and val == 0
                elif omega == 2:
                    p, q = primes
                    if is_sqf:
                        assert val == 0
                    else:
                        expected = -1 if (q <= n < p * q) else 0
                        assert val == expected, f"omega=2 mismatch at n={n}, m={m}"
                elif omega == 3:
                    p1, p2, p3 = primes
                    if is_sqf:
                        expected = -2 if p3 <= n else 0
                        assert val == expected, f"omega=3 sqf mismatch at n={n}, m={m}"
                    else:
                        assert val in (-1, 0, 1), f"omega=3 nonsqf out of range at n={n}, m={m}: {val}"
                        assert (val == 1) == (p2 * p3 <= n < p1 * p2 * p3)
                elif omega == 4:
                    if is_sqf:
                        assert val == 0
                    else:
                        assert val in (-1, 0, 1, 2, 3), f"omega=4 nonsqf out of range at n={n}, m={m}: {val}"
                elif omega == 5:
                    if is_sqf:
                        assert val in (-2, 0, 2, 4, 6), f"omega=5 sqf out of range at n={n}, m={m}: {val}"

            hist[(omega, is_sqf)][val] += 1
            key = (omega, is_sqf, val)
            if key not in first_val_witness:
                first_val_witness[key] = (n, m)

        # Exact Mod-2 Prime Parity Law
        assert (pi_n - sum_sqf) % 2 == 0, f"Mod-2 parity failed at n={n}: pi={pi_n}, sum_sqf={sum_sqf}"
        max_abs_sum_sqf = max(max_abs_sum_sqf, abs(sum_sqf))
        max_abs_sum_all = max(max_abs_sum_all, abs(sum_all))
        if sum_sqf % 2 != 0:
            odd_parity_intervals += 1
        if sum_sqf > 0:
            pos_sum_sqf_intervals += 1
        else:
            if first_nonpos_sum_sqf is None:
                first_nonpos_sum_sqf = (n, pi_n, sum_sqf)
            if sum_sqf < 0 and first_neg_sum_sqf is None:
                first_neg_sum_sqf = (n, pi_n, sum_sqf)

    # Verify exact first positive-defect thresholds (when within max_n)
    expected_pos_all = (15, 240, 1) if max_n >= 15 else None
    expected_pos_sqf = (48, 2310, 2) if max_n >= 48 else None
    assert first_pos_all == expected_pos_all, f"Unexpected first_pos_all: {first_pos_all}"
    assert first_pos_sqf == expected_pos_sqf, f"Unexpected first_pos_sqf: {first_pos_sqf}"

    total_composites = total_sqf_composites + total_nonsqf
    zero_all_comp = overall_comp_hist[0]
    zero_sqf_comp = overall_sqf_comp_hist[0]
    pct_sqf = (100 * zero_sqf_comp / total_sqf_composites) if total_sqf_composites else 0.0
    pct_all = (100 * zero_all_comp / total_composites) if total_composites else 0.0
    pos_all_str = (
        f"n={first_pos_all[0]}, m={first_pos_all[1]}, T={first_pos_all[2]:+d}"
        if first_pos_all is not None else "none in range"
    )
    pos_sqf_str = (
        f"n={first_pos_sqf[0]}, m={first_pos_sqf[1]}, T={first_pos_sqf[2]:+d}"
        if first_pos_sqf is not None else "none in range"
    )

    print(f"\n[OK] Complete census for 1 <= n <= {max_n} ({total_integers:,} integers verified):")
    print(f"     Primes:                {total_primes:>9,}  (all T_n(p) = +1)")
    print(f"     Squarefree composites: {total_sqf_composites:>9,}  (all T_n(m) even; {zero_sqf_comp:,} = {pct_sqf:.2f}% zero)")
    print(f"       Even-omega sqf:      {even_omega_sqf_total:>9,}  (all T_n(m) = 0)")
    print(f"     Non-squarefree:        {total_nonsqf:>9,}")
    print(f"     All composites:        {total_composites:>9,}  ({zero_all_comp:,} = {pct_all:.2f}% zero)")
    pct_union_sqf = (100 * union_annihilated_sqf_comp / total_sqf_composites) if total_sqf_composites else 0.0
    pct_union_all = (100 * union_annihilated_all_comp / total_composites) if total_composites else 0.0
    print(f"     Rough composites q>n:  {total_rough_composites:>9,}  (all T_n(m) = 0)")
    print(f"     Two-law union (sqf):   {union_annihilated_sqf_comp:>9,}  ({pct_union_sqf:.2f}% of sqf composites)")
    print(f"     Two-law union (all):   {union_annihilated_all_comp:>9,}  ({pct_union_all:.2f}% of all composites)")
    print(f"     First positive (all):  {pos_all_str}")
    print(f"     First positive (sqf):  {pos_sqf_str}")
    print(f"     Mod-2 prime parity verified for ALL {max_n} intervals I_1 .. I_{max_n}.")
    print(f"     Intervals with odd sum_sqf (certifying pi(I_n)>=1 via parity alone): {odd_parity_intervals}/{max_n}")
    nonpos_str = (
        f"n={first_nonpos_sum_sqf[0]} (pi={first_nonpos_sum_sqf[1]}, sum={first_nonpos_sum_sqf[2]})"
        if first_nonpos_sum_sqf is not None else "none in range"
    )
    neg_str = (
        f"n={first_neg_sum_sqf[0]} (pi={first_neg_sum_sqf[1]}, sum={first_neg_sum_sqf[2]})"
        if first_neg_sum_sqf is not None else "none in range"
    )
    print(f"     Intervals with sum_sqf > 0: {pos_sum_sqf_intervals}/{max_n}; "
          f"first sum_sqf <= 0 at {nonpos_str}; first sum_sqf < 0 at {neg_str}")

    print(f"\n--- Histogram by (omega, squarefree) for 1 <= n <= {max_n} ---")
    for (omega, is_sqf) in sorted(hist.keys()):
        tag = "sqf   " if is_sqf else "nonsqf"
        c = hist[(omega, is_sqf)]
        tot = sum(c.values())
        items = ", ".join(f"{v:+d}:{c[v]}" for v in sorted(c.keys()))
        print(f"  omega={omega} ({tag}) [total={tot:>7,}]: {items}")

    print(f"\n--- Overall Composite Histogram (1 <= n <= {max_n}) ---")
    print("  All composites:       ", ", ".join(f"{v:+d}:{overall_comp_hist[v]}" for v in sorted(overall_comp_hist)))
    print("  Squarefree composites:", ", ".join(f"{v:+d}:{overall_sqf_comp_hist[v]}" for v in sorted(overall_sqf_comp_hist)))
    print("  Non-squarefree:       ", ", ".join(f"{v:+d}:{overall_nonsqf_hist[v]}" for v in sorted(overall_nonsqf_hist)))

    print("\n--- First Witnesses for Notable Values (omega, sqf, val) ---")
    for (omega, is_sqf, val) in sorted(first_val_witness.keys()):
        if val != 0 and not (omega == 1 and is_sqf):
            n0, m0 = first_val_witness[(omega, is_sqf, val)]
            facs0 = factorize_with_spf(m0, spf)
            fstr = "*".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in facs0)
            tag = "sqf" if is_sqf else "nonsqf"
            print(f"  omega={omega} {tag:6s} T={val:+2d}: first at n={n0:4d}, m={m0:7d} = {fstr}")

    # Also print a snapshot of the mod-2 parity law for selected n <= max_n
    print("\n--- Mod-2 Parity Snapshot ---")
    for n in [k for k in [1, 2, 3, 4, 5, 10, 15, 48, 100, 225, 500, 1000] if k <= max_n]:
        lo, hi = n * n + 1, n * n + 2 * n
        pi_n = 0
        sum_sqf = 0
        sum_all = 0
        neg_sqf = 0
        pos_sqf = 0
        for m in range(lo, hi + 1):
            facs = factorize_with_spf(m, spf)
            primes = [p for p, _ in facs]
            is_sqf = all(e == 1 for _, e in facs)
            val = trunc_mobius_from_primes(n, primes)
            sum_all += val
            if len(primes) == 1 and is_sqf:
                pi_n += 1
                sum_sqf += val
            elif is_sqf:
                sum_sqf += val
                if val < 0:
                    neg_sqf += val
                elif val > 0:
                    pos_sqf += val
        diff = sum_sqf - pi_n
        assert diff % 2 == 0
        print(
            f"  n={n:4d}: pi(I_n)={pi_n:3d}, sum_sqf={sum_sqf:4d} "
            f"(neg_comp={neg_sqf:4d}, pos_comp={pos_sqf:+3d}), "
            f"sum_all={sum_all:4d}, pi%2={pi_n%2}, sum_sqf%2={sum_sqf%2}"
        )


def main() -> int:
    verify_kk_shadow_fin5()
    print()
    verify_witnesses()
    print()
    run_census(1000)
    print("\nALL BREAKTHROUGH 02 VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
