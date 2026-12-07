#!/usr/bin/env python3
"""Replay the determinant, nullity, log-GCD, and matching checks in Paper 06."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, prod


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def rows(n):
    return range(n * n + 1, (n + 1) ** 2)


def factorization(m):
    factors = {}
    p = 2
    while p * p <= m:
        while m % p == 0:
            factors[p] = factors.get(p, 0) + 1
            m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        factors[m] = 1
    return factors


def prime_powers(factors):
    return {p**j for p, exponent in factors.items() for j in range(1, exponent + 1)}


def determinant(matrix):
    """Fraction-free elimination, with the empty determinant equal to one."""
    a = [row[:] for row in matrix]
    sign, previous = 1, 1
    for i in range(len(a) - 1):
        pivot_row = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot_row is None:
            return 0
        if pivot_row != i:
            a[i], a[pivot_row] = a[pivot_row], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                a[j][k], remainder = divmod(pivot * a[j][k] - a[j][i] * a[i][k], previous)
                require(remainder == 0, "Bareiss division must be exact")
            a[j][i] = 0
        previous = pivot
    return sign * a[-1][-1] if a else 1


def inverse_ones_sum(matrix):
    a = [[*map(Fraction, row), Fraction(1)] for row in matrix]
    for i, row in enumerate(a):
        pivot = row[i]
        require(pivot != 0, "positive definite block has nonzero pivots")
        row[i:] = [x / pivot for x in row[i:]]
        for j, other in enumerate(a):
            if j != i and other[i]:
                scale = other[i]
                other[i:] = [x - scale * y for x, y in zip(other[i:], row[i:])]
    return sum(row[-1] for row in a)


def check_determinants():
    print("Determinant checks (n, det(G), det(E_C), det(G)/det(E))")
    for n in range(2, 16):
        interval = rows(n)
        primes = [m for m in interval if factorization(m) == {m: 1}]
        composites = [m for m in interval if m not in primes]
        g = [[gcd(a, b) for b in interval] for a in interval]
        e = [[entry - 1 for entry in row] for row in g]
        e_c = [[gcd(a, b) - 1 for b in composites] for a in composites]
        totients = {d: sum(gcd(k, d) == 1 for k in range(1, d + 1)) for d in range(1, 2 * n + 1)}
        for i, a in enumerate(interval):
            residual = a - sum(phi for d, phi in totients.items() if a % d == 0)
            require(residual > 0, ("positive residual", n, a))
            for j, b in enumerate(interval):
                gram = sum(phi for d, phi in totients.items() if a % d == b % d == 0)
                require(g[i][j] == (residual if i == j else 0) + gram, ("totient Gram", n, a, b))
                if a in primes:
                    require(e[i][j] == (a - 1 if i == j else 0), ("prime block", n, a, b))
        det_g, det_e, det_c = map(determinant, (g, e, e_c))
        u = sum(Fraction(1, p - 1) for p in primes)
        ratio = 1 + u + inverse_ones_sum(e_c)
        require(det_e == prod(p - 1 for p in primes) * det_c > 0, ("block determinant", n))
        require(det_g == det_e * ratio, ("determinant lemma", n))
        if n in (2, 3, 5):
            print(n, det_g, det_c, ratio)


def incidence_rank(supports):
    """Exact rank over Q of rows specified by their nonzero coordinates."""
    pivots = {}
    for support in supports:
        row = dict.fromkeys(support, Fraction(1))
        while row:
            i = min(row)
            if i not in pivots:
                pivots[i] = {j: value / row[i] for j, value in row.items()}
                break
            scale = row[i]
            for j, value in pivots[i].items():
                coefficient = row.get(j, 0) - scale * value
                if coefficient:
                    row[j] = coefficient
                else:
                    row.pop(j, None)
    return len(pivots)


def check_truncated_gram():
    losses = Counter(
        3 * n // 35 - (n - (7 * n + 5) // 10 - 2 * ((5 * n + 16) // 14 - (n + 2) // 4))
        for n in range(140)
    )
    require(losses == {-1: 13, 0: 46, 1: 56, 2: 24, 3: 1}, ("floor-bound residues", losses))
    print("Odd-window rounding losses (loss, residue count)", sorted(losses.items()))
    print("Truncated Gram (n, rank, nullity, interval primes, odd holes)")
    for n in range(2, 151):
        interval = rows(n)
        supports = [{d for d in range(2, 2 * n + 1) if m % d == 0} for m in interval]
        # All weights are positive, so rank(B) equals the rational incidence rank.
        rank = incidence_rank(supports)
        nullity = 2 * n - rank
        primes = [m for m in interval if factorization(m) == {m: 1}]
        odd_active = set().union(*(s for m, s in zip(interval, supports) if m % 2))
        holes = sum(7 * n < 5 * d and d not in odd_active for d in range(3, 2 * n + 1, 2))
        require(all(not supports[p - interval.start] for p in primes), ("prime kernel", n))
        require(nullity >= max(len(primes), n - len(odd_active), 3 * n // 35 - 3),
                ("nullity bound", n))
        require(holes >= 3 * n // 35 - 3 and 35 * holes >= 3 * n - 140, ("odd holes", n))
        if n in (2, 10, 34, 50, 100, 150):
            print(n, rank, nullity, len(primes), holes)


def check_log_gcd():
    left = {1161, 1166, 1196, 1197, 1220}
    right = {1159, 1170, 1188, 1204, 1219}
    require(left.isdisjoint(right) and (left | right) <= set(rows(34)), "witness support")
    counts = [Counter(q for m in part for q in prime_powers(factorization(m))) for part in (left, right)]
    require(counts[0] == counts[1], ("prime-power counts", counts))
    for m in rows(34):
        require(prod(gcd(m, a) for a in left) == prod(gcd(m, b) for b in right),
                ("log-GCD cancellation", m))
    for n in range(1, 35):
        rank = incidence_rank(prime_powers(factorization(m)) for m in rows(n))
        require((rank == 2 * n) == (n < 34), ("first singular log-GCD", n, rank))
    print("First singular full log-GCD matrix at n=34. Balanced prime powers", sorted(counts[0].items()))


def matching_size(graph):
    """Maximum cardinality by successive augmenting paths."""
    owners = {}

    def augment(row, seen):
        for p in sorted(graph[row]):
            if p in seen:
                continue
            seen.add(p)
            if p not in owners or augment(owners[p], seen):
                owners[p] = row
                return True
        return False

    for row in graph:
        augment(row, set())
    return len(owners)


def matching_graphs(n):
    factors = {m: factorization(m) for m in rows(n)}
    full = {m: set(f) for m, f in factors.items()}
    buckets = defaultdict(list)
    core = {}
    for m, f in factors.items():
        large = [p for p in f if p > n]
        require(len(large) <= 1 and all(f[p] == 1 for p in large), ("large factor uniqueness", n, m))
        if large:
            buckets[large[0]].append(m)
        else:
            core[(m,)] = full[m]
    smooth = len(core)
    for p, members in buckets.items():
        require(len(members) <= 2, ("large bucket size", n, p))
        if len(members) == 2:
            core[tuple(members)] = (full[members[0]] | full[members[1]]) - {p}
    return full, core, buckets, smooth


def check_contraction():
    print("Hall contraction (n, smooth, singletons, doublets, core matching, full matching, deficiency)")
    for n in range(1, 151):
        full, core, buckets, smooth = matching_graphs(n)
        doublets = len(core) - smooth
        singletons = len(buckets) - doublets
        r = matching_size(core)
        nu = matching_size(full)
        require(nu == len(buckets) + r, ("matching contraction", n))
        require(2 * n - nu == smooth + doublets - r, ("deficiency contraction", n))
        if n in (1, 10, 34, 50, 100, 150):
            print(n, smooth, singletons, doublets, r, nu, 2 * n - nu)


def check_saturation():
    # First verify small-prime saturation r == pi(n) exhaustively for all 1 <= n <= 2855
    # using a fast prime sieve over each I_n = (n^2, (n+1)^2).
    limit = 2856
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, int(limit ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytes((limit - p * p) // p + 1)
    all_primes = [p for p in range(2, limit + 1) if sieve[p]]

    # Pre-index primes
    p_idx = 0
    primes_le_n = []
    for n in range(1, limit):
        while p_idx < len(all_primes) and all_primes[p_idx] <= n:
            primes_le_n.append(all_primes[p_idx])
            p_idx += 1
        lo = n * n + 1
        width = 2 * n
        rem = [lo + i for i in range(width)]
        small_facs = [[] for _ in range(width)]
        for p in primes_le_n:
            start = (-lo) % p
            for idx in range(start, width, p):
                small_facs[idx].append(p)
                v = rem[idx] // p
                while v % p == 0:
                    v //= p
                rem[idx] = v
        buckets = defaultdict(list)
        core_adj = {}
        row_id = 0
        for idx in range(width):
            q = rem[idx]
            if q == 1:
                core_adj[row_id] = small_facs[idx]
                row_id += 1
            else:
                buckets[q].append(idx)
        for members in buckets.values():
            if len(members) == 2:
                u, v = members
                core_adj[row_id] = list(set(small_facs[u]) | set(small_facs[v]))
                row_id += 1
        # Check every prime p <= n can be matched into core_adj (greedy + DFS)
        match_row = {}
        matched_primes = 0
        # Build prime -> core_rows adjacency
        p_to_rows = {p: [] for p in primes_le_n}
        for rid, ps in core_adj.items():
            for p in ps:
                p_to_rows[p].append(rid)
        # Greedy initial matching (hardest primes first: smallest degree)
        order = sorted(primes_le_n, key=lambda p: len(p_to_rows[p]))
        remaining = []
        for p in order:
            for rid in p_to_rows[p]:
                if rid not in match_row:
                    match_row[rid] = p
                    matched_primes += 1
                    break
            else:
                remaining.append(p)
        # Augmenting paths for any remaining primes
        for p in remaining:
            seen = set()
            def augment(cur):
                for rid in p_to_rows[cur]:
                    if rid in seen:
                        continue
                    seen.add(rid)
                    if rid not in match_row or augment(match_row[rid]):
                        match_row[rid] = cur
                        return True
                return False
            if augment(p):
                matched_primes += 1
        require(matched_primes == len(primes_le_n), ("expected saturation", n, matched_primes, len(primes_le_n)))
    print(f"Verified small-prime saturation r == pi(n) for all 1 <= n <= {limit - 1}.")

    n = 2856
    full, core, buckets, smooth = matching_graphs(n)
    common = 8160638
    for p, q in ((2011, 4057), (2029, 4021)):
        require(factorization(p) == {p: 1} and factorization(q) == {q: 1}, ("prime pair", p, q))
        require({m for m in full if p in full[m]} == {p * q, common}, ("multiples in interval", p))
        require(buckets[q] == [p * q], ("singleton bucket", q))
        require([row for row, support in core.items() if p in support] == [(common,)], ("core neighbor", p))
    small_primes = sum(factorization(p) == {p: 1} for p in range(2, n + 1))
    r = matching_size(core)
    require(r == small_primes - 1, ("saturation failure", n, r, small_primes))
    print(f"Saturation first fails at n={n}, smooth={smooth}, doublets={len(core) - smooth}, r={r}, pi(n)={small_primes}")


if __name__ == "__main__":
    check_determinants()
    check_truncated_gram()
    check_log_gcd()
    check_contraction()
    check_saturation()
    print("All checks passed.")
