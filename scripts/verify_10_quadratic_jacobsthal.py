#!/usr/bin/env python3
"""Replay Breakthrough 10 using only the Python 3.9+ standard library."""

import json
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod


if not __debug__:
    raise SystemExit("Run without -O so that all verification checks execute.")


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n) + 1))


def primes(limit):
    return tuple(p for p in range(2, limit + 1) if is_prime(p))


def factors(n):
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result.append(n)
    return tuple(result)


def portable_popcount(value):
    return bin(value).count("1")


popcount = getattr(int, "bit_count", portable_popcount)


def crt(ps, residues):
    modulus = prod(ps)
    return sum(a * (modulus // p) * pow(modulus // p, -1, p)
               for p, a in zip(ps, residues)) % modulus


@lru_cache(maxsize=None)
def classes(p, mode, d):
    if mode == "classical":
        return tuple((r,) for r in range(p))
    if mode == "paired":
        return tuple(combinations(range(p), 2)) if p > 2 else ((0,), (1,))
    if mode == "quad":
        return tuple(((-a*a) % p,) for a in range(p // 2 + 1))
    return tuple(tuple(t for t in range(p) if (a*a+d*t*t) % p == 0)
                 for a in range(p // 2 + 1))


def cover(ps, offsets, mode="quad", d=1, reverse=False):
    """Return one assignment, or None after exhausting all unpruned branches."""
    if not offsets:
        return (0,) * len(ps), 0
    full = (1 << len(offsets)) - 1
    options = []
    for p in ps:
        by_remainder = [0] * p
        for index, value in enumerate(offsets):
            by_remainder[value % p] |= 1 << index
        masks = {}
        for index, residues in enumerate(classes(p, mode, d)):
            mask = sum(by_remainder[r] for r in residues)
            if mask:
                masks.setdefault(mask, index)
        options.append(masks)
    nodes = 0

    if reverse:
        # Independent ordering: choose one whole congruence class per prime.
        ordered = sorted(range(len(ps)), key=ps.__getitem__)
        union = [0] * (len(ps) + 1)
        for depth in reversed(range(len(ps))):
            union[depth] = union[depth + 1]
            for mask in options[ordered[depth]]:
                union[depth] |= mask

        @lru_cache(maxsize=None)
        def search(depth, missing):
            nonlocal nodes
            nodes += 1
            if not missing:
                return ()
            if missing & ~union[depth]:
                return None
            i = ordered[depth]
            # If a nonempty mask exists, it can replace an unused prime.
            for m, index in options[i].items() or ((0, 0),):
                result = search(depth + 1, missing & ~m)
                if result is not None:
                    return ((i, index),) + result

        chosen = search(0, full)
    else:
        # Branch on an uncovered offset. It has to be covered by one unused prime.
        hits = [[] for _ in offsets]
        for i, masks in enumerate(options):
            for mask, a in masks.items():
                todo = mask
                while todo:
                    bit = todo & -todo
                    hits[bit.bit_length() - 1].append((1 << i, i, mask, a))
                    todo ^= bit

        @lru_cache(maxsize=None)
        def search(remaining, missing):
            nonlocal nodes
            nodes += 1
            if not missing:
                return ()
            if popcount(missing) > sum(max((popcount(m & missing) for m in masks), default=0)
                                         for i, masks in enumerate(options)
                                         if remaining & (1 << i)):
                return None
            todo = missing
            fewest = None
            while todo:
                bit = todo & -todo
                candidates = [h for h in hits[bit.bit_length() - 1] if h[0] & remaining]
                if not candidates:
                    return None
                if fewest is None or len(candidates) < len(fewest):
                    fewest = candidates
                    if len(fewest) == 1:
                        break
                todo ^= bit
            for flag, i, mask, a in sorted(fewest, key=lambda h: -popcount(h[2] & missing)):
                result = search(remaining ^ flag, missing & ~mask)
                if result is not None:
                    return ((i, a),) + result

        chosen = search((1 << len(ps)) - 1, full)
    if chosen is None:
        return None, nodes
    assignment = [0] * len(ps)
    for i, a in chosen:
        assignment[i] = a
    assert all(any(value % p in classes(p, mode, d)[a]
                   for p, a in zip(ps, assignment)) for value in offsets)
    return tuple(assignment), nodes


def maximum(ps, offsets, mode="quad", d=1, verify=False):
    lo, hi = 0, 1
    while cover(ps, offsets(hi), mode, d)[0] is not None:
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if cover(ps, offsets(mid), mode, d)[0] is not None:
            lo = mid
        else:
            hi = mid
    residues, nodes = cover(ps, offsets(lo), mode, d)
    impossible, upper_nodes = cover(ps, offsets(lo + 1), mode, d)
    assert impossible is None
    data = {"max": lo, "a": crt(ps, residues), "residues": residues,
            "nodes": [nodes, upper_nodes]}
    if mode in ("quad", "square"):
        a = data["a"]
        assert all(gcd(a*a+(k if mode == "quad" else d*k*k), prod(ps)) > 1
                   for k in offsets(lo))
    else:
        data.pop("a")
        data["classes"] = [classes(p, mode, d)[r] for p, r in zip(ps, residues)]
    if verify:
        assert cover(ps, offsets(lo), mode, d, reverse=True)[0] is not None
        check, check_nodes = cover(ps, offsets(lo + 1), mode, d, reverse=True)
        assert check is None
        data["second_upper_nodes"] = check_nodes
    return data


def prefix(length):
    return range(1, length + 1)


def inert(p, d):
    return p > 2 and pow(-d % p, (p - 1) // 2, p) == p - 1


def threshold(fs, d, skip, verify=False):
    def offsets(length):
        return [t for t in prefix(length) if not skip(t)]
    return maximum(fs, offsets, "square", d, verify)


def saturated(fs, d, cut=0, verify=False):
    """Compute squareclass obstruction and construct an actual finite product attaining it."""
    assert gcd(prod(fs), d) == 1
    def skipped(t):
        return any(inert(p, d) and p > cut for p in factors(t))

    base = threshold(fs, d, skipped, verify)
    t0 = base["max"] + 1
    upper = d*t0*t0 - 1
    assigned = dict(zip(fs, base["residues"]))
    assigned.update({p: 0 for p in primes(t0) if inert(p, d) and p > cut})
    q = 2
    for k in prefix(upper):
        if any((a*a+k) % p == 0 for p, a in assigned.items()):
            continue
        if k % d == 0 and isqrt(k//d)**2 == k//d:
            raise AssertionError(f"uncovered squareclass offset {k}")
        found = False
        while not found:
            q += 1
            while not is_prime(q):
                q += 1
            if q <= cut or q in assigned or not inert(q, d):
                continue
            if pow(-k % q, (q-1)//2, q) not in (0, 1):
                continue
            a = next(a for a in range(q) if (a*a+k) % q == 0)
            assigned[q] = a
            found = True
    ps = tuple(sorted(assigned))
    a = crt(ps, tuple(assigned[p] for p in ps))
    modulus = prod(ps)
    assert all(gcd(a*a+k, modulus) > 1 for k in prefix(upper))
    assert gcd(a*a+upper+1, modulus) == 1
    return {"first_t": t0, "max": upper, "proof": base, "support": ps,
            "assignment": [assigned[p] for p in ps], "P": modulus, "a": a}


def root(p, k):
    return next(a for a in range(p//2 + 1) if (a*a+k) % p == 0)


def rankin_cover(ps, stop, w, z, boundary):
    alive = bytearray(b"\x01") * (stop + 1)
    alive[0] = 0
    assignment = {}
    for p in ps:
        if p > boundary:
            break
        a = int(w < p <= z)
        start = (-a*a) % p or p
        alive[start::p] = b"\x00" * ((stop-start) // p + 1)
        assignment[p] = a
    missing = {i for i, flag in enumerate(alive) if flag}
    after_first_stage = len(missing)
    for p in reversed(ps):
        if p <= boundary:
            break
        if not missing:
            break
        classes = defaultdict(list)
        for k in sorted(missing):
            classes[k % p].append(k)
        choices = (ks for r, ks in classes.items()
                   if r == 0 or pow(-r % p, (p-1)//2, p) == 1)
        found = max(choices, key=lambda ks: (len(ks), -ks[0]), default=[])
        if found:
            assignment[p] = root(p, found[0])
            missing.difference_update(found)
    first_gap = min(missing, default=stop + 1)
    return first_gap - 1, after_first_stage, assignment


def verify_rankin_cover(ps, length, assignment):
    covered = bytearray(length + 1)
    for p in ps:
        a = assignment.get(p, 0)
        start = (-a*a) % p or p
        if start <= length:
            covered[start::p] = b"\x01" * ((length - start) // p + 1)
    assert all(covered[1:])
    modulus = prod(ps)
    witness = crt(ps, tuple(assignment.get(p, 0) for p in ps))
    square = witness * witness
    assert all(gcd(square + k, modulus) > 1 for k in prefix(length))
    return modulus, witness


def verify_tables():
    centered = {}
    bases = (1, 2, 5, 10, 13, 26, 65, 130, 1105, 2210, 32045, 64090)
    t_values = (0, 1, 1, 3, 1, 3, 3, 7, 4, 9, 6, 13)
    j2_values = (1, 2, 3, 6, 3, 6, 5, 10, 9, 18, 13, 26)
    for base, t_expected, j2_expected in zip(bases, t_values, j2_values):
        fs = factors(base)
        square = maximum(fs, prefix, "square", verify=True)
        paired = maximum(fs, prefix, "paired", verify=True)
        assert square["max"] == t_expected and paired["max"] + 1 == j2_expected
        centered[base] = {"T_max": square, "j2": paired["max"] + 1, "paired": paired}
    qs = (3, 7, 11, 19, 23, 31, 43, 47)
    inert_prefix = {}
    saturation = {}
    inert_rows = (
        (1, (0, 0, 0, 0, 0, 0, 0, 0, 0), 0, 0),
        (2, (1, 3, 3, 3, 3, 3, 3, 3, 3), 3, 3),
        (5, (1, 2, 3, 3, 3, 3, 3, 3, 3), 3, 3),
        (10, (2, 5, 9, 12, 16, 22, 24, 24, 24), 15, 24),
        (130, (4, 9, 11, 17, 22, 27, 34, 41, 51), 63, 168),
        (2210, (7, 11, 17, 22, 27, 34, 41, 51, 57), 99, 1680),
    )
    for base, expected, large_max, all_max in inert_rows:
        fs = factors(base)
        row = [maximum(tuple(sorted(fs + qs[:e])), prefix, verify=True)
               for e in range(len(qs) + 1)]
        assert tuple(data["max"] for data in row) == expected
        inert_prefix[base] = row
        large = saturated(fs, 1, cut=centered[base]["T_max"]["max"] + 1, verify=True)
        all_inert = saturated(fs, 1, verify=True)
        assert (large["max"], all_inert["max"]) == (large_max, all_max)
        saturation[base] = {"large_only": large, "all_inert": all_inert}
    assert (saturation[10]["all_inert"]["P"], saturation[10]["all_inert"]["a"]) == (
        31293570, 13263582)
    return centered, inert_prefix, saturation


def verify_special_covers():
    t = maximum((13, 17), prefix, "square", verify=True)
    assert t["max"] == 2
    ps = (3, 7, 11, 13, 17, 19, 23)
    cutoff = maximum(ps, prefix, verify=True)
    assert cutoff["max"] == 9
    assert all(gcd(2566413**2 + k, prod(ps)) > 1 for k in prefix(9))

    schedule = ((5, 2, 1), (17, 4, 2), (257, 8, 4),
                (65537, 16, 8), (641, 32, 16), (6700417, 32, 0))
    assert all(sum(m % order == r for _, order, r in schedule) == 1 for m in range(32))
    for p, order, _ in schedule:
        assert is_prime(p)
        assert pow(4, order, p) == 1 and pow(4, order // 2, p) == p - 1
    support = tuple(p for p, _, _ in schedule)
    residues = tuple(pow(2, order // 2 + r, p) for p, order, r in schedule)
    a = crt(support, residues)
    assert a == 3055131224730544384
    for p, order, r in schedule:
        assert (a * a + pow(4, r, p)) % p == 0
        assert 32 % order == 0
    return {"T_max": t, "P": prod(ps), "a": 2566413, "J_sq": cutoff["max"]}, {
        "schedule": schedule, "P": prod(support), "a": a, "residues": residues}


def verify_primorials():
    ps = primes(41)
    expected = (1, 3, 5, 9, 12, 17, 22, 27, 34, 41, 51, 57)
    result = []
    for count, length in enumerate(expected, 1):
        ps0 = ps[:count]
        quad = maximum(ps0, prefix, verify=count <= 10)
        assert quad["max"] == length
        result.append({"k": count, "p": ps0[-1], "P": prod(ps0), "next": ps[count],
                       "quad": quad})
    assert maximum(ps[:8], prefix, "classical")["max"] == 33
    return result


def verify_rankin():
    result = []
    for x, expected in ((1000, 1484), (3000, 5006), (10000, 18306)):
        ps = primes(x)
        best = {"lower_bound": 0}
        for stop, w, z, boundary in product((x, 3*x//2, 2*x), (2, 5), (11, 31, 61, 131),
                                            (x//3, x//2, 2*x//3)):
            length, survivors, assignment = rankin_cover(ps, stop, w, z, boundary)
            if length > best["lower_bound"]:
                best = {"lower_bound": length, "limit": x, "largest_prime": ps[-1],
                        "stop": stop, "w": w, "z": z, "boundary": boundary,
                        "presieve_survivors_in_stop": survivors,
                        "nonzero_residues": [(p, a) for p, a in sorted(assignment.items()) if a]}
        assert best["lower_bound"] == expected
        modulus, witness = verify_rankin_cover(ps, expected, dict(best["nonzero_residues"]))
        # Hex keeps exact integers portable across Python's decimal conversion limits.
        best.update(P=hex(modulus), a=hex(witness))
        result.append(best)
    return result


def main():
    centered, inert_prefix, saturation = verify_tables()
    cutoff, powers = verify_special_covers()
    print(json.dumps({"centered": centered, "inert_prefix": inert_prefix, "saturation": saturation,
                      "strict_cutoff": cutoff, "powers_of_four": powers,
                      "primorials": verify_primorials(), "rankin": verify_rankin()},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
