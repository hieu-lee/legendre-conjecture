#!/usr/bin/env python3
"""Replay the finite certificates for Breakthrough 11 using only the stdlib."""

from fractions import Fraction
from itertools import product
from math import isqrt, prod


RANK_PRIME = 65521


def primes_through(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def factor_interval(n, primes):
    start = n * n + 1
    stop = (n + 1) ** 2
    cofactors = list(range(start, stop))
    rows = [{} for _ in cofactors]
    for p in primes:
        if p > n:
            break
        for i in range(-start % p, len(cofactors), p):
            e = 0
            while cofactors[i] % p == 0:
                cofactors[i] //= p
                e += 1
            rows[i][p] = e
    for row, q in zip(rows, cofactors):
        if q > 1:
            row[q] = 1
    return rows


def incidences(n, p):
    lo, hi = n * n, n * n + 2 * n
    return tuple(range((lo // p + 1) * p, hi + 1, p))


def patterns(n, rows):
    """Read both configurations from even rows, checking every incidence."""
    support = {p for row in rows for p in row}
    first, second = [], []
    for m, row in enumerate(rows, n * n + 1):
        if row.get(2) != 1 or len(row) not in (2, 3):
            continue
        if len(row) == 2:
            p, = row.keys() - {2}
            if row[p] != 2 or p > n:
                continue
            for sign in (-1, 1):
                q = 2 * p + sign
                if q in support and incidences(n, p) == tuple(sorted((m, p * q))):
                    if incidences(n, q) == (p * q,):
                        first.append((p, q))
        else:
            p, r = sorted(row.keys() - {2})
            if row[p] != 1 or row[r] != 1 or r > n:
                continue
            for sign in (-1, 1):
                q, s = 2 * p + sign, 2 * r + sign
                if not n < q < s or q not in support or s not in support:
                    continue
                if incidences(n, q) == (r * q,) and incidences(n, s) == (p * s,):
                    if (incidences(n, p) == tuple(sorted((m, p * s)))
                            and incidences(n, r) == tuple(sorted((m, r * q)))):
                        second.append((p, r, q, s))
    return sorted(first), sorted(second)


def check_functionals(n, rows, first, second):
    seen = set()
    for lock in [*first, *second]:
        assert seen.isdisjoint(lock), (n, lock)
        seen.update(lock)

    for p, q in first:
        for m in set(incidences(n, p)) | set(incidences(n, q)):
            row = rows[m - n * n - 1]
            assert (row.get(p, 0) + row.get(q, 0)) % 2 == 0, (n, m, p, q)
    for lock in second:
        for m in {m for p in lock for m in incidences(n, p)}:
            row = rows[m - n * n - 1]
            assert sum(s * row.get(p, 0) for s, p in zip((1, -1, 1, -1), lock)) == 0


def reduced_rows(n, rows):
    """Use one row with each large prime as its pivot."""
    pivots = {}
    reduced = []
    for row in rows:
        large = max(row)
        if large <= n:
            reduced.append(row)
        else:
            small = {p: e for p, e in row.items() if p != large}
            if large not in pivots:
                pivots[large] = small
            else:
                for p, e in pivots[large].items():
                    small[p] = small.get(p, 0) - e
                reduced.append(small)
    return reduced


def binary_rank(rows, index):
    basis = {}
    for row in rows:
        bits = sum(1 << index[p] for p, e in row.items() if e % 2)
        while bits:
            i = bits.bit_length()
            if i not in basis:
                basis[i] = bits
                break
            bits ^= basis[i]
    return len(basis)


def modular_rank(rows, prime):
    basis = {}
    for row in rows:
        v = {p: e % prime for p, e in row.items() if e % prime}
        while v:
            p = min(v)
            a = v.pop(p)
            if p not in basis:
                inverse = pow(a, -1, prime)
                basis[p] = {q: b * inverse % prime for q, b in v.items()}
                break
            for q, b in basis[p].items():
                r = (v.get(q, 0) - a * b) % prime
                if r:
                    v[q] = r
                else:
                    v.pop(q, None)
    return len(basis)


def check_ranks(n, rows, first, second):
    reduced = reduced_rows(n, rows)
    small = sorted({p for row in rows for p in row if p <= n})
    index = {p: i for i, p in enumerate(small)}
    assert binary_rank(reduced, index) == len(small) - len(first) - len(second), n
    # A nonzero modular minor is a nonzero integer minor. The displayed
    # disjoint functionals give the matching upper bound in characteristic zero.
    assert modular_rank(reduced, RANK_PRIME) == len(small) - len(second), n


def verify_locks():
    direct = (705, 2856, 27060, 27359, 40204, 41918, 52030)
    primes = primes_through(max(direct))
    assert all(RANK_PRIME % p for p in primes if p <= isqrt(RANK_PRIME))
    count_i, count_ii = 0, 0
    for n in range(1, 2001):
        rows = factor_interval(n, primes)
        first, second = patterns(n, rows)
        check_functionals(n, rows, first, second)
        check_ranks(n, rows, first, second)
        count_i += len(first)
        count_ii += len(second)

        for d in range(1, n + 1):
            step = 2 * d
            while step <= n:
                step *= 2
            b = n * n // step + 1
            assert 1 <= b <= n and n * n < step * b <= n * n + 2 * n

    print(f"n = 1..2000: exact ranks and all small supports; {count_i} Type I, {count_ii} Type II")
    expected = {
        705: ([(499, 997)], []),
        2856: ([], [(2011, 2029, 4021, 4057)]),
        27060: ([], [(18787, 19489, 37573, 38977), (18899, 19373, 37799, 38747)]),
        27359: ([], [(19301, 19391, 38603, 38783), (19319, 19373, 38639, 38747)]),
        40204: ([(28429, 56857)], [(28411, 28447, 56821, 56893)]),
        41918: ([(29641, 59281)], [(29611, 29671, 59221, 59341)]),
        52030: ([(36791, 73583)], [(36761, 36821, 73523, 73643)]),
    }
    for n in direct:
        rows = factor_interval(n, primes)
        first, second = patterns(n, rows)
        check_functionals(n, rows, first, second)
        assert (first, second) == expected[n], n
        print(f"n = {n}: Type I {first}, Type II {second}")
        if n == 40204:
            check_ranks(n, rows, first, second)
            print("  exact defects: 1 over Q and 2 over F2 (one even Smith invariant)")


def sandwich(n, q, a, b):
    lo, hi = n * n + 1, n * n + 2 * n
    return lo ** a <= q * hi ** b and q * lo ** b <= hi ** a


def verify_words():
    xs = (117, 119, 119, 120, 120)
    ys = (102, 102, 104, 105, 105)
    assert all(101 <= m <= 120 for m in xs + ys)
    assert len(xs) + len(ys) == 10 and prod(xs) == 2 * prod(ys)
    assert not any(sandwich(10, 2, a, b) for a, b in product(range(10), repeat=2)
                   if a + b < 10)
    print("L1(10, 2) = 10, by exact integer bounds and a word of length 10")

    for n, nearest, expected in ((5, 1, 11), (7, 0, 18)):
        q = 7
        endpoints = (n * n + 1) * (n * n + 2 * n)
        assert q * q < endpoints
        assert (q ** 4 > endpoints) == (nearest == 1)
        length, a, b = min((a + b, a, b) for a, b in product(range(40), repeat=2)
                           if sandwich(n, q, a, b))
        assert length == expected and a - b == nearest
        print(f"n = {n}, q = 7: nearest D = {nearest}, endpoint bound {length} (A,B) = {a,b}")

    checked = 0
    for n in range(1, 2001):
        ratio = Fraction(1)
        for a in range(1, isqrt(n) + 1):
            if a * (a + 1) >= n:
                break
            k = n + a + 1
            m, m1 = (n - a) * k, (n - a + 1) * k
            assert n * n < m < m1 <= n * n + 2 * n
            assert 1 < Fraction(m1, m) < 2
            ratio *= Fraction(m1, m)
            assert ratio == Fraction(n, n - a)
            checked += 1
    print(f"{checked} consecutive ratios and telescoping identities verified")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the certificate assertions are checked.")
    verify_locks()
    verify_words()
