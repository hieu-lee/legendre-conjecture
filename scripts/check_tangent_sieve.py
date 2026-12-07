"""Evaluate the finite lower bound in TangentSieve.lean with integer arithmetic."""

import argparse
from math import comb, isqrt


def prime_flags(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes((limit - p * p) // p + 1)
    return flags


def counts(n, order):
    if n < 7 or order < 1 or order % 2 == 0:
        raise ValueError("The lower bound requires n ≥ 7 and a positive odd order.")
    start = n * n + 1
    end = n * n + 2 * n
    width = end - start + 1
    z = isqrt(isqrt(n))
    primes = prime_flags(n)
    multiplicities = bytearray(width)
    allowed = bytearray([1]) * (2 * n + 2)
    interval_primes = bytearray([1]) * width

    for p in range(2, n + 1):
        if not primes[p]:
            continue
        first = -start % p
        interval_primes[first::p] = bytes((width - 1 - first) // p + 1)
        if 2 * p <= n:
            for j in range(first, width, p):
                multiplicities[j] += 1
        if p <= z:
            allowed[p::p] = bytes((len(allowed) - 1 - p) // p + 1)

    # An integer hit k > 0 times contributes -choose(k - 1, order).
    rough = multiplicities.count(0)
    lower_sieve = rough - sum(
        multiplicities.count(k) * comb(k - 1, order)
        for k in range(order + 1, max(multiplicities) + 1)
    )
    pair_bound = sum(
        allowed[q]
        for p in range(n // 2 + 1, n + 1) if allowed[p]
        for q in range((start - 1) // p + 1, end // p + 1)
    )
    lower = lower_sieve - pair_bound
    actual = sum(interval_primes)
    if lower > actual:
        raise ArithmeticError("The finite lower bound exceeds the independent prime count.")
    return z, lower_sieve, pair_bound, lower, actual


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="+")
    parser.add_argument("--order", type=int, default=7)
    args = parser.parse_args()
    print("n order z Bonferroni pair_upper prime_lower prime_count")
    for n in args.n:
        print(n, args.order, *counts(n, args.order))
