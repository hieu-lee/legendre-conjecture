"""Emit a standalone Lean proof for a single square cell, using integer arithmetic.

Run with a square index t and an optional positive loss constant (default 6).
The emitted proof verifies all primality certificates and interval endpoints.
A search failure makes no assertion about the truth of the inequality.
"""

import argparse
from functools import cache
from math import isqrt


@cache
def factors(n):
    """Distinct prime factors by trial division, independent of the mirror sieve."""
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        out.append(n)
    return tuple(out)


def prime(n):
    return n == 2 or n > 2 and n % 2 == 1 and all(n % p for p in range(3, isqrt(n) + 1, 2))


def lucas(n):
    qs = factors(n - 1)
    root = next(a for a in range(2, n) if all(pow(a, (n - 1) // q, n) != 1 for q in qs))
    return f".lucas {{ root := {root}, primeFactors := {list(qs)} }}"


def prime_proof(n):
    if n < 1024:
        return "by norm_num"
    stack = [n]
    cert = {}
    while stack:
        p = stack.pop()
        if p >= 1024 and p not in cert:
            cert[p] = lucas(p)
            stack.extend(factors(p - 1))
    return "by\n  primality (cert := .witnesses [\n    " + ",\n    ".join(cert.values()) + "])"


def next_piece(t, x, h):
    for c in range(t + 1, t + 1025):
        d = isqrt(c * c - x) + 1
        if (c + d) % 2 == 0:
            d += 1
        while d < c:
            p, q = c - d, c + d
            y = p * q + p - h
            if y <= x:
                break
            if prime(p) and prime(q):
                return p, q, y
            d += 2
    raise ValueError(f"Search incomplete at t={t}, x={x}, h={h}")


def proof(t, constant):
    y = isqrt(isqrt(t**3 - 1)) + 1
    h = max(0, t - constant * y)
    x, end = t * t, (t + 1) ** 2
    pieces = []
    while x < end:
        p, q, y = next_piece(t, x, h)
        pieces.append((p, q, x, y))
        x = y
    print("""module

public import LegendreConjecture.Erdos385Bridge
import Mathlib.Tactic.Primality

open LegendreConjecture.Erdos385 Finset
""")
    for p in sorted({b for p, q, _, _ in pieces for b in (p, q)}):
        print(f"private theorem prime{p} : Nat.Prime {p} := {prime_proof(p)}\n")
    bridge = f"Bridge (range {t + 1}) {h} {end}"
    for i, (p, q, x, y) in reversed(list(enumerate(pieces))):
        rest = "(.done (by decide +kernel))" if i + 1 == len(pieces) else f"piece{i+1}"
        print(f"""private theorem piece{i} :
    {bridge} {x} :=
  .pair (p := {p}) (q := {q}) (y := {y})
    (mem_range.mpr (by decide +kernel))
    prime{p} prime{q} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) {rest}
""")
    print(f"""public theorem square_{t} (n : ℕ)
    (hn : {t} ^ 2 ≤ n) (hu : n < {t + 1} ^ 2) :
    n + ({t} - {constant} * (Nat.sqrt (Nat.sqrt ({t} ^ 3 - 1)) + 1)) < F n := by
  have h : {t} - {constant} * (Nat.sqrt (Nat.sqrt ({t} ^ 3 - 1)) + 1) = {h} := by
    decide +kernel
  rw [h]
  exact piece0.gain (mem_Ico.mpr ⟨hn, hu⟩)

public theorem minor_{t} :
    ∃ ρ, cellMinors ({t} ^ 2) (2 * {t} + 1) {h} (range {t+1}) ρ = 1 :=
  bridge_iff_unit_minor.mp piece0

set_option linter.hashCommand false

/-- info: 'square_{t}' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_{t}

/-- info: 'minor_{t}' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minor_{t}""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("t", type=int)
    parser.add_argument("constant", type=int, nargs="?", default=6)
    args = parser.parse_args()
    if not (2 <= args.t < 2**32 and 1 <= args.constant <= 2**32):
        parser.error("require 2 ≤ t < 2^32 and 1 ≤ constant ≤ 2^32")
    proof(args.t, args.constant)
