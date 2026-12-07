/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified for the LegendreConjecture port.
Kept the Legendre and Oppermann statements.
-/
module

public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace ConjectureMachines

/-- **Legendre's conjecture** (one of Landau's four problems, 1912): for every `n ≥ 1` there is
a prime `p` with `n ^ 2 < p < (n + 1) ^ 2`. -/
def LegendreConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- **Oppermann's conjecture** (Ludvig Oppermann, 1877): for every `n ≥ 2` there is a prime `p`
with `n ^ 2 - n < p < n ^ 2` and a prime `p` with `n ^ 2 < p < n ^ 2 + n`. -/
def OppermannConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∃ p : ℕ, p.Prime ∧ n ^ 2 - n < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n ^ 2 + n)

end ConjectureMachines
