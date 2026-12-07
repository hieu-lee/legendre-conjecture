/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified for the LegendreConjecture port.
Kept the primality equivalence and adapted the module import.
-/
module

public import LegendreConjecture.Cryptids.Goldbach21

@[expose] public section

namespace ConjectureMachines.Goldbach21.Semantics

open Turing (Dir)
open StateTransition
open ConjectureMachines.Goldbach21

/-- Equivalence between `IsPrime` in `Cryptids.Goldbach21` and Mathlib's `Nat.Prime`. -/
theorem isPrime_iff_prime (n : ℕ) : IsPrime n ↔ Nat.Prime n :=
  Nat.prime_def_lt'.symm

end ConjectureMachines.Goldbach21.Semantics
