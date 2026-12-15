module

import LegendreConjecture.Erdos385Bounds
import LegendreConjecture.Erdos385Obstruction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
meta import LegendreConjecture.Erdos385
meta import Mathlib.Order.Interval.Finset.Nat

open LegendreConjecture.Erdos385

-- The original maximum, evaluated on a finite interval.
#guard (Finset.Icc 5 48).filter (fun n => F n ≤ n) =
    {6, 8, 12, 14, 18, 20, 24, 30, 32, 42, 44, 48}

-- The same question at a much larger endpoint, using the bounded quotient test.
#guard ((Finset.Icc 2 (267680 - 1 : ℕ).sqrt).filter fun p =>
    p.Prime ∧ 0 < 267680 % p ∧ 267680 % p < p ∧ p ≤ (267680 / p).minFac) = ∅

-- Equality at the requested margin is distinct from a strict overshoot.
example : 26 + 3 < F 26 ∧ F 26 ≤ 26 + 4 := by
  constructor
  · exact gain_of_semiprime (p := 5) (q := 5) (by norm_num) (by norm_num)
      le_rfl (by norm_num) (by norm_num)
  · have h := F_le_window_cap 26
    rw [show (26 - 1 : ℕ) = 5 ^ 2 by norm_num, Nat.sqrt_eq'] at h
    norm_num at h ⊢
    exact h

-- Three prime pairs certify the entire square cell, without evaluating its maxima.
private theorem bands_13053 : ThreeGoldbachBands 13053 := by
  intro j hj
  interval_cases j
  · exact ⟨94, by norm_num⟩
  · exact ⟨134, by norm_num⟩
  · exact ⟨164, by norm_num⟩

example {n : ℕ} (h₁ : 13052 ^ 2 ≤ n) (h₂ : n < 13053 ^ 2) : n + 1630 < F n :=
  gain_of_three_goldbach_bands (by decide) h₁ h₂ bands_13053

-- All eligible witness primes at 30 divide 30.
private theorem reach_30_le : F 30 ≤ 30 := by
  apply le_of_not_gt
  change ¬ (30 + 0 < F 30)
  rw [gain_iff_quotient]
  rintro ⟨p, hp, hprime, hr, _⟩
  have hlo := (Finset.mem_Icc.mp hp).1
  have hhi := (Finset.mem_Icc.mp hp).2.trans_lt (Nat.sqrt_lt'.mpr (by decide : 30 - 1 < 6 ^ 2))
  interval_cases p <;> norm_num at *

example : (30 - 7).Prime := by
  have hp : FirstMissingPrime 30 7 := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    intro q hq hprime
    have hlo := hprime.two_le
    interval_cases q <;> norm_num at *
  exact (first_missing_window_iff hp (by decide)).mp
    (fun _ _ hm hm₁ hc => (reach_le_F hm₁ hm hc).trans reach_30_le) |>.2

-- At margin one the shifted primorial blocks all four positions, including 28.
example {m : ℕ} (hl : 25 ≤ m) (hu : m < 29) : m + m.minFac ≤ 30 :=
  shifted_primorial_obstructs (B := 4) (h := 1) (n := 29) (by decide) (by decide) hl hu

-- At the largest allowed margin the model has both dyadic endpoints and two neighbors.
example : ((Finset.Icc 64 128).filter fun n => modelReach n ≤ n + 2).card = 4 :=
  modelReach_exact_card (X := 64) (h := 2) (k := 6) (by decide) (by decide) (by
    rw [show 64 = (8 : ℕ)^2 by decide, Nat.sqrt_eq'])

example (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y a : ℕ, Y ≤ a →
      ((intervalExceptions a Y h).card : ℝ) ≤ C * (Y : ℝ)^(4/5 + ε) :=
  interval_exception_bound h hε

open Filter in
example (rh : RiemannHypothesis) (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((dyadicExceptions X h).card : ℝ) ≤ (X : ℝ)^(2/5 + ε) :=
  dyadic_exception_bound_of_rh rh h hε

open Filter in
example (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((dyadicExceptions X (X.sqrt / 4)).card : ℝ) ≤ C * (1 + Real.log X)^5 * X.sqrt :=
  dyadic_growing_margin_bound_of_rh rh

#print axioms LegendreConjecture.Erdos385.rosserLowerLinearSieve
#print axioms LegendreConjecture.Erdos385.interval_exception_bound
#print axioms LegendreConjecture.Erdos385.dyadic_exception_bound_of_rh
