module

public import LegendreConjecture.Erdos385TypeII
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting the remaining pairing by the product of the two Möbius divisors

No distribution estimates are assumed in the partition. The final
implication distinguishes the inner estimate from the unresolved
lower bound beyond the product cutoff.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Vaughan

open Finset Filter
open scoped ArithmeticFunction.Moebius

def factors (D V m : ℕ) : Finset (ℕ × ℕ) :=
  m.divisorsAntidiagonal.filter fun z => D < z.1 ∧ V < z.2

def divisorPairWeight (V : ℕ) (z w : ℕ × ℕ) : ℝ :=
  (μ z.1 : ℝ) * cofactor V z.2 * ((μ w.1 : ℝ) * cofactor V w.2)

def restrictedPairing (D V X a : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ m ∈ strip X a, ∑ z ∈ factors D V m,
    ∑ w ∈ factors D V (partner X a m) with P (z.1 * w.1), divisorPairWeight V z w

theorem compositeTerm_split (D V X a T : ℕ) :
    compositeTerm D V X a =
      restrictedPairing D V X a (· ≤ T) + restrictedPairing D V X a (T < ·) := by
  unfold compositeTerm pairing restrictedPairing
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [remainder_apply, remainder_apply, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  simp only [factors, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  unfold divisorPairWeight
  split_ifs <;> first | omega | ring

def mobiusCutoff (X : ℕ) : ℕ := ⌊(X.sqrt : ℝ) ^ (17 / 100 : ℝ)⌋₊

def powerCutoff (X : ℕ) : ℕ := ⌊(X.sqrt : ℝ) ^ (1 / 50 : ℝ)⌋₊

def productCutoff (X : ℕ) : ℕ := ⌊(X.sqrt : ℝ) ^ (31 / 50 : ℝ)⌋₊

/-- All the terms except for the joint tail. -/
def innerMass (X a : ℕ) : ℝ :=
  principal (mobiusCutoff X) (powerCutoff X) X a +
    restrictedPairing (mobiusCutoff X) (powerCutoff X) X a (· ≤ productCutoff X)

/-- Both Möbius divisors are large and their product exceeds N^(31/50). -/
def outerMass (X a : ℕ) : ℝ :=
  restrictedPairing (mobiusCutoff X) (powerCutoff X) X a (productCutoff X < ·)

theorem pairing_eq_mass (X a : ℕ) :
    pairing X a primeLog primeLog = innerMass X a + outerMass X a := by
  rw [pairing_eq (mobiusCutoff X) (powerCutoff X), compositeTerm_split _ _ _ _ (productCutoff X),
    innerMass, outerMass, add_assoc]

theorem failure_forces_outer {X a n : ℕ} (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (h₁ : a + gridStep X ≤ n) (h₂ : n < a + 2 * gridStep X)
    (h : F n ≤ n + 2 * X.sqrt / 5) :
    outerMass X a = -innerMass X a := by
  have hh := failure_forces_identity ha hN h₁ h₂ h (mobiusCutoff X) (powerCutoff X)
  rw [compositeTerm_split _ _ _ _ (productCutoff X)] at hh
  unfold innerMass outerMass
  linarith only [hh]

def InnerLower : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ a ∈ innerStarts X, (X.sqrt : ℝ) / 100 ≤ innerMass X a

def OuterLower : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ a ∈ innerStarts X, -(X.sqrt : ℝ) / 100 < outerMass X a

theorem gain_of_outer (hi : InnerLower) (ho : OuterLower) :
    ∀ᶠ n : ℕ in atTop, n + 2 * (n.sqrt - 1) / 5 < F n := by
  apply eventually_gain_of_inner_cells (fun t => 2 * t / 5) (fun _ _ h => by dsimp; omega)
  filter_upwards [hi, ho, eventually_ge_atTop (100 ^ 2 : ℕ)] with X h₁ h₂ hX a ha n hn hn'
  by_contra! h
  have he := failure_forces_outer ha (Nat.le_sqrt'.mpr hX) hn hn' h
  linarith only [he, h₁ a ha, h₂ a ha]

theorem overshootDiverges_of_outer (hi : InnerLower) (ho : OuterLower) :
    OvershootDiverges := by
  rw [overshootDiverges_iff]
  intro h
  filter_upwards [gain_of_outer hi ho, eventually_ge_atTop ((5 * h + 1) ^ 2)] with n hn hs
  have := Nat.le_sqrt'.mpr hs
  omega

end LegendreConjecture.Erdos385.Vaughan
