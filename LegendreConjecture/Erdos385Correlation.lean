module

public import LegendreConjecture.Erdos385Distinct
public import LegendreConjecture.Erdos385RowEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A shifted test involving four distinct prime labels

The integrated error at an anchor is a sum over the larger prime. All
terms with a repeated label in the mixed fourth moment contribute o(1)
in aggregate, uniformly in the lag. A one-sided bound for the remaining
signed sum at one lag would give a quarter-root margin at every endpoint.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Filter Finset
open scoped Topology

/-- The summand with the two signed deficits squared. -/
def mixedLoss (X s a : ℕ) : ℝ :=
  signedDeficit X a ^ 2 * signedDeficit X (a + s) ^ 2

/-- Each label in this signed sum is a different prime. -/
def distinctLoss (X s a : ℕ) : ℝ :=
  distinctFour (4 * X.sqrt).primesLE (primeRow X a) (primeRow X (a + s))

def distinctLag (X s : ℕ) : ℝ := ∑ a ∈ innerStarts X, distinctLoss X s a

/-- First sum the terms involving repeated labels at each anchor, then
take absolute values. No cancellation between anchors is needed. -/
def repetitionCost (X s : ℕ) : ℝ :=
  ∑ a ∈ innerStarts X, |mixedLoss X s a - distinctLoss X s a|

private theorem repetitionCost_le {X s : ℕ} (hN : 100 ≤ X.sqrt) (hs : s ≤ gridStep X)
    {K : ℝ} (he : ∀ t ≤ gridStep X,
      (∑ a ∈ innerStarts X, signedDeficit X (a + t) ^ 2) ≤ K) :
    repetitionCost X s ≤ 10 * rowBudget X.sqrt * K + 520 * X.sqrt * rowBudget X.sqrt ^ 2 := by
  let b := rowBudget X.sqrt
  have hb : 0 ≤ b := by unfold b rowBudget; positivity
  have h₀ := he 0 (Nat.zero_le _)
  simp only [add_zero] at h₀
  have hc : ((innerStarts X).card : ℝ) ≤ 40 * X.sqrt := by exact_mod_cast innerStarts_card_le hN
  calc
    _ ≤ ∑ a ∈ innerStarts X, (5 * b *
          (signedDeficit X a ^ 2 + signedDeficit X (a + s) ^ 2) + 13 * b ^ 2) := by
      apply sum_le_sum
      intro a ha
      exact distinctFour_error _ _ _
        (sum_primeRow_sq_le (by omega) (mem_filter.mp (mem_filter.mp ha).1).1)
        (sum_primeRow_sq_le (by omega) (shifted_mem_dyadic ha hs))
    _ ≤ 5 * b * (K + K) + (40 * X.sqrt) * (13 * b ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₀ (he s hs)) (by positivity))
        (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = _ := by dsimp only [b]; ring

theorem repetitionCost_bound_of_rh (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s ≤ gridStep X,
      repetitionCost X s ≤ C * (1 + Real.log (4 * (X.sqrt : ℝ)))^8 / X.sqrt := by
  obtain ⟨K, hK, he⟩ := signedDeficit_bound_of_rh rh
  refine ⟨10 * K + 520, by positivity, ?_⟩
  filter_upwards [he, eventually_ge_atTop (100^2 : ℕ)] with X hE hX s hs
  have hN := Nat.le_sqrt'.mpr hX
  have hp : 0 < (X.sqrt : ℝ) := by exact_mod_cast (show 0 < X.sqrt by omega)
  have hl := Real.log_nonneg (show 1 ≤ (X.sqrt : ℝ) by exact_mod_cast (show 1 ≤ X.sqrt by omega))
  have hl' : Real.log X.sqrt ≤ Real.log (4 * (X.sqrt : ℝ)) :=
    Real.log_le_log hp (by linarith)
  let L := 1 + Real.log (4 * (X.sqrt : ℝ))
  have h₁ : 1 ≤ L := by unfold L; linarith
  have hc : (1 + Real.log X.sqrt)^3 ≤ L^4 :=
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hl' 1) 3).trans
      (pow_le_pow_right₀ h₁ (by decide))
  have hE' (t : ℕ) (ht : t ≤ gridStep X) :=
    (hE t ht).trans (mul_le_mul_of_nonneg_left hc hK.le)
  refine (repetitionCost_le hN hs hE').trans_eq ?_
  unfold rowBudget L
  field_simp

theorem repetitionCost_vanishes_of_rh (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ s ≤ gridStep X, repetitionCost X s < ε := by
  obtain ⟨C, hC, hb⟩ := repetitionCost_bound_of_rh rh
  have ht : Tendsto (fun X : ℕ => 4 * (X.sqrt : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_nat_sqrt_atTop).const_mul_atTop (by norm_num)
  have hz := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 4) 0 8 (by norm_num)).comp ht
  have hm : Tendsto (fun X : ℕ => (C * 2^8) *
      (Real.log (4 * (X.sqrt : ℝ)) ^ 8 / (1 / 4 * (4 * (X.sqrt : ℝ)) + 0))) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, mul_zero] using hz.const_mul (C * 2^8)
  filter_upwards [hb, (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    hm.eventually (gt_mem_nhds hε)] with X hX hl hu s hs
  change 1 ≤ Real.log (4 * (X.sqrt : ℝ)) at hl
  refine (hX s hs).trans_lt (lt_of_le_of_lt ?_ hu)
  rw [show (1 : ℝ) / 4 * (4 * (X.sqrt : ℝ)) + 0 = X.sqrt by ring, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC.le

theorem distinctLag_approx (X s : ℕ) :
    |(∑ a ∈ innerStarts X, mixedLoss X s a) - distinctLag X s| ≤ repetitionCost X s := by
  rw [distinctLag, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- A sufficient one-sided estimate. No absolute values on the signed sum
and no estimate at any other lag are required. -/
def SmallDistinctLag : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∃ s, allowedLag X s ∧
    distinctLag X s ≤ (1 / 24000000 : ℝ)^4 - δ

theorem supplied_of_distinctLag (rh : RiemannHypothesis) (h : SmallDistinctLag) :
    ∀ᶠ X : ℕ in atTop, ∀ a ∈ innerStarts X, ∃ b ∈ Icc a (a + gridStep X), ¬thinAnchor X b := by
  obtain ⟨δ, hδ, hl⟩ := h
  filter_upwards [hl, repetitionCost_vanishes_of_rh rh hδ,
    tendsto_nat_sqrt_atTop.eventually eventually_smoothedPrimeMain_lower,
    eventually_ge_atTop (100^2 : ℕ)] with X hs hr hm hX a ha
  obtain ⟨s, hs, hsmall⟩ := hs
  have hd := (le_abs_self _).trans (distinctLag_approx X s)
  have hu := hd.trans_lt (hr s hs.2)
  have hN := Nat.le_sqrt'.mpr hX
  by_contra! ht
  have h₀ := signedDeficit_lower hN (mem_filter.mp (mem_filter.mp ha).1).1
    (ht a (mem_Icc.mpr (by omega))) hm
  have h₁ := signedDeficit_lower hN (shifted_mem_dyadic ha hs.2)
    (ht (a + s) (mem_Icc.mpr (by have := hs.2; omega))) hm
  have hh : (1 / 24000000 : ℝ)^4 ≤ ∑ b ∈ innerStarts X, mixedLoss X s b := by
    refine le_trans ?_ (single_le_sum (f := mixedLoss X s)
      (fun b _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ha)
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h₀ _) (pow_le_pow_left₀ (by norm_num) h₁ _)
      (sq_nonneg _) (sq_nonneg _)
  linarith only [hh, hu, hsmall]

theorem eventually_gain_of_distinctLag (rh : RiemannHypothesis) (h : SmallDistinctLag) :
    ∀ᶠ n : ℕ in atTop, n + (n.sqrt - 1) / 4 < F n :=
  eventually_gain_of_supplied_anchors (supplied_of_distinctLag rh h)

theorem overshootDiverges_of_distinctLag (rh : RiemannHypothesis) (h : SmallDistinctLag) :
    OvershootDiverges :=
  overshootDiverges_of_quarter_root (eventually_gain_of_distinctLag rh h)

end LegendreConjecture.Erdos385
