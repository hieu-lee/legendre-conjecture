module

public import LegendreConjecture.Erdos385GridEnergy
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Positivity

/-! # A shifted correlation test for the common determinant

A defect in the cell starting at a + r forces a full energy loss at
both a and a + s for *every* s between zero and r. One small shifted
correlation at each scale would therefore suffice for the pointwise
problem. Its known upper bound still has a factor of order log³ X.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Filter Finset MeasureTheory
open scoped ENNReal

/-- The least energy cost of a thin anchor. -/
def lossUnit (X : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((X.sqrt : ℝ) / (400 * 60000 ^ 2))

/-- Stop charging once the entire loss from one thin anchor has been paid. -/
def localCharge (X a : ℕ) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  min (lossUnit X) (∫⁻ u in exceptionLogInterval X a, g u)

/-- Correlate the capped losses of a nonnegative density on two grids. -/
def shiftedCharge (X s : ℕ) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ a ∈ innerStarts X, localCharge X a g * localCharge X (a + s) g

def errorDensity (X : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((smoothedPrimeProducts X.sqrt u - smoothedPrimeMain X.sqrt u) ^ 2)

def anchorLoss (X a : ℕ) : ℝ≥0∞ := localCharge X a (errorDensity X)

def lagCost (X s : ℕ) : ℝ≥0∞ := shiftedCharge X s (errorDensity X)

/-- The two intervals in each comparison are disjoint for these shifts. -/
def allowedLag (X s : ℕ) : Prop :=
  X.sqrt / 20 < s ∧ s ≤ gridStep X

theorem lag_disjoint {X a s : ℕ} (hN : 100 ≤ X.sqrt) (ha : a ∈ innerStarts X)
    (hs : allowedLag X s) :
    Disjoint (exceptionLogInterval X a) (exceptionLogInterval X (a + s)) := by
  have ha' := (mem_filter.mp (mem_filter.mp ha).1).1
  have ha'' := (mem_filter.mp ha).2
  obtain ⟨hs₁, hs₂⟩ := hs
  exact disjoint_exceptionLogInterval (by omega) ha'
    (mem_Icc.mpr ⟨by have := (mem_Icc.mp ha').1; omega, by omega⟩) (by omega)

/-- The established global estimate does not need any decorrelation. -/
theorem lagCost_le_energy {X : ℕ} (hN : 100 ≤ X.sqrt) (s : ℕ) :
    lagCost X s ≤ primeProductEnergy X.sqrt * lossUnit X := by
  have hdisj : (↑(innerStarts X) : Set ℕ).PairwiseDisjoint (exceptionLogInterval X) := by
    intro a ha b hb hab
    have hd {i j : ℕ} (hi : i ∈ innerStarts X) (hj : j ∈ innerStarts X) (h : i < j) :
        Disjoint (exceptionLogInterval X i) (exceptionLogInterval X j) := by
      have hi' := (mem_filter.mp hi).1
      have hj' := (mem_filter.mp hj).1
      have hsep := gridStarts_separated hi' hj' h
      unfold gridStep at hsep
      exact disjoint_exceptionLogInterval (by omega) (mem_filter.mp hi').1 (mem_filter.mp hj').1
        (by omega)
    rcases lt_or_gt_of_ne hab with hl | hl
    · exact hd ha hb hl
    · exact (hd hb ha hl).symm
  have hsum : (∑ a ∈ innerStarts X, anchorLoss X a) ≤ primeProductEnergy X.sqrt := by
    calc
      _ ≤ ∑ a ∈ innerStarts X, ∫⁻ u in exceptionLogInterval X a,
          ENNReal.ofReal ((smoothedPrimeProducts X.sqrt u - smoothedPrimeMain X.sqrt u) ^ 2) :=
        sum_le_sum fun _ _ => min_le_right _ _
      _ ≤ _ := by
        rw [← lintegral_biUnion_finset hdisj (fun _ _ => measurableSet_Ioc)]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum zero_le)
  rw [sum_mul]
  unfold lagCost shiftedCharge
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le

theorem lagCost_bound_of_rh (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ s : ℕ,
      lagCost X s ≤ ENNReal.ofReal (K * X.sqrt * (1 + Real.log X.sqrt)^3) * lossUnit X := by
  obtain ⟨K, hK, hb⟩ := gridProfile.energy_of_rh rh
  refine ⟨K, hK, ?_⟩
  filter_upwards [tendsto_nat_sqrt_atTop.eventually hb,
    eventually_ge_atTop (100 ^ 2 : ℕ)] with X hE hX s
  exact (lagCost_le_energy (Nat.le_sqrt'.mpr hX) s).trans (mul_le_mul_of_nonneg_right hE zero_le)

/-- A single inexpensive lag suffices. The bound is required only eventually,
and the lag can be chosen separately at every scale. -/
def SmallLag : Prop :=
  ∀ᶠ X : ℕ in atTop, ∃ s, allowedLag X s ∧ lagCost X s < (lossUnit X) ^ 2

private theorem anchorLoss_eq {X a : ℕ} (hN : 100 ≤ X.sqrt) (ha : a ∈ Icc X (2 * X))
    (ht : thinAnchor X a)
    (hm : ∀ u : ℝ, Real.exp u ∈ Set.Icc (99 / 100 : ℝ) (21 / 10) →
      (X.sqrt : ℝ) / 30000 ≤ smoothedPrimeMain X.sqrt u) :
    anchorLoss X a = lossUnit X :=
  min_eq_left (thinAnchor_energy hN ha ht hm)

private theorem exists_supplied_anchor {X a s : ℕ} (hN : 100 ≤ X.sqrt)
    (hm : ∀ u : ℝ, Real.exp u ∈ Set.Icc (99 / 100 : ℝ) (21 / 10) →
      (X.sqrt : ℝ) / 30000 ≤ smoothedPrimeMain X.sqrt u)
    (ha : a ∈ innerStarts X) (hs : allowedLag X s)
    (hsmall : lagCost X s < (lossUnit X) ^ 2) :
    ∃ b ∈ Icc a (a + gridStep X), ¬thinAnchor X b := by
  by_contra! h
  have ha' := (mem_filter.mp (mem_filter.mp ha).1).1
  have ha'' := (mem_filter.mp ha).2
  have h₁ := anchorLoss_eq hN ha' (h a (mem_Icc.mpr ⟨le_rfl, by omega⟩)) hm
  have hs' := hs.2
  have h₂ := anchorLoss_eq hN (a := a + s) (mem_Icc.mpr (by
    have := mem_Icc.mp ha'
    omega)) (h (a + s) (mem_Icc.mpr ⟨by omega, by omega⟩)) hm
  have he : anchorLoss X a * anchorLoss X (a + s) ≤ lagCost X s :=
    single_le_sum (f := fun b => anchorLoss X b * anchorLoss X (b + s))
      (fun _ _ => zero_le) ha
  rw [h₁, h₂, ← pow_two] at he
  exact hsmall.not_ge he

/-- A supplied anchor anywhere in the shift range covers the following two blocks. -/
theorem unit_minor_of_supplied_anchor {X a b : ℕ} (hb : b ∈ Icc a (a + gridStep X))
    (ht : ¬thinAnchor X b)
    (S : Finset ℕ) (hS : (S.card : ℝ) * (Real.log (4 * (X.sqrt : ℝ))) ^ 2 ≤
      (X.sqrt : ℝ) / 60000) :
    ∃ ρ, cellMinors (a + gridStep X) (2 * gridStep X) (X.sqrt / 4) (gridBand X \ S) ρ = 1 := by
  have hsub : ¬nearPrimes X b ⊆ S := fun h =>
    ht ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (sq_nonneg _)).trans hS)
  obtain ⟨p, hp, hpS⟩ := not_subset.mp hsub
  have hband := (bridge_of_nearPrime hp).1
  obtain ⟨hp, hq, hpq, hlo, _, hm, hu⟩ := mem_nearPrimes.mp hp
  rw [← bridge_iff_unit_minor]
  apply bridge_of_hits
  intro n hn
  rw [mem_Ico] at hn
  rw [mem_Icc] at hb
  unfold gridStep at *
  exact ⟨p, mem_sdiff.mpr ⟨hband, hpS⟩, primeHit_iff_product.mpr
    ⟨b / p, hp, hpq, by rwa [hq.minFac_eq], by omega, by omega⟩⟩

/-- All integer contractions are subject to the common loss. Here a single
shifted comparison gives a unit row minor even at the quarter-root margin. -/
theorem unit_minor_of_small_lag {X a s : ℕ} (hN : 100 ≤ X.sqrt)
    (hm : ∀ u : ℝ, Real.exp u ∈ Set.Icc (99 / 100 : ℝ) (21 / 10) →
      (X.sqrt : ℝ) / 30000 ≤ smoothedPrimeMain X.sqrt u)
    (ha : a ∈ innerStarts X) (hs : allowedLag X s)
    (hsmall : lagCost X s < (lossUnit X) ^ 2)
    (S : Finset ℕ) (hS : (S.card : ℝ) * (Real.log (4 * (X.sqrt : ℝ))) ^ 2 ≤
      (X.sqrt : ℝ) / 60000) :
    ∃ ρ, cellMinors (a + gridStep X) (2 * gridStep X) (X.sqrt / 4) (gridBand X \ S) ρ = 1 := by
  obtain ⟨b, hb, ht⟩ := exists_supplied_anchor hN hm ha hs hsmall
  exact unit_minor_of_supplied_anchor hb ht S hS

theorem eventually_gain_of_supplied_anchors
    (h : ∀ᶠ X : ℕ in atTop, ∀ a ∈ innerStarts X, ∃ b ∈ Icc a (a + gridStep X), ¬thinAnchor X b) :
    ∀ᶠ n : ℕ in atTop, n + (n.sqrt - 1) / 4 < F n := by
  apply eventually_gain_of_inner_cells (fun t => t / 4) (fun _ _ h => by dsimp; omega)
  filter_upwards [h] with X hX a ha n hn hi
  obtain ⟨b, hb, ht⟩ := hX a ha
  have hw := unit_minor_of_supplied_anchor hb ht ∅ (by
    rw [card_empty, Nat.cast_zero, zero_mul]
    positivity)
  rw [← bridge_iff_unit_minor] at hw
  exact hw.gain (mem_Ico.mpr ⟨hn, by omega⟩)

theorem eventually_gain_of_smallLag (h : SmallLag) :
    ∀ᶠ n : ℕ in atTop, n + (n.sqrt - 1) / 4 < F n := by
  apply eventually_gain_of_supplied_anchors
  filter_upwards [h, tendsto_nat_sqrt_atTop.eventually eventually_smoothedPrimeMain_lower,
    eventually_ge_atTop (100 ^ 2 : ℕ)] with X hs hm hX a ha
  obtain ⟨s, hs, hsmall⟩ := hs
  exact exists_supplied_anchor (Nat.le_sqrt'.mpr hX) hm ha hs hsmall

theorem overshootDiverges_of_quarter_root
    (h : ∀ᶠ n : ℕ in atTop, n + (n.sqrt - 1) / 4 < F n) : OvershootDiverges := by
  rw [overshootDiverges_iff]
  intro m
  filter_upwards [h, eventually_ge_atTop ((4 * m + 1) ^ 2)] with n hn hm
  have := Nat.le_sqrt'.mpr hm
  omega

theorem overshootDiverges_of_smallLag (h : SmallLag) : OvershootDiverges :=
  overshootDiverges_of_quarter_root (eventually_gain_of_smallLag h)

/-- A single plateau of total mass 41 loss units defeats every allowed lag
on a square scale. This is a model of nonnegative energy alone. It makes
no assertion that the arithmetic error can have this shape. -/
theorem plateau_obstruction (N : ℕ) (hN : 100 ≤ N) :
    ∃ g : ℝ → ℝ≥0∞, (∫⁻ u, g u) = 41 * lossUnit (N ^ 2) ∧
      ∀ s : ℕ, allowedLag (N ^ 2) s → (lossUnit (N ^ 2)) ^ 2 ≤ shiftedCharge (N ^ 2) s g := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let J := Set.Ioc (-(1 / (400 * (N : ℝ)))) (1 / (10 * (N : ℝ)))
  let z := ENNReal.ofReal (((N : ℝ) / 60000) ^ 2)
  let g := J.indicator (fun _ => z)
  have hc (s : ℕ) (hs : s ≤ gridStep (N ^ 2)) :
      localCharge (N ^ 2) (N ^ 2 + s) g = lossUnit (N ^ 2) := by
    rw [gridStep, Nat.sqrt_eq'] at hs
    have hr : 1 ≤ (((N ^ 2 + s : ℕ) : ℝ) / (N : ℝ)^2) := by
      rw [one_le_div (by positivity)]
      push_cast
      exact le_add_of_nonneg_right (by positivity)
    have hlog := Real.log_nonneg hr
    have hlog' : Real.log (((N ^ 2 + s : ℕ) : ℝ) / (N : ℝ)^2) ≤ 1 / (10 * (N : ℝ)) := by
      refine (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hr)).trans ?_
      push_cast
      have he : (10 : ℝ) * s ≤ N := by exact_mod_cast (by omega : 10 * s ≤ N)
      field_simp
      nlinarith
    have hsub : exceptionLogInterval (N ^ 2) (N ^ 2 + s) ⊆ J := by
      unfold exceptionLogInterval J
      rw [Nat.sqrt_eq']
      exact Set.Ioc_subset_Ioc (by linarith) hlog'
    have he : (∫⁻ u in exceptionLogInterval (N ^ 2) (N ^ 2 + s), g u) = lossUnit (N ^ 2) := by
      rw [show g = J.indicator (fun _ => z) from rfl, lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
        lintegral_const, Measure.restrict_apply_univ, volume_exceptionLogInterval]
      unfold z lossUnit
      rw [Nat.sqrt_eq', ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    rw [localCharge, he, min_self]
  refine ⟨g, ?_, ?_⟩
  · unfold g J
    rw [lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioc]
    unfold z lossUnit
    rw [Nat.sqrt_eq', ← ENNReal.ofReal_mul (by positivity),
      show (41 : ℝ≥0∞) = ENNReal.ofReal 41 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp
    ring
  · intro s hs
    have ha : N ^ 2 ∈ innerStarts (N ^ 2) := by
      have hlow : N ≤ N ^ 2 := by nlinarith
      simp only [innerStarts, gridStarts, gridStep, Nat.sqrt_eq', mem_filter, mem_Icc]
      exact ⟨⟨⟨le_rfl, by omega⟩, by simp⟩, by omega⟩
    have h₀ := hc 0 (Nat.zero_le _)
    rw [add_zero] at h₀
    rw [pow_two]
    exact (congrArg₂ (· * ·) h₀ (hc s hs.2)).ge.trans
      (single_le_sum (f := fun a => localCharge (N ^ 2) a g * localCharge (N ^ 2) (a + s) g)
        (fun _ _ => zero_le) ha)

end LegendreConjecture.Erdos385
