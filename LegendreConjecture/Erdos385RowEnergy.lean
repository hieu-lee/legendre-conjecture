module

public import LegendreConjecture.Erdos385PrimeRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed prime-product discrepancies on translated grids -/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Filter Finset MeasureTheory
open scoped ENNReal

private theorem square_integral_le {X a : ℕ} (h : 0 < X.sqrt)
    {f : ℝ → ℝ} (hf : Continuous f) :
    400 * (X.sqrt : ℝ) * (∫ u in exceptionLogInterval X a, f u)^2 ≤
      ∫ u in exceptionLogInterval X a, (f u)^2 := by
  let d : ℝ := 400 * X.sqrt
  let I := exceptionLogInterval X a
  let z : ℝ := d * ∫ u in I, f u
  have hd : 0 < d := by unfold d; positivity
  have hI : volume I ≠ ⊤ := by
    rw [show I = exceptionLogInterval X a from rfl, volume_exceptionLogInterval]
    exact ENNReal.ofReal_ne_top
  have hi : IntegrableOn f I := hf.integrableOn_Ioc
  have hi' : IntegrableOn (fun u => f u ^ 2) I := (hf.pow 2).integrableOn_Ioc
  have hc : IntegrableOn (fun _ => z^2) I := integrableOn_const hI
  have hm : (∫ u in I, (2 * z) * f u) ≤ ∫ u in I, (f u)^2 + z^2 := by
    apply integral_mono (hi.const_mul _) (hi'.add hc)
    intro u
    change 2 * z * f u ≤ f u ^ 2 + z ^ 2
    nlinarith [sq_nonneg (f u - z)]
  rw [integral_const_mul, integral_add hi' hc, setIntegral_const, smul_eq_mul,
    volume_real_exceptionLogInterval] at hm
  have hz : 1 / d * z^2 = d * (∫ u in I, f u)^2 := by
    dsimp only [z]
    field_simp
  rw [hz] at hm
  unfold z at hm
  change d * (∫ u in I, f u)^2 ≤ ∫ u in I, f u ^ 2
  linarith

theorem signedDeficit_energy {X s : ℕ} (hN : 100 ≤ X.sqrt) (hs : s ≤ gridStep X) :
    ENNReal.ofReal (400 * (X.sqrt : ℝ) *
      ∑ a ∈ innerStarts X, signedDeficit X (a + s) ^ 2) ≤ primeProductEnergy X.sqrt := by
  let I (a : ℕ) := exceptionLogInterval X (a + s)
  let f (u : ℝ) := smoothedPrimeMain X.sqrt u - smoothedPrimeProducts X.sqrt u
  have hdisj : (↑(innerStarts X) : Set ℕ).PairwiseDisjoint I := by
    have hd {a b : ℕ} (ha : a ∈ innerStarts X) (hb : b ∈ innerStarts X) (h : a < b) :
        Disjoint (I a) (I b) := by
      have hsep := gridStarts_separated (mem_filter.mp ha).1 (mem_filter.mp hb).1 h
      unfold gridStep at hsep
      exact disjoint_exceptionLogInterval (by omega) (shifted_mem_dyadic ha hs)
        (shifted_mem_dyadic hb hs) (by omega)
    intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with hl | hl
    · exact hd ha hb hl
    · exact (hd hb ha hl).symm
  have he (a : ℕ) : ENNReal.ofReal (400 * (X.sqrt : ℝ) * signedDeficit X (a + s) ^ 2) ≤
      ∫⁻ u in I a, errorDensity X u := by
    rw [signedDeficit_eq]
    refine (ENNReal.ofReal_le_ofReal (square_integral_le (a := a + s)
      (show 0 < X.sqrt by omega) (gridDeficit_continuous X.sqrt))).trans ?_
    have hi : IntegrableOn (fun u => f u ^ 2) (I a) :=
      ((gridDeficit_continuous X.sqrt).pow 2).integrableOn_Ioc
    change ENNReal.ofReal (∫ u in I a, f u ^ 2) ≤ _
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [errorDensity, f, sub_sq_comm (smoothedPrimeMain _ _), le_refl]
  rw [mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine (sum_le_sum fun a _ => he a).trans ?_
  rw [← lintegral_biUnion_finset hdisj (fun _ _ => measurableSet_Ioc)]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

/-- For any fixed translation in the shift range the sum of squared
signed discrepancies is at most the same polylogarithm. -/
theorem signedDeficit_bound_of_rh (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s ≤ gridStep X,
      (∑ a ∈ innerStarts X, signedDeficit X (a + s) ^ 2) ≤ C * (1 + Real.log X.sqrt)^3 := by
  obtain ⟨K, hK, hb⟩ := gridProfile.energy_of_rh rh
  refine ⟨K / 400, by positivity, ?_⟩
  filter_upwards [tendsto_nat_sqrt_atTop.eventually hb,
    eventually_ge_atTop (100 ^ 2 : ℕ)] with X hE hX s hs
  have hN := Nat.le_sqrt'.mpr hX
  have hp : 0 < (X.sqrt : ℝ) := by exact_mod_cast (show 0 < X.sqrt by omega)
  have hl := Real.log_nonneg (show 1 ≤ (X.sqrt : ℝ) by exact_mod_cast (show 1 ≤ X.sqrt by omega))
  have hv := (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ K * (X.sqrt : ℝ) * (1 + Real.log X.sqrt)^3)).mp
    ((signedDeficit_energy hN hs).trans hE)
  apply le_of_mul_le_mul_left _ (show 0 < 400 * (X.sqrt : ℝ) by positivity)
  exact hv.trans_eq (by ring)

theorem innerStarts_card_le {X : ℕ} (hN : 100 ≤ X.sqrt) :
    (innerStarts X).card ≤ 40 * X.sqrt := by
  let r := gridStep X
  let f (a : ℕ) := (a - X) / r
  have hm (a : ℕ) (ha : a ∈ innerStarts X) : a - X = r * f a :=
    (Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp ha).1).2).symm
  have hi : Set.InjOn f ↑(innerStarts X) := by
    intro a ha b hb h
    have h₁ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
    have h₂ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
    have ht := hm a ha
    rw [h] at ht
    have := hm b hb
    omega
  have hs : (innerStarts X).image f ⊆ range (40 * X.sqrt) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    have h₁ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
    have h₂ : X.sqrt ≤ 20 * r := by unfold r gridStep; omega
    have h₃ := Nat.mul_le_mul_right X.sqrt h₂
    have h₄ : X < (X.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' X
    rw [mem_range]
    by_contra! h
    have h₅ := Nat.mul_le_mul_left r h
    have h₆ : r * f a ≤ X := by rw [← hm a ha]; omega
    nlinarith
  simpa only [card_image_of_injOn hi, card_range] using card_le_card hs

/-- A thin anchor contributes a strictly positive signed integral. -/
theorem signedDeficit_lower {X a : ℕ} (hN : 100 ≤ X.sqrt) (ha : a ∈ Icc X (2 * X))
    (ht : thinAnchor X a)
    (hm : ∀ u : ℝ, Real.exp u ∈ Set.Icc (99 / 100 : ℝ) (21 / 10) →
      (X.sqrt : ℝ) / 30000 ≤ smoothedPrimeMain X.sqrt u) :
    1 / 24000000 ≤ signedDeficit X a := by
  have hp : 0 < (X.sqrt : ℝ) := by exact_mod_cast (show 0 < X.sqrt by omega)
  have hl : volume (exceptionLogInterval X a) ≠ ⊤ := by
    rw [volume_exceptionLogInterval]
    exact ENNReal.ofReal_ne_top
  rw [signedDeficit_eq]
  calc
    _ = ∫ _u in exceptionLogInterval X a, (X.sqrt : ℝ) / 60000 := by
      rw [setIntegral_const, smul_eq_mul, volume_real_exceptionLogInterval]
      field_simp
      norm_num
    _ ≤ _ := by
      refine setIntegral_mono_on (integrableOn_const hl)
        (gridDeficit_continuous _).integrableOn_Ioc measurableSet_Ioc ?_
      intro u hu
      have he := (smoothedPrimeProducts_le_count (by omega) ha hu).trans ht
      have hm' := hm u (exp_mem_main_range hN ha hu)
      linarith

end LegendreConjecture.Erdos385
