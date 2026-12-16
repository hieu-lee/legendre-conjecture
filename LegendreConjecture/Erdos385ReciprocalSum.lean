module

public import LegendreConjecture.Erdos385Differencing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A power-saving estimate for reciprocal exponential sums

Use H shifts at spacing ceil(A² H / x). The nearest two translates
already have enough phase separation. This avoids a harmonic sum.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Reciprocal

open Finset

private def segment (a b : ℕ) (x : ℝ) (j : ℕ) : ℂ :=
  if j ∈ Ico a b then wave (x / j) else 0

private theorem segment_sum {A a b : ℕ} (ha : A ≤ a) (hb : b ≤ 2 * A) (x : ℝ) :
    (∑ j ∈ Ico A (2 * A), segment a b x j) = ∑ j ∈ Ico a b, wave (x / j) := by
  rw [← sum_subset (Ico_subset_Ico ha hb) (f := segment a b x)
    (fun _ _ hj => ite_eq_right hj)]
  exact sum_congr rfl fun _ hj => ite_eq_left hj

private theorem segment_diagonal {A a b : ℕ} (x : ℝ) :
    ‖∑ j ∈ Ico A (2 * A), segment a b x j * star (segment a b x j)‖ ≤ A := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Ico A (2 * A), (1 : ℝ) := by
      apply sum_le_sum
      intro j _
      unfold segment
      split <;> simp
    _ = _ := by simp [Nat.card_Ico, two_mul]

private theorem segment_overlap {A a b r : ℕ} (ha : A ≤ a) (hb : b ≤ 2 * A) (x : ℝ) :
    (∑ j ∈ Ico A (2 * A), segment a b x (j + r) * star (segment a b x j)) =
      ∑ j ∈ Ico a (max a (b - r)), wave (x / ((j : ℝ) + r) - x / j) := by
  by_cases h : b ≤ a
  · have hem : Ico a b = ∅ := Ico_eq_empty_of_le h
    simp [segment, hem, max_eq_left (show b - r ≤ a by omega)]
  have hs : Ico a (max a (b - r)) ⊆ Ico A (2 * A) := Ico_subset_Ico ha (by omega)
  rw [← sum_subset hs (f := fun j => segment a b x (j + r) * star (segment a b x j)) (by
    intro j _ hj
    simp only [mem_Ico] at hj
    unfold segment
    split_ifs with h₁ h₂
    · rw [mem_Ico] at h₁ h₂
      omega
    all_goals simp)]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Ico] at hj
  rw [segment, segment, ite_eq_left (mem_Ico.mpr (by omega)), ite_eq_left (mem_Ico.mpr (by omega)),
    Nat.cast_add, wave_sub]

private theorem choose_spacing {A H : ℕ} (hh : 0 < H)
    (ha : 8 * (H : ℝ) ^ 2 ≤ A) {x : ℝ} (hl : 2 * A * (H : ℝ) ^ 2 ≤ x)
    (hu : 8 * x * H ≤ (A : ℝ) ^ 3) :
    ∃ R : ℕ, 1 ≤ R ∧ H * R ≤ A ∧ (A : ℝ) ^ 2 * H ≤ x * R ∧ 4 * x * (H * (R : ℝ)) ≤ A^3 := by
  have hh' : 0 < (H : ℝ) := by positivity
  have ha' : 0 < (A : ℝ) := lt_of_lt_of_le (by positivity) ha
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  let R := ⌈(A : ℝ) ^ 2 * H / x⌉₊
  have hR : (A : ℝ) ^ 2 * H / x ≤ R := Nat.le_ceil _
  have hR' : (R : ℝ) < (A : ℝ) ^ 2 * H / x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hd : x * R < (A : ℝ) ^ 2 * H + x := by
    have ht := mul_lt_mul_of_pos_left hR' hx
    rwa [mul_add, mul_div_cancel₀ _ hx.ne', mul_one] at ht
  have hH : (H : ℝ) ≤ A / 2 := by
    have ht : 1 ≤ (H : ℝ) := by exact_mod_cast hh
    nlinarith
  refine ⟨R, Nat.ceil_pos.mpr (by positivity), ?_, ?_, ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left hl ha'.le
    have h₂ := mul_lt_mul_of_pos_right hd hh'
    have h₃ := mul_le_mul_of_nonneg_left hH hx.le
    have he : (H : ℝ) * R ≤ A := by
      apply le_of_mul_le_mul_left _ hx
      linarith only [h₁, h₂, h₃]
    exact_mod_cast he
  · rw [mul_comm x]
    exact (div_le_iff₀ hx).mp hR
  · linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (A : ℝ)),
      mul_lt_mul_of_pos_right hd hh', hu]

/-- A uniform estimate for every subinterval of a dyadic block. -/
theorem reciprocal_sum {A H a b : ℕ} (hH : 0 < H) (ha : A ≤ a) (hb : b ≤ 2 * A)
    (hA : 8 * (H : ℝ) ^ 2 ≤ A) {x : ℝ} (hl : 2 * A * (H : ℝ) ^ 2 ≤ x)
    (hu : 8 * x * H ≤ (A : ℝ) ^ 3) :
    ‖∑ j ∈ Ico a b, wave (x / j)‖ ^ 2 ≤ 130 * (A : ℝ) ^ 2 / H := by
  have hH' : 0 < (H : ℝ) := by positivity
  have hA' : 0 < (A : ℝ) := lt_of_lt_of_le (by positivity) hA
  have hA₀ : 1 ≤ A := by exact_mod_cast (show 1 ≤ (A : ℝ) by
    have : 1 ≤ (H : ℝ) := by exact_mod_cast hH
    nlinarith)
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  obtain ⟨R, hR, hHR, hd, he⟩ := choose_spacing hH hA hl hu
  let v (_ : Unit) := segment a b x
  have hv (_t : Unit) (_ : _t ∈ ({()} : Finset Unit)) (j) (hj : j ∉ Ico A (2 * A)) :
      v _t j = 0 := ite_eq_right (fun h => hj (Ico_subset_Ico ha hb h))
  have hoff (r : ℕ) (hr : r ∈ Icc R (H * R)) :
      ‖∑ j ∈ Ico A (2 * A), segment a b x (j + r) * star (segment a b x j)‖ ≤
        64 * (A : ℝ) / H := by
    obtain ⟨hl', hu'⟩ := mem_Icc.mp hr
    have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have htr : 4 * x * r ≤ (A : ℝ)^3 := by
      refine le_trans ?_ he
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu') (by positivity)
    rw [segment_overlap ha hb]
    by_cases hab : b ≤ a
    · rw [max_eq_left (by omega : b - r ≤ a), Ico_self, sum_empty, norm_zero]
      positivity
    refine (reciprocal_shift hA₀ ha (le_max_left _ _) (by omega) (by omega)
      (hu'.trans hHR) hx htr).trans ?_
    have hd' := hd.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl') hx.le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hd' hA'.le,
      mul_lt_mul_of_pos_right Real.pi_lt_four (by positivity : 0 < (A : ℝ)^3 * H)]
  have h := spaced_shifts {()} v hHR hv (by positivity : 0 ≤ 64 * (A : ℝ) / H)
    (D := (A : ℝ)) (by rw [sum_singleton]; exact segment_diagonal _)
    (by intro r hr; rw [sum_singleton]; exact hoff _ hr)
  rw [sum_singleton, show v () = segment a b x from rfl, segment_sum ha hb] at h
  apply le_of_mul_le_mul_left _ (show 0 < (H : ℝ) ^ 2 by positivity)
  exact h.trans_eq (by field_simp; ring)

end LegendreConjecture.Erdos385.Reciprocal
