module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cancellation in a differenced reciprocal phase

The first derivative test is proved by telescoping the inverse chord.
For a difference of reciprocals its hypotheses follow from a factorization
of the second difference into positive decreasing factors.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Reciprocal

open Finset

def wave (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

@[simp] theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp only [wave, mul_add, Complex.ofReal_add, Complex.exp_add]

theorem wave_sub (x y : ℝ) : wave (x - y) = wave x * star (wave y) := by
  rw [sub_eq_add_neg, wave_add]
  simp only [wave, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, mul_neg, Complex.ofReal_neg, neg_mul]

private theorem chord_lower {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 2) :
    4 * x ≤ ‖wave x - 1‖ := by
  have hs : 2 * x ≤ Real.sin (Real.pi * x) := by
    convert Real.le_sin_mul (x := 2 * x) (by positivity) (by linarith) using 2
    ring
  rw [wave, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  exact (show 4 * x ≤ 2 * Real.sin (Real.pi * x) by linarith).trans (le_abs_self _)

private theorem chord_upper {x y : ℝ} (h : y ≤ x) :
    ‖wave x - wave y‖ ≤ 2 * Real.pi * (x - y) := by
  have he : wave x - wave y = (wave (x - y) - 1) * wave y := by
    rw [sub_mul, ← wave_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, norm_wave, mul_one]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h))]

private def invChord (x : ℝ) : ℂ := (wave x - 1)⁻¹

private theorem chord_ne {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 2) :
    wave x - 1 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (chord_lower hx hx'))

private theorem invChord_le {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 2) :
    ‖invChord x‖ ≤ 1 / (4 * x) := by
  rw [invChord, norm_inv, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (chord_lower hx hx')

private theorem invChord_variation {x y : ℝ} (hy : 0 < y) (h : y ≤ x) (hx : x ≤ 1 / 2) :
    ‖invChord y - invChord x‖ ≤ Real.pi / 8 * (1 / y - 1 / x) := by
  have hx' := hy.trans_le h
  have hy' := h.trans hx
  have ha := chord_ne hx' hx
  have hb := chord_ne hy hy'
  have he : invChord y - invChord x =
      (wave x - wave y) / ((wave y - 1) * (wave x - 1)) := by
    unfold invChord
    field_simp
    ring
  rw [he, norm_div, norm_mul]
  calc
    _ ≤ (2 * Real.pi * (x - y)) / ((4 * y) * (4 * x)) :=
      div_le_div₀ (mul_nonneg (by positivity) (sub_nonneg.mpr h)) (chord_upper h)
        (by positivity)
        (mul_le_mul (chord_lower hy hy') (chord_lower hx' hx) (by positivity) (norm_nonneg _))
    _ = _ := by field_simp; ring

/-- A monotone sequence of positive differences, at most one half. -/
theorem first_difference {a b : ℕ} (hab : a ≤ b) (f h : ℕ → ℝ)
    (hd : ∀ j ∈ Ico a b, f (j + 1) - f j = h j)
    (hp : ∀ j ∈ Icc a b, 0 < h j)
    (hu : ∀ j ∈ Icc a b, h j ≤ 1 / 2)
    (hm : ∀ j ∈ Ico a b, h (j + 1) ≤ h j) :
    ‖∑ j ∈ Ico a b, wave (f j)‖ ≤ (1 / 2 + Real.pi / 8) / h b := by
  let z (j : ℕ) := wave (f j)
  let w (j : ℕ) := invChord (h j)
  let u (j : ℕ) := z j * w j
  have he (j) (hj : j ∈ Ico a b) :
      z j = u (j + 1) - u j + z (j + 1) * (w j - w (j + 1)) := by
    have hi : j ∈ Icc a b := Ico_subset_Icc_self hj
    have hne := chord_ne (hp j hi) (hu j hi)
    have hz : z (j + 1) = z j * wave (h j) := by
      rw [show z (j + 1) = wave (f (j + 1)) by rfl, ← hd j hj, ← wave_add, add_sub_cancel]
    change z j = z (j + 1) * w (j + 1) - z j * w j + _
    rw [hz]
    unfold w invChord
    linear_combination -z j * inv_mul_cancel₀ hne
  have heq : (∑ j ∈ Ico a b, wave (f j)) = u b - u a +
      ∑ j ∈ Ico a b, z (j + 1) * (w j - w (j + 1)) := by
    rw [← sum_Ico_sub u hab, ← sum_add_distrib]
    exact sum_congr rfl he
  have hw : ‖∑ j ∈ Ico a b, z (j + 1) * (w j - w (j + 1))‖ ≤
      Real.pi / 8 * (1 / h b - 1 / h a) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_Ico_sub (fun j => 1 / h j) hab, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul, show ‖z (j + 1)‖ = 1 from norm_wave _, one_mul, norm_sub_rev]
    have hj' := mem_Ico.mp hj
    exact invChord_variation (hp _ (mem_Icc.mpr (by omega))) (hm j hj)
      (hu _ (Ico_subset_Icc_self hj))
  have ha := mem_Icc.mpr ⟨le_rfl, hab⟩
  have hb := mem_Icc.mpr ⟨hab, le_rfl⟩
  have huv (j) (hj : j ∈ Icc a b) : ‖u j‖ ≤ 1 / (4 * h j) := by
    rw [show u j = z j * w j from rfl, norm_mul, show ‖z j‖ = 1 from norm_wave _, one_mul]
    exact invChord_le (hp j hj) (hu j hj)
  have hb' := hp _ hb
  have ha' := hp _ ha
  have ht : 0 ≤ Real.pi / 8 * (1 / h b - 1 / h a) := (norm_nonneg _).trans hw
  have hle := nonneg_of_mul_nonneg_right ht (by positivity : 0 < Real.pi / 8)
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (huv b hb) (huv a ha))) hw |>.trans ?_)
  field_simp at hle ⊢
  nlinarith [mul_pos Real.pi_pos hb']

private def slope (x r u : ℝ) : ℝ :=
  x * r * (1 / u + 1 / (u + r + 1)) / ((u + 1) * (u + r))

private theorem slope_eq {x r u : ℝ} (hu : 0 < u) (hr : 0 < r) :
    (x / (u + 1 + r) - x / (u + 1)) - (x / (u + r) - x / u) = slope x r u := by
  unfold slope
  rw [show u + 1 + r = u + r + 1 by ring]
  field_simp
  ring

private theorem slope_antitone {x r u v : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hu : 0 < u) (huv : u ≤ v) : slope x r v ≤ slope x r u := by
  have hv := hu.trans_le huv
  unfold slope
  gcongr

private theorem slope_lower {x r u A : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hA : 1 ≤ A) (hrA : r ≤ A) (hu : 0 < u) (hu' : u ≤ 2 * A) :
    x * r / (4 * A)^3 ≤ slope x r u := by
  have hA₀ : 0 < A := by linarith
  have h₁ : u + 1 ≤ 4 * A := by linarith
  have h₂ : u + r ≤ 4 * A := by linarith
  calc
    _ = x * r * (1 / (4 * A) + 0) / (4 * A * (4 * A)) := by field_simp; ring
    _ ≤ _ := by
      unfold slope
      have : u ≤ 4 * A := by linarith
      gcongr
      positivity

private theorem slope_upper {x r u : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hu : 0 < u) : slope x r u ≤ 2 * x * r / u^3 := by
  unfold slope
  calc
    _ ≤ x * r * (1 / u + 1 / u) / (u * u) := by
      have h₁ : u ≤ u + 1 := by linarith
      have h₂ : u ≤ u + r := by linarith
      have h₃ : u ≤ u + r + 1 := by linarith
      gcongr
    _ = _ := by field_simp; ring

/-- Uniform on every subinterval of [A,2A]. The upper restriction keeps
all the successive phase differences in the first half-period. -/
theorem reciprocal_shift {A a b r : ℕ} {x : ℝ} (hA : 1 ≤ A)
    (ha : A ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * A) (hr : 1 ≤ r) (hr' : r ≤ A)
    (hx : 0 < x) (hxr : 4 * x * r ≤ (A : ℝ) ^ 3) :
    ‖∑ j ∈ Ico a b, wave (x / ((j : ℝ) + r) - x / j)‖ ≤
      (1 / 2 + Real.pi / 8) * (4 * (A : ℝ))^3 / (x * r) := by
  have hA' : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have hA₀ : 0 < (A : ℝ) := by linarith
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hj (j : ℕ) (h : j ∈ Icc a b) : (A : ℝ) ≤ j :=
    Nat.cast_le.mpr (ha.trans (mem_Icc.mp h).1)
  have hp (j) (h : j ∈ Icc a b) : 0 < slope x r j := by
    have := hA₀.trans_le (hj j h)
    unfold slope
    positivity
  refine (first_difference hab (fun j => x / ((j : ℝ) + r) - x / j)
    (fun j => slope x r j) ?_ hp ?_ ?_).trans ?_
  · intro j h
    push_cast
    exact slope_eq (hA₀.trans_le (hj _ (Ico_subset_Icc_self h))) hr₀
  · intro j h
    refine (slope_antitone hx hr₀ hA₀ (hj j h)).trans ((slope_upper hx hr₀ hA₀).trans ?_)
    rw [div_le_iff₀ (by positivity)]
    linarith
  · intro j h
    exact slope_antitone hx hr₀ (hA₀.trans_le (hj _ (Ico_subset_Icc_self h)))
      (Nat.cast_le.mpr (Nat.le_succ _))
  · have hb₀ := hA₀.trans_le (Nat.cast_le.mpr (ha.trans hab))
    have hs := slope_lower hx hr₀ hA' (Nat.cast_le.mpr hr') hb₀ (by exact_mod_cast hb)
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hs).trans_eq ?_
    field_simp

end LegendreConjecture.Erdos385.Reciprocal
