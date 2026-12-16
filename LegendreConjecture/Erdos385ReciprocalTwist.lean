module

public import LegendreConjecture.Erdos385Reciprocal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a multiplicative twist to both reciprocal endpoints

For a pair at separation h, the count of common partners uses the
endpoints (X-r)/n and X/(n+h). The same logarithmic twist controls both,
with the variation of the two corrections bounded explicitly.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Transfer

open Finset Reciprocal

private theorem wave_change (x y : ℝ) :
    ‖wave x - wave y‖ ≤ 2 * Real.pi * |x - y| := by
  have he : wave x - wave y = (wave (x - y) - 1) * wave y := by
    rw [sub_mul, ← wave_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, norm_wave, mul_one]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

theorem abel_phase {a b : ℕ} {z : ℕ → ℂ} {w u : ℕ → ℝ} {M : ℝ}
    (hab : a ≤ b) (h : ∀ j ∈ Icc a b, ‖∑ n ∈ Ico a j, z n‖ ≤ M)
    (hm : ∀ n ∈ Ico a b, |w n - w (n + 1)| ≤ u n - u (n + 1)) (hu : 0 ≤ u b) :
    ‖∑ n ∈ Ico a b, z n * wave (w n)‖ ≤ M * (1 + 2 * Real.pi * u a) := by
  let Z (j : ℕ) := ∑ n ∈ Ico a j, z n
  let V (j) := Z j * wave (w j)
  have he : (∑ n ∈ Ico a b, z n * wave (w n)) = V b - V a +
      ∑ n ∈ Ico a b, Z (n + 1) * (wave (w n) - wave (w (n + 1))) := by
    rw [← sum_Ico_sub V hab, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hs : Z (n + 1) = Z n + z n := sum_Ico_succ_top (mem_Ico.mp hn).1 _
    unfold V
    rw [hs]
    ring
  have h₁ : ‖Z b‖ ≤ M := h b (mem_Icc.mpr ⟨hab, le_rfl⟩)
  have hM := (norm_nonneg _).trans h₁
  have ht : (∑ n ∈ Ico a b, (u n - u (n + 1))) = u a - u b := by
    simpa only [neg_sub_neg] using
      sum_Ico_sub (fun j => -u j) hab
  rw [he, show V a = 0 by simp [V, Z], sub_zero]
  refine (norm_add_le _ _).trans ?_
  rw [show ‖V b‖ = ‖Z b‖ by rw [show V b = _ from rfl, norm_mul, norm_wave, mul_one]]
  calc
    _ ≤ M + ∑ n ∈ Ico a b, M * (2 * Real.pi) * (u n - u (n + 1)) := by
      refine add_le_add h₁ ((norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_))
      rw [norm_mul, mul_assoc]
      have hn' := mem_Ico.mp hn
      exact mul_le_mul (h (n + 1) (mem_Icc.mpr (by omega)))
        ((wave_change _ _).trans (mul_le_mul_of_nonneg_left (hm _ hn) (by positivity)))
        (norm_nonneg _) hM
    _ ≤ _ := by
      rw [← mul_sum, ht]
      nlinarith [mul_nonneg (mul_nonneg hM Real.pi_pos.le) hu]

def logGap (h x : ℝ) : ℝ := Real.log (x + h) - Real.log x

private theorem logGap_step {h x : ℝ} (hh : 0 < h) (hx : 0 < x) :
    h / ((x + h) * (x + 1 + h)) ≤ logGap h x - logGap h (x + 1) ∧
      logGap h x - logGap h (x + 1) ≤ h / (x * (x + 1)) := by
  let z := (x + h) * (x + 1) / (x * (x + 1 + h))
  have hz : 0 < z := by unfold z; positivity
  have he : logGap h x - logGap h (x + 1) = Real.log z := by
    unfold z logGap
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [he]
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hz)
    rw [show 1 - z⁻¹ = h / ((x + h) * (x + 1)) by unfold z; field_simp; ring]
    gcongr h / (_ * ?_)
    linarith
  · refine (Real.log_le_sub_one_of_pos hz).trans ?_
    rw [show z - 1 = h / (x * (x + 1 + h)) by unfold z; field_simp; ring]
    gcongr h / (_ * ?_)
    linarith

def correctionCost (X r h x : ℝ) : ℝ := X / x - X / (x + h) + r / x

theorem correctionCost_bounds {X r h x : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r)
    (hh : 0 < h) (hx : 0 < x) :
    0 ≤ correctionCost X r h x ∧ correctionCost X r h x ≤ X * h / x ^ 2 + r / x := by
  have he : correctionCost X r h x = X * h / (x * (x + h)) + r / x := by
    unfold correctionCost
    field_simp
    ring
  rw [he]
  refine ⟨by positivity, ?_⟩
  rw [sq]
  exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) hx.le)) _

theorem endpoint_variation {X r h x : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r)
    (hh : 0 < h) (hx : 0 < x) {f : ℝ → ℝ}
    (hf : f = (fun t => (X - r) / t) ∨ f = (fun t => X / (t + h))) :
    |(f x - X / h * logGap h x) - (f (x + 1) - X / h * logGap h (x + 1))| ≤
      correctionCost X r h x - correctionCost X r h (x + 1) := by
  have h₁ := mul_le_mul_of_nonneg_left (logGap_step hh hx).1 (div_nonneg hX hh.le)
  have h₂ := mul_le_mul_of_nonneg_left (logGap_step hh hx).2 (div_nonneg hX hh.le)
  rw [show X / h * (h / ((x + h) * (x + 1 + h))) =
    X / (x + h) - X / (x + 1 + h) by field_simp; ring] at h₁
  rw [show X / h * (h / (x * (x + 1))) = X / x - X / (x + 1) by field_simp; ring] at h₂
  have h₃ : r / (x + 1) ≤ r / x := div_le_div_of_nonneg_left hr hx (by linarith)
  unfold correctionCost
  rcases hf with rfl | rfl <;> simp only [sub_div] <;> apply abs_le.mpr <;>
    constructor <;> linarith only [h₁, h₂, h₃]

def twist (g : ℕ → ℂ) (T : ℝ) (n : ℕ) : ℂ := g n * wave (T * Real.log n)

theorem reciprocal_two_point {X r k M : ℝ} {a b h : ℕ} (g : ℕ → ℂ)
    (hX : 0 ≤ X) (hr : 0 ≤ r) (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : f = (fun t => (X - r) / t) ∨ f = (fun t => X / (t + h)))
    (hs : ∀ j ∈ Icc a b, ‖∑ n ∈ Ico a j,
      twist g (-k * X / h) n * star (twist g (-k * X / h) (n + h))‖ ≤ M) :
    ‖∑ n ∈ Ico a b, g n * star (g (n + h)) * wave (k * f n)‖ ≤
      M * (1 + 2 * Real.pi * (|k| * (X * h / a ^ 2 + r / a))) := by
  let w (n : ℕ) := k * (f n - X / h * logGap h n)
  let u (n : ℕ) := |k| * correctionCost X r h n
  have hh' : 0 < (h : ℝ) := by positivity
  have hu : 0 ≤ u b := mul_nonneg (abs_nonneg k)
    (correctionCost_bounds hX hr hh' (Nat.cast_pos.mpr (ha.trans_le hab))).1
  have hw (n) (hn : n ∈ Ico a b) : |w n - w (n + 1)| ≤ u n - u (n + 1) := by
    unfold w u
    rw [← mul_sub, abs_mul, ← mul_sub, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (endpoint_variation hX hr hh'
      (Nat.cast_pos.mpr (ha.trans_le (mem_Ico.mp hn).1)) hf) (abs_nonneg k)
  have he (n : ℕ) : g n * star (g (n + h)) * wave (k * f n) =
      twist g (-k * X / h) n * star (twist g (-k * X / h) (n + h)) * wave (w n) := by
    unfold twist
    rw [star_mul, mul_comm (star (wave _)), mul_mul_mul_comm (g n), ← wave_sub,
      mul_assoc (g n * star (g (n + h))), ← wave_add]
    congr 2
    unfold w logGap
    rw [Nat.cast_add]
    ring
  simp_rw [he]
  refine (abel_phase hab hs hw hu).trans ?_
  have hM := (norm_nonneg _).trans (hs b (mem_Icc.mpr ⟨hab, le_rfl⟩))
  unfold u
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (correctionCost_bounds hX hr hh' (Nat.cast_pos.mpr ha)).2
      (abs_nonneg k)) (by positivity)) _) hM

end LegendreConjecture.Erdos385.Transfer
