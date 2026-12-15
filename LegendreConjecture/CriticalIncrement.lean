module

public import LegendreConjecture.CriticalWeights
public import LegendreConjecture.CriticalResonance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-sided inverse estimate for the untwisted correction

For each positive horizontal increment, the changes of the linear Euler terms
can be aligned on every sufficiently long vertical interval. The remaining
powers cannot cancel the aligned terms.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Finset Complex Euler Filter
open scoped Topology

def line (t : ℝ) : ℂ := 1 / 2 + t * I

@[simp] theorem line_re (t : ℝ) : (line t).re = 1 / 2 := by
  simp [line]

theorem shift_re (t : ℝ) {h : ℝ} (hh : 0 ≤ h) : 1 / 2 ≤ (line t + h).re := by
  simp [hh]

def unit : Twist := fun _ ↦ 1

theorem unit_bound : unitBound unit := by simp [unitBound, unit]

def diff (w : ℕ → ℕ) (h t : ℝ) (p : ℕ) :=
  part w unit (line t + h) p - part w unit (line t) p

/-- A directional increment of the real part of the untwisted correction. -/
def rise (w : ℕ → ℕ) (h t : ℝ) :=
  (correction w unit (line t + h) - correction w unit (line t)).re

def coeff (w : ℕ → ℕ) (h : ℝ) (p : ℕ) :=
  sign w p * size p * (1 - Real.exp (-(h * Real.log p)))

private theorem log_error {u v : ℂ} (hu : ‖u‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1 / 4) :
    ‖log (1 + u) - log (1 + v) - (u - v)‖ ≤ 1 / 2 * ‖u - v‖ := by
  let S := Metric.closedBall (0 : ℂ) (1 / 4)
  have hd (z : ℂ) (hz : z ∈ S) :
      HasDerivAt (fun w : ℂ ↦ log (1 + w) - w) (1 / (1 + z) - 1) z :=
    (((hasDerivAt_id' z).const_add 1).clog (mem_slitPlane_of_norm_lt_one
      ((show ‖z‖ ≤ 1 / 4 by simpa [S] using hz).trans_lt (by norm_num)))).sub
        (hasDerivAt_id' z)
  rw [sub_sub_sub_comm]
  refine (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
    (f := fun w : ℂ ↦ log (1 + w) - w) (fun z hz ↦ (hd z hz).differentiableAt)
    (fun z hz ↦ ?_) (by simpa [S] using hv) (by simpa [S] using hu)
  have hz' : ‖z‖ ≤ 1 / 4 := by simpa [S] using hz
  have h1 : 3 / 4 ≤ ‖1 + z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hn : 1 + z ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [(hd z hz).deriv, div_sub_one hn, show 1 - (1 + z) = -z by ring, norm_div, norm_neg]
  exact (div_le_iff₀ (by linarith : 0 < ‖1 + z‖)).mpr (by linarith)

private theorem linear_part (w : ℕ → ℕ) (p : ℕ) (t h : ℝ) :
    (sign w p : ℂ) * (term unit p (line t + h) - term unit p (line t)) =
      coeff w h p * exp (↑(-(Real.log p * t)) * I) := by
  let u := (↑(-(Real.log p * t)) : ℂ) * I
  let x := -(1 / 2 : ℝ) * Real.log p
  have he : -(line t + h) * (Real.log p : ℂ) = ↑(-(h * Real.log p)) + ↑x + u := by
    unfold line x u
    push_cast
    ring
  have he' : -line t * (Real.log p : ℂ) = ↑x + u := by
    unfold line x u
    push_cast
    ring
  rw [term, term, he, he', exp_add, exp_add, exp_add, ← ofReal_exp, ← ofReal_exp]
  unfold coeff size unit
  change _ = ↑(sign w p * Real.exp x * (1 - Real.exp (-(h * Real.log p)))) * exp u
  rw [ofReal_mul, ofReal_mul, ofReal_sub, ofReal_one]
  ring

theorem diff_lower {w : ℕ → ℕ} (hw : Thin w) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) (p : ℕ) :
    coeff w h p * Real.cos (Real.log p * t) - 1 / 2 * |coeff w h p| ≤
      (diff w h t p).re := by
  by_cases hp : w p = 1
  · simp [diff, part, coeff, sign, hp]
  obtain ⟨hpr, h16⟩ := hw.primes p hp
  have hs : size p ≤ 1 / 4 :=
    (size_anti (p := 4 ^ 2) (by decide) h16).trans (by rw [exp_square 4 (by decide)]; norm_num)
  let u := term unit p (line t + h)
  let v := term unit p (line t)
  have hr : ‖log (1 + u) - log (1 + v) - (u - v)‖ ≤ 1 / 2 * ‖u - v‖ :=
    log_error ((term_critical unit_bound hpr (shift_re t hh)).trans hs)
      ((term_critical unit_bound hpr (line_re t).ge).trans hs)
  let z := (sign w p : ℂ) * (u - v)
  have hnorm : ‖z‖ = |coeff w h p| := by
    rw [show z = _ from linear_part w p t h, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_eq_abs]
  have hre : z.re = coeff w h p * Real.cos (Real.log p * t) := by
    rw [show z = _ from linear_part w p t h, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, exp_ofReal_mul_I_re, Real.cos_neg]
  have he : ‖diff w h t p - z‖ ≤ 1 / 2 * ‖z‖ := by
    change ‖(sign w p : ℂ) * log (1 + u) - ↑(sign w p) * log (1 + v) -
      ↑(sign w p) * (u - v)‖ ≤ 1 / 2 * ‖↑(sign w p) * (u - v)‖
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, mul_left_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  have hb := (abs_re_le_norm _).trans he
  rw [sub_re, hre, hnorm] at hb
  linarith only [(abs_le.mp hb).1]

theorem abs_coeff (w : ℕ → ℕ) {h : ℝ} (hh : 0 ≤ h) (p : ℕ) :
    |coeff w h p| = fee w p * (1 - Real.exp (-(h * Real.log p))) := by
  have he : 0 ≤ 1 - Real.exp (-(h * Real.log p)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hh (Real.log_natCast_nonneg _))))
  rw [coeff, abs_mul, abs_mul, abs_of_nonneg he, abs_of_pos (size_pos _), fee]

theorem diff_bound {w : ℕ → ℕ} (hw : Thin w) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) (p : ℕ) :
    ‖diff w h t p‖ ≤ 4 * fee w p := by
  have h₁ := hw.part_bound unit_bound (shift_re t hh) p
  have h₂ := hw.part_bound unit_bound (line_re t).ge p
  exact (norm_sub_le _ _).trans (by linarith only [h₁, h₂])

theorem rise_series {w : ℕ → ℕ} (hw : Thin w) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    HasSum (fun p ↦ (diff w h t p).re) (rise w h t) :=
  reCLM.hasSum ((hw.summable unit_bound (shift_re t hh)).hasSum.sub
    (hw.summable unit_bound (line_re t).ge).hasSum)

end LegendreConjecture.Critical
