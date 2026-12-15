module

public import LegendreConjecture.CriticalWindows
public import LegendreConjecture.CriticalSurvival
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering absolute convergence of a logarithm of an Euler quotient

Separate the first powers twice. First work at 3/4, where the higher powers
are harmless for every choice of multiplicities. The resulting convergence
at 3/4 makes the higher powers harmless even at 1/2.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Complex Filter Euler
open scoped Topology

/-- The ordinary normalization on the right fixes the logarithm. There is
no prior assumption of convergence at or near the left boundary. -/
structure Continuation (w : ℕ → ℕ) (G : ℂ → ℂ) : Prop where
  le (p : ℕ) : w p ≤ 2
  primes (p : ℕ) : w p ≠ 1 → p.Prime ∧ 16 ≤ p
  analytic : DifferentiableOn ℂ G {z | 1 / 2 < z.re}
  right (z : ℂ) : 1 < z.re → HasSum (part w unit z) (G z)

variable {w : ℕ → ℕ} {G : ℂ → ℂ}

theorem part_diff (hs : ∀ p, w p ≠ 1 → p.Prime ∧ 16 ≤ p) (p : ℕ) :
    DifferentiableOn ℂ (fun z ↦ part w unit z p) {z | 0 < z.re} := by
  by_cases he : w p = 1
  · simp [part, sign, he]
  intro z hz
  exact (((differentiableAt_log (mem_slitPlane_of_norm_lt_one
    (term_lt_one unit_bound (hs _ he).1 hz))).comp z
    (show DifferentiableAt ℂ (fun s ↦ 1 + term unit p s) z by unfold term; fun_prop)).const_mul
      (sign w p : ℂ)).differentiableWithinAt

theorem mass_anti {x y : ℝ} (h : x ≤ y) (p : ℕ) :
    mass (sign w) y p ≤ mass (sign w) x p :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (Real.log_natCast_nonneg _))) (abs_nonneg _)

namespace Continuation

variable (hG : Continuation w G)
include hG

theorem mass_right {σ : ℝ} (hσ : 1 < σ) : Summable (mass (sign w) σ) := by
  refine (Real.summable_nat_rpow_inv.mpr hσ).of_norm_bounded fun p ↦ ?_
  rw [Real.norm_of_nonneg (by unfold mass; positivity)]
  by_cases he : w p = 1
  · rw [show mass (sign w) σ p = 0 by simp [mass, sign, he]]
    positivity
  have hp := (hG.primes _ he).1.pos
  have hl : |sign w p| ≤ 1 := by
    have hb : (w p : ℝ) ≤ 2 := by exact_mod_cast hG.le _
    unfold sign
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (w p)]
  rw [mass, Real.rpow_def_of_pos (by positivity), ← Real.exp_neg,
    neg_mul, mul_comm (Real.log _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hl

private def remainder (w : ℕ → ℕ) (p : ℕ) (z : ℂ) :=
  part w unit z p + monomial (sign w) p z

private theorem error {σ : ℝ} (hσ : 1 / 2 ≤ σ) (p : ℕ) (z : ℂ) (hz : σ ≤ z.re) :
    ‖remainder w p z‖ ≤ mass (sign w) (2 * σ) p := by
  by_cases he : w p = 1
  · simp [remainder, part, monomial, sign, he, mass]
  obtain ⟨hp, hp16⟩ := hG.primes _ he
  let u := term unit p z
  have hu : ‖u‖ ≤ 1 / 2 :=
    (term_critical unit_bound hp (hσ.trans hz)).trans (size_half (by omega))
  have ht := norm_log_one_add_sub_self_le (hu.trans_lt (by norm_num))
  have heq : remainder w p z = (sign w p : ℂ) * (log (1 + u) - u) := by
    unfold remainder part factor monomial u term unit
    rw [neg_mul, neg_mul, neg_mul, mul_comm (Real.log p : ℂ) z]
    ring
  rw [heq, norm_mul, norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (mass_anti (w := w)
    (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 2)) p)
  unfold mass
  refine mul_le_mul_of_nonneg_left (ht.trans ?_) (abs_nonneg _)
  have hi : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  rw [show -(2 * z.re) * Real.log p = -z.re * Real.log p + -z.re * Real.log p by ring,
    Real.exp_add, ← sq]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖u‖)] :
    _ ≤ ‖u‖ ^ 2) (pow_le_pow_left₀ (norm_nonneg _) (term_bound unit_bound hp z) 2)

theorem right_bound : ∃ B : ℝ, ∀ z : ℂ, 2 ≤ z.re → ‖G z‖ ≤ B := by
  have ht := (hG.mass_right (show (1 : ℝ) < 2 by norm_num)).mul_left 2
  refine ⟨_, fun z hz ↦ (hG.right z (by linarith)).norm_le_of_bounded ht.hasSum ?_⟩
  intro p
  have he := (hG.error (by norm_num : (1 : ℝ) / 2 ≤ 1) p z (by linarith))
  rw [mul_one] at he
  have hb := norm_sub_le (remainder w p z) (monomial (sign w) p z)
  rw [remainder, add_sub_cancel_right, norm_monomial] at hb
  unfold remainder at he
  linarith only [he, hb, mass_anti (w := w) hz p]

private theorem improve (hw : Windows (-G) (1 / 2)) {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hu : σ ≤ 1)
    (ht : Summable (mass (sign w) (2 * σ))) : Summable (mass (sign w) σ) := by
  let R (z : ℂ) := ∑' p, remainder w p z
  have hs (z : ℂ) (hz : σ < z.re) : HasSum (fun p ↦ remainder w p z) (R z) :=
    (ht.of_norm_bounded (fun p ↦ hG.error hσ p z hz.le)).hasSum
  have hd : DifferentiableOn ℂ R {z | σ < z.re} := by
    refine differentiableOn_tsum_of_summable_norm (F := remainder w) ht ?_
      (isOpen_lt continuous_const continuous_re) (fun p z hz ↦ hG.error hσ p z hz.le)
    intro p
    exact ((part_diff hG.primes p).mono (fun z hz ↦ show 0 < z.re from
      lt_trans (by linarith : 0 < σ) hz)).add
        (show DifferentiableOn ℂ (monomial (sign w) p) _ by unfold monomial; fun_prop)
  have hwin : Windows (R - G) σ := by
    obtain ⟨B, hb⟩ := hw
    refine ⟨(∑' p, mass (sign w) (2 * σ) p) + B, fun H hH ↦ ?_⟩
    obtain ⟨u, h⟩ := hb H hH
    refine ⟨u, fun z hz hz' hi ↦ ?_⟩
    rw [Pi.sub_apply, sub_eq_add_neg, add_re]
    exact add_le_add ((re_le_norm _).trans
      ((hs _ hz).norm_le_of_bounded ht.hasSum (fun p ↦ hG.error hσ p z hz.le)))
      (h z (hσ.trans_lt hz) hz' hi)
  refine hwin.prime_series (by linarith) hu
    (fun p hp ↦ (hG.primes p (fun he ↦ hp (by simp [sign, he]))).1)
    (hd.sub (hG.analytic.mono (fun _ hz ↦ hσ.trans_lt hz))) ?_
  intro z hz
  exact ((hs z (hu.trans_lt hz)).sub (hG.right _ hz)).congr_fun
    (fun p ↦ by simp [remainder])

/-- Even a lower bound for the modulus of the *untwisted* quotient on
arbitrarily tall rectangles forces absolute convergence on the critical line. -/
theorem recover (hw : Windows (-G) (1 / 2)) : Thin w := by
  have h := hG.improve hw (by norm_num : (1 : ℝ) / 2 ≤ 3 / 4) (by norm_num)
    (hG.mass_right (by norm_num))
  refine ⟨hG.le, hG.primes, hG.improve hw le_rfl (by norm_num) (h.of_norm_bounded ?_)⟩
  intro p
  rw [Real.norm_of_nonneg (by unfold mass; positivity)]
  exact mass_anti (by norm_num) p

end Continuation
end LegendreConjecture.Critical
