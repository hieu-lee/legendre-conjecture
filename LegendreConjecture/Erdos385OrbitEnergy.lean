module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier energy of the factor assignments

The weight 2^|S| removes the constant loss from the individual cosine
factors. The remaining product has an oscillatory term at each prime.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Transfer

open Finset

variable {ι : Type*} [DecidableEq ι]

def multiplier (S : Finset ι) (z : ι → ℂ) : ℂ :=
  (∑ A ∈ S.powerset, ∏ p ∈ A, z p) / (2 : ℂ) ^ S.card

def setWeight (P S : Finset ι) (r : ι → ℝ) : ℝ :=
  (∏ p ∈ S, r p) * ∏ p ∈ P \ S, (1 - r p)

theorem total_weight (P : Finset ι) (r : ι → ℝ) :
    ∑ S ∈ P.powerset, setWeight P S r = 1 := by
  unfold setWeight
  rw [← prod_add]
  simp

private theorem unit_energy (w : ℂ) (hw : ‖w‖ = 1) :
    (2 : ℝ) * ‖(1 + w) / 2‖ ^ 2 = 1 + w.re := by
  have hh := congrArg (· ^ 2) hw
  rw [Complex.sq_norm, Complex.normSq_apply] at hh
  rw [Complex.norm_div, Complex.norm_two, div_pow, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  linarith only [hh]

omit [DecidableEq ι] in
theorem multiplier_energy (S : Finset ι) (z : ι → ℂ) (hz : ∀ p ∈ S, ‖z p‖ = 1) :
    (2 : ℝ) ^ S.card * ‖multiplier S z‖ ^ 2 = ∏ p ∈ S, (1 + (z p).re) := by
  have he : multiplier S z = ∏ p ∈ S, ((1 + z p) / 2) := by
    rw [prod_div_distrib, prod_const, prod_one_add, multiplier]
  rw [he, Complex.norm_prod, ← prod_pow, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun p hp => unit_energy _ (hz p hp)

/-- A general tilt accounts for the number of available assignments.
At z = 3/2 this yields the exponent -1/12 for the log-scale smoothing. -/
theorem tilted_energy (P : Finset ι) (r : ι → ℝ) (v : ι → ℂ) (z : ℝ)
    (hv : ∀ p ∈ P, ‖v p‖ = 1) :
    (∑ S ∈ P.powerset, setWeight P S r * (z ^ S.card * ‖multiplier S v‖ ^ 2)) =
      ∏ p ∈ P, (1 + r p * (z / 2 - 1 + z / 2 * (v p).re)) := by
  have he (p) : 1 + r p * (z / 2 - 1 + z / 2 * (v p).re) =
      r p * (z / 2) * (1 + (v p).re) + (1 - r p) := by ring
  simp_rw [he]
  rw [prod_add]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const,
    ← multiplier_energy S v (fun p hp => hv _ (mem_powerset.mp hS hp)), setWeight, div_pow]
  field_simp

theorem tilted_mass (P : Finset ι) (r : ι → ℝ) (z : ℝ) :
    (∑ S ∈ P.powerset, setWeight P S r * z ^ S.card) =
      ∏ p ∈ P, (1 + r p * (z - 1)) := by
  have he (p) : 1 + r p * (z - 1) = r p * z + (1 - r p) := by ring
  simp_rw [he]
  rw [prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_const, setWeight]
  ring

theorem support_energy (P : Finset ι) (r : ι → ℝ) (w u v : Finset ι → ℝ)
    (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1) (hw : ∀ S, 0 ≤ w S)
    (hu : ∀ S, 0 ≤ u S) (hv : ∀ S, 0 ≤ v S) (ha : ∀ S, w S ^ 2 ≤ u S * v S)
    {z : ℝ} (hz : 0 < z) :
    (∑ S ∈ P.powerset, setWeight P S r * w S) ^ 2 ≤
      (∑ S ∈ P.powerset, setWeight P S r * z⁻¹ ^ S.card * u S) *
      ∑ S ∈ P.powerset, setWeight P S r * z ^ S.card * v S := by
  let M (S : Finset ι) := setWeight P S r
  let f (S : Finset ι) := M S * z⁻¹ ^ S.card * u S
  let g (S : Finset ι) := M S * z ^ S.card * v S
  have hm (S) : 0 ≤ M S := mul_nonneg (prod_nonneg fun p _ => (hr p).1)
    (prod_nonneg fun p _ => sub_nonneg.mpr (hr p).2)
  have hf (S) : 0 ≤ f S :=
    mul_nonneg (mul_nonneg (hm _) (by positivity)) (hu _)
  have hg (S) : 0 ≤ g S :=
    mul_nonneg (mul_nonneg (hm _) (by positivity)) (hv _)
  have h (S) : M S * w S ≤ √(f S) * √(g S) := by
    rw [← Real.sqrt_mul (hf _)]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, show f S * g S = M S ^ 2 * (u S * v S) by
      unfold f g
      rw [inv_pow]
      field_simp]
    exact mul_le_mul_of_nonneg_left (ha S) (sq_nonneg _)
  refine (pow_le_pow_left₀ (sum_nonneg fun S _ => mul_nonneg (hm S) (hw S))
    (sum_le_sum fun S (_ : S ∈ P.powerset) => h S) 2).trans ?_
  have hh := sum_mul_sq_le_sq_mul_sq P.powerset (fun S => √(f S)) (fun S => √(g S))
  simp only [Real.sq_sqrt (hf _), Real.sq_sqrt (hg _)] at hh
  exact hh

theorem weighted_energy (P : Finset ι) (r : ι → ℝ) (z : ι → ℂ)
    (hz : ∀ p ∈ P, ‖z p‖ = 1) :
    (∑ S ∈ P.powerset, setWeight P S r * ((2 : ℝ) ^ S.card * ‖multiplier S z‖ ^ 2)) =
      ∏ p ∈ P, (1 + r p * (z p).re) := by
  simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0), sub_self, one_mul, zero_add]
    using tilted_energy P r z 2 hz

theorem energy_above (P : Finset ι) (r : ι → ℝ) (z : ι → ℂ)
    (hz : ∀ p ∈ P, ‖z p‖ = 1) (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1) (K : ℕ) :
    (2 : ℝ) ^ K * (∑ S ∈ P.powerset with K ≤ S.card, setWeight P S r * ‖multiplier S z‖ ^ 2) ≤
      ∏ p ∈ P, (1 + r p * (z p).re) := by
  have h (S) : 0 ≤ setWeight P S r :=
    mul_nonneg (prod_nonneg fun p _ => (hr p).1)
      (prod_nonneg fun p _ => sub_nonneg.mpr (hr p).2)
  rw [← weighted_energy P r z hz, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun S : Finset ι => K ≤ S.card) P.powerset) (fun S _ _ =>
    mul_nonneg (h S) (by positivity)))
  refine sum_le_sum fun S hS => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (mem_filter.mp hS).2)
    (sq_nonneg _)) (h S)

end LegendreConjecture.Erdos385.Transfer
