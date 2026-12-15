module

public import LegendreConjecture.CriticalResonance
public import LegendreConjecture.HolomorphicCode
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizontal Taylor polynomials on tall rectangles

A leftward Taylor polynomial at 2 + it multiplies each Dirichlet
coefficient by a positive truncated sum of the real exponential. Cauchy's
estimate transfers a sufficiently accurate finite approximation near the
centre to this polynomial, even outside the half-plane of convergence.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Complex Metric Filter Finset
open scoped Topology

def centre (t : ℝ) : ℂ := 2 + t * I

@[simp] theorem centre_re (t : ℝ) : (centre t).re = 2 := by simp [centre]
@[simp] theorem centre_im (t : ℝ) : (centre t).im = t := by simp [centre]

def monomial (a : ℕ → ℝ) (p : ℕ) (z : ℂ) :=
  (a p : ℂ) * exp (-(Real.log p : ℂ) * z)

def mass (a : ℕ → ℝ) (σ : ℝ) (p : ℕ) :=
  |a p| * Real.exp (-σ * Real.log p)

theorem norm_monomial (a : ℕ → ℝ) (p : ℕ) (z : ℂ) :
    ‖monomial a p z‖ = mass a z.re p := by
  rw [monomial, norm_mul, norm_real, Real.norm_eq_abs, norm_exp, mass]
  simp only [mul_re, neg_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    neg_mul, mul_comm (Real.log (p : ℝ))]

def poly (d : ℕ) (r : ℝ) (f : ℂ → ℂ) (c : ℂ) :=
  ∑ j ∈ range d, ((-r : ℂ) ^ j / j.factorial) * iteratedDeriv j f c

def truncated (a : ℕ → ℝ) (r : ℝ) (d p : ℕ) :=
  a p * Real.exp (-2 * Real.log p) *
    ∑ j ∈ range d, (r * Real.log p) ^ j / j.factorial

theorem partial_limit (a : ℕ → ℝ) (r : ℝ) (p : ℕ) :
    Tendsto (fun d ↦ |truncated a r d p|) atTop (𝓝 (mass a (2 - r) p)) := by
  have h := (NormedSpace.expSeries_div_summable (r * Real.log p)).tendsto_sum_tsum_nat
  have he := (h.const_mul (a p * Real.exp (-2 * Real.log p))).abs
  rw [← show Real.exp (r * Real.log p) =
    ∑' j : ℕ, (r * Real.log p) ^ j / j.factorial by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]] at he
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    mul_assoc, ← Real.exp_add, show -2 * Real.log p + r * Real.log p =
      -(2 - r) * Real.log p by ring] at he
  exact he

theorem poly_sum (a : ℕ → ℝ) (P : Finset ℕ) (d : ℕ) (r t : ℝ) :
    (poly d r (fun z ↦ ∑ p ∈ P, monomial a p z) (centre t)).re =
      ∑ p ∈ P, truncated a r d p * Real.cos (Real.log p * t) := by
  have hd (j p : ℕ) : iteratedDeriv j (monomial a p) (centre t) =
      (a p : ℂ) * ((-(Real.log p : ℂ)) ^ j * exp (-(Real.log p : ℂ) * centre t)) := by
    unfold monomial
    rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_cexp_const_mul]
  have he (p : ℕ) : (exp (-(Real.log p : ℂ) * centre t)).re =
      Real.exp (-2 * Real.log p) * Real.cos (Real.log p * t) := by
    simp only [exp_re, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, centre_re,
      centre_im, zero_mul, sub_zero, add_zero, neg_mul, Real.cos_neg]
    ring_nf
  unfold poly
  have hcd (j : ℕ) (p : ℕ) (_ : p ∈ P) : ContDiffAt ℂ j (monomial a p) (centre t) := by
    unfold monomial
    fun_prop
  simp_rw [iteratedDeriv_fun_sum (hcd _), mul_sum]
  rw [sum_comm, re_sum]
  apply sum_congr rfl
  intro p _
  rw [re_sum, truncated, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [hd, show (-r : ℂ) ^ j / j.factorial * ((a p : ℂ) *
      ((-(Real.log p : ℂ)) ^ j * exp (-(Real.log p : ℂ) * centre t))) =
      ↑(a p * ((r * Real.log p) ^ j / j.factorial)) *
        exp (-(Real.log p : ℂ) * centre t) by
    simp only [ofReal_mul, ofReal_pow, ofReal_div, ofReal_natCast]
    rw [show (r : ℂ) * ↑(Real.log p) = (-r : ℂ) * -↑(Real.log p) by ring, mul_pow]
    ring, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, he]
  ring

private theorem coeff_le {R C : ℝ} {c : ℂ} {f : ℂ → ℂ} (hr : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hu : ∀ s ∈ closedBall c R, ‖f s‖ ≤ C)
    {r : ℝ} (hr' : 0 ≤ r) (j : ℕ) :
    ‖((-r : ℂ) ^ j / j.factorial) * iteratedDeriv j f c‖ ≤ C * (r / R) ^ j := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (hf.mono closure_ball_subset_closedBall).diffContOnCl
    (fun z hz ↦ hu z (sphere_subset_closedBall hz))
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg hr',
    norm_natCast]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  have hj : (0 : ℝ) < j.factorial := by positivity
  rw [div_pow]
  field_simp

theorem poly_small {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    ∃ η > 0, ∀ (c : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (closedBall c (1 / 2)) →
      (∀ s ∈ closedBall c (1 / 2), ‖f s‖ ≤ η) → ‖poly d r f c‖ ≤ 1 := by
  let A := ∑ j ∈ range d, (r / (1 / 2)) ^ j
  have ha : 0 ≤ A := sum_nonneg fun _ _ ↦ by positivity
  refine ⟨(A + 1)⁻¹, by positivity, fun c f hf hu ↦ (norm_sum_le _ _).trans ?_⟩
  refine (sum_le_sum (s := range d) (fun j _ ↦ coeff_le (by norm_num) hf hu hr j)).trans ?_
  rw [← mul_sum]
  exact (inv_mul_le_iff₀ (by positivity : 0 < A + 1)).mpr
    (by rw [mul_one]; exact le_add_of_nonneg_right zero_le_one)

theorem poly_bound {r R : ℝ} (hr : 0 ≤ r) (hs : r < R) (C : ℝ) :
    ∀ᶠ d in atTop, ∀ (c : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (closedBall c R) →
      (∀ s ∈ closedBall c R, ‖f s‖ ≤ C) → ‖f (c - r) - poly d r f c‖ ≤ 1 := by
  have hR := hr.trans_lt hs
  have hg := (hasSum_geometric_of_lt_one (div_nonneg hr hR.le)
    ((div_lt_one hR).mpr hs)).mul_left C
  filter_upwards [(tendsto_sum_nat_add (fun j : ℕ ↦ C * (r / R) ^ j)).eventually
    (ge_mem_nhds zero_lt_one)] with d hd c f hf hu
  have hz : c - (r : ℂ) ∈ ball c R := by
    rw [mem_ball_iff_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
    exact hs
  have ht : HasSum (fun j : ℕ ↦ ((-r : ℂ) ^ j / j.factorial) * iteratedDeriv j f c)
      (f (c - r)) := by
    simpa only [sub_right_comm c (r : ℂ) c, sub_self, zero_sub, smul_eq_mul,
      div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        hasSum_taylorSeries_on_ball (hf.mono ball_subset_closedBall) hz
  have hb := ((summable_nat_add_iff d).mpr ht.summable).hasSum.norm_le_of_bounded
    ((summable_nat_add_iff d).mpr hg.summable).hasSum
    (fun j ↦ coeff_le hR hf hu hr (j + d))
  have he := (ht.summable.sum_add_tsum_nat_add d).trans ht.tsum_eq
  unfold poly
  rw [sub_eq_of_eq_add' he.symm]
  exact hb.trans hd

end LegendreConjecture.Critical
