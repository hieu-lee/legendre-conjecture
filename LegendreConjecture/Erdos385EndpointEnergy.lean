module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting exceptional cells by approximate additive relations

The frequencies are logarithms of endpoints. A bounded error when
replacing them with logarithms of the cell starts widens the test for
a relation by at most one error per pair of factors.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.EndpointEnergy

open Finset MeasureTheory
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

def phase (y ξ : ℝ) : ℂ := Real.fourierChar (y * ξ)

def total (x : ι → ℝ) (ξ : ℝ) : ℂ := ∑ i, phase (x i) ξ

def gap (x : ι → ℝ) {k : ℕ} (v : (Fin k → ι) × (Fin k → ι)) : ℝ :=
  (∑ j, x (v.1 j)) - ∑ j, x (v.2 j)

/-- Ordered pairs of tuples, with repetitions allowed. -/
def relations (b : ι → ℝ) (k : ℕ) (δ : ℝ) : ℕ :=
  #{v : (Fin k → ι) × (Fin k → ι) | |gap b v| ≤ δ}

private theorem phase_sum {α : Type*} (s : Finset α) (f : α → ℝ) (ξ : ℝ) :
    phase (∑ i ∈ s, f i) ξ = ∏ i ∈ s, phase (f i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, ← ih]
    simp only [phase, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem expansion (x : ι → ℝ) (k : ℕ) (ξ : ℝ) :
    (↑(‖total x ξ‖ ^ (2 * k)) : ℂ) =
      ∑ v : (Fin k → ι) × (Fin k → ι), phase (gap x v) ξ := by
  classical
  have he : total x ξ ^ k = ∑ v : Fin k → ι, phase (∑ j, x (v j)) ξ := by
    have ht := Fintype.prod_sum (κ := fun _ : Fin k => ι)
      (fun (_ : Fin k) (i : ι) => phase (x i) ξ)
    simpa only [prod_const, card_univ, Fintype.card_fin, total, phase_sum] using ht
  rw [mul_comm 2 k, pow_mul, ← norm_pow, Complex.sq_norm, ← Complex.mul_conj, he,
    map_sum, sum_mul_sum, ← univ_product_univ, sum_product]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  simp only [gap, phase, sub_mul, AddChar.map_sub_eq_div, div_eq_mul_inv,
    Circle.coe_mul, Circle.coe_inv_eq_conj]

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

private theorem phase_continuous (y : ℝ) : Continuous (phase y) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_const.mul continuous_id))

private theorem phase_integrable (y : ℝ) : Integrable (phase y) μ := by
  apply (integrable_const (1 : ℝ)).mono' (phase_continuous y).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ξ => (Circle.norm_coe _).le

omit [Fintype ι] in
private theorem gap_control {x b : ι → ℝ} {ε : ℝ}
    (hx : ∀ i, b i ≤ x i ∧ x i ≤ b i + ε) {k : ℕ}
    (v : (Fin k → ι) × (Fin k → ι)) :
    |gap b v| ≤ |gap x v| + k * ε := by
  have hl (w : Fin k → ι) : ∑ j, b (w j) ≤ ∑ j, x (w j) :=
    sum_le_sum fun _ _ => (hx _).1
  have hu (w : Fin k → ι) : ∑ j, x (w j) ≤ (∑ j, b (w j)) + k * ε := by
    simpa [sum_add_distrib] using
      (sum_le_sum (s := univ) fun j _ => (hx (w j)).2)
  have h := le_abs_self (gap x v)
  have h' := neg_le_abs (gap x v)
  unfold gap at *
  apply abs_le.mpr
  constructor <;> linarith [hl v.1, hl v.2, hu v.1, hu v.2]

/-- A compactly supported Fourier transform restricts the full even moment
to approximate relations among the cell starts. -/
theorem moment_le {x b : ι → ℝ} {ε δ : ℝ} (k : ℕ)
    (hx : ∀ i, b i ≤ x i ∧ x i ≤ b i + ε)
    (hs : ∀ y, δ < |y| → (∫ ξ, phase y ξ ∂μ) = 0) :
    (∫ ξ, ‖total x ξ‖ ^ (2 * k) ∂μ) ≤
      relations b k (δ + k * ε) * μ.real Set.univ := by
  classical
  let U := (univ : Finset ((Fin k → ι) × (Fin k → ι))).filter
    (fun v => |gap b v| ≤ δ + k * ε)
  have he : (↑(∫ ξ, ‖total x ξ‖ ^ (2 * k) ∂μ) : ℂ) =
      ∑ v ∈ U, ∫ ξ, phase (gap x v) ξ ∂μ := by
    rw [← integral_complex_ofReal]
    simp_rw [expansion]
    rw [integral_finsetSum _ (fun _ _ => phase_integrable _)]
    symm
    apply sum_subset (filter_subset _ _)
    intro v hv ho
    have hn := (not_le.mp fun h => ho (mem_filter.mpr ⟨hv, h⟩))
    exact hs _ (by linarith [gap_control hx v])
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
  refine (norm_sum_le _ _).trans ?_
  have hu : ∀ v ∈ U, ‖∫ ξ, phase (gap x v) ξ ∂μ‖ ≤ μ.real Set.univ := by
    intro v _
    refine (norm_integral_le_integral_norm _).trans ?_
    simp [phase]
  simpa [U, relations] using sum_le_sum hu

private theorem threshold {R A B z h : ℝ} (m : ℕ) (hR : 0 ≤ R) (hA : 0 < A)
    (hz : 0 ≤ z) (hh : 0 ≤ h) (hb : h ≤ B) :
    2 * A * R ^ m * (h * z) ≤ R ^ (m + 1) * h + (2 * A) ^ (m + 1) * B * z ^ (m + 1) := by
  have hB := hh.trans hb
  rcases le_total (2 * A * z) R with h₁ | h₁
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ = R ^ m * h * (2 * A * z) := by ring
      _ ≤ R ^ m * h * R := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by ring
  · apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ = R ^ m * h * (2 * A * z) := by ring
      _ ≤ (2 * A * z) ^ m * B * (2 * A * z) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ hR h₁ m) hb hh (by positivity)) (by positivity)
      _ = _ := by rw [pow_succ, pow_succ, mul_pow, mul_pow]; ring

omit [IsFiniteMeasure μ] in
private theorem power_bound {R A B : ℝ} {H Z : ℝ → ℂ} (m : ℕ)
    (hR : 0 ≤ R) (hA : 0 < A)
    (hi : Integrable H μ) (hj : Integrable (fun ξ => H ξ * Z ξ) μ)
    (hz : Integrable (fun ξ => ‖Z ξ‖ ^ (m + 1)) μ)
    (ha : (∫ ξ, ‖H ξ‖ ∂μ) ≤ A) (hb : ∀ ξ, ‖H ξ‖ ≤ B)
    (hr : R ≤ ‖∫ ξ, H ξ * Z ξ ∂μ‖) :
    R ^ (m + 1) ≤ 2 * (2 * A) ^ m * B * ∫ ξ, ‖Z ξ‖ ^ (m + 1) ∂μ := by
  have h₁ := integral_mono (hj.norm.const_mul (2 * A * R ^ m))
    ((hi.norm.const_mul (R ^ (m + 1))).add (hz.const_mul ((2 * A) ^ (m + 1) * B)))
    (fun ξ => by
      dsimp
      rw [norm_mul]
      exact threshold m hR hA (norm_nonneg _) (norm_nonneg _) (hb ξ))
  simp only [Pi.add_apply] at h₁
  rw [integral_add (hi.norm.const_mul _) (hz.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hr.trans (norm_integral_le_integral_norm _))
    (show 0 ≤ 2 * A * R ^ m by positivity)
  have h₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ R ^ (m + 1) by positivity)
  apply le_of_mul_le_mul_left _ hA
  rw [pow_succ] at h₃ ⊢
  rw [pow_succ, pow_succ] at h₁
  linarith only [h₁, h₂, h₃]

/-- Each frequency contributes a positive real part against a single
integrable discrepancy. The bound depends on its first moment and supremum
and on the number of near relations among the reference frequencies. -/
theorem count_le {x b : ι → ℝ} {ε δ c A B : ℝ} {H : ℝ → ℂ} {k : ℕ} (hk : 0 < k)
    (hx : ∀ i, b i ≤ x i ∧ x i ≤ b i + ε)
    (hs : ∀ y, δ < |y| → (∫ ξ, phase y ξ ∂μ) = 0)
    (hc : 0 ≤ c) (hA : 0 < A) (hB : 0 ≤ B)
    (hi : Integrable H μ) (ha : (∫ ξ, ‖H ξ‖ ∂μ) ≤ A) (hb : ∀ ξ, ‖H ξ‖ ≤ B)
    (he : ∀ i, c ≤ (∫ ξ, phase (x i) ξ * H ξ ∂μ).re) :
    ((Fintype.card ι : ℝ) * c) ^ (2 * k) ≤
      2 * (2 * A) ^ (2 * k - 1) * B * (relations b k (δ + k * ε) * μ.real Set.univ) := by
  have hp (i : ι) : Integrable (fun ξ => phase (x i) ξ * H ξ) μ :=
    hi.bdd_mul (phase_continuous _).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun _ => (Circle.norm_coe _).le)
  have heq : (fun ξ => H ξ * total x ξ) = fun ξ => ∑ i, phase (x i) ξ * H ξ := by
    ext ξ
    rw [total, mul_comm, sum_mul]
  have hj : Integrable (fun ξ => H ξ * total x ξ) μ := by
    rw [heq]
    exact integrable_finsetSum _ fun i _ => hp i
  have hr : (Fintype.card ι : ℝ) * c ≤ ‖∫ ξ, H ξ * total x ξ ∂μ‖ := by
    rw [heq, integral_finsetSum _ (fun i _ => hp i)]
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    simpa using sum_le_sum (s := univ) (fun i _ => he i)
  have ht : Continuous (total x) := continuous_finsetSum _ fun i _ => phase_continuous _
  have hz : Integrable (fun ξ => ‖total x ξ‖ ^ (2 * k)) μ := by
    apply (integrable_const ((Fintype.card ι : ℝ) ^ (2 * k))).mono'
      (ht.norm.pow _).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun ξ => ?_
    simp only [Pi.pow_apply]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖total x ξ‖ ^ (2 * k))]
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold total
    refine (norm_sum_le _ _).trans ?_
    simp [phase]
  have hm : 2 * k - 1 + 1 = 2 * k := by omega
  have h := power_bound (2 * k - 1) (by positivity) hA hi hj (by rw [hm]; exact hz) ha hb hr
  rw [hm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (moment_le k hx hs) (by positivity))

private theorem cell_error {t n T : ℕ} (hT : 0 < T) (ht : T ≤ t) (hn : t ^ 2 ≤ n)
    (hu : n < (t + 1) ^ 2) (u : ℝ) :
    2 * Real.log t - u ≤ Real.log n - u ∧
    Real.log n - u ≤ 2 * Real.log t - u + 2 / T := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast hT.trans_le ht
  have hl := Real.log_le_log (pow_pos ht' 2) (show (t : ℝ) ^ 2 ≤ n by exact_mod_cast hn)
  have hh := Real.log_le_log ((pow_pos ht' 2).trans_le
    (show (t : ℝ) ^ 2 ≤ n by exact_mod_cast hn))
    (show (n : ℝ) ≤ ((t : ℝ) + 1) ^ 2 by exact_mod_cast hu.le)
  rw [Real.log_pow] at hl hh
  have hm := Real.log_le_sub_one_of_pos (div_pos (show 0 < (t : ℝ) + 1 by positivity) ht')
  rw [Real.log_div (by positivity) ht'.ne', add_div, div_self ht'.ne'] at hm
  have hlt : 1 / (t : ℝ) ≤ 1 / (T : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast ht
  norm_num at hl hh
  rw [show (2 : ℝ) / T = 2 * (1 / T : ℝ) by ring]
  constructor <;> linarith

/-- The analytic hypotheses are the transform support, the two bounds on
the common discrepancy and a signed deficit at one endpoint per label.
The factor outside the relation count is exactly 2^(2k) L^(2k+1). -/
theorem cell_count_le {T k : ℕ} (hT : 0 < T) (hk : 0 < k) (t n : ι → ℕ)
    (ht : ∀ i, T ≤ t i) (hn : ∀ i, t i ^ 2 ≤ n i ∧ n i < (t i + 1) ^ 2)
    (u : ℝ) {c L : ℝ} {H : ℝ → ℂ}
    (hs : ∀ y, 1 / (T : ℝ) < |y| → (∫ ξ, phase y ξ ∂μ) = 0)
    (hc : 0 ≤ c) (hL : 0 < L)
    (hi : Integrable H μ) (ha : (∫ ξ, ‖H ξ‖ ∂μ) ≤ L) (hb : ∀ ξ, ‖H ξ‖ ≤ L ^ 2)
    (he : ∀ i, c ≤ (∫ ξ, phase (Real.log (n i) - u) ξ * H ξ ∂μ).re) :
    ((Fintype.card ι : ℝ) * c) ^ (2 * k) ≤
      (2 * L) ^ (2 * k) * L *
        (relations (fun i => 2 * Real.log (t i) - u) k (1 / (T : ℝ) + k * (2 / T)) *
          μ.real Set.univ) := by
  have hx := fun i => cell_error hT (ht i) (hn i).1 (hn i).2 u
  have h := count_le hk hx hs hc hL (sq_nonneg L) hi ha hb he
  have heq : 2 * (2 * L) ^ (2 * k - 1) * L ^ 2 = (2 * L) ^ (2 * k) * L := by
    calc
      _ = (2 * L) ^ (2 * k - 1 + 1) * L := by rw [pow_succ]; ring
      _ = _ := by rw [show 2 * k - 1 + 1 = 2 * k by omega]
  rwa [heq] at h

end LegendreConjecture.Erdos385.EndpointEnergy
