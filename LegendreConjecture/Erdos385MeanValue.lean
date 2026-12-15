module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Group.Integral

/-! # Mean square of the logarithmic prime polynomial -/

public noncomputable section

open FourierTransform MeasureTheory Set
open scoped BigOperators ContDiff ENNReal FourierTransform SchwartzMap

namespace LegendreConjecture.Erdos385

private def meanValueBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def meanValueSchwartz : 𝓢(ℝ, ℂ) :=
  (meanValueBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp meanValueBump.contDiff)

private theorem meanValueSchwartz_support {x : ℝ} (hx : meanValueSchwartz x ≠ 0) :
    |x| < 1 := by
  have hs : x ∈ Function.support meanValueBump := by
    intro h
    exact hx (by change (meanValueBump x : ℂ) = 0; simp [h])
  rw [meanValueBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  exact hs

private theorem meanValueSchwartz_fourier_ne_zero : (𝓕 meanValueSchwartz) 0 ≠ 0 := by
  have hpos : 0 < ∫ x : ℝ, meanValueBump x :=
    integral_pos_of_integrable_nonneg_ne_zero meanValueBump.continuous
      (meanValueBump.continuous.integrable_of_hasCompactSupport meanValueBump.hasCompactSupport)
      meanValueBump.nonneg' (x := 0) (by
        rw [meanValueBump.one_of_mem_closedBall
          (Metric.mem_closedBall_self meanValueBump.rIn_pos.le)]
        exact one_ne_zero)
  have hzero : (𝓕 meanValueSchwartz) 0 = ((∫ x : ℝ, meanValueBump x : ℝ) : ℂ) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
    change (∫ x : ℝ, Complex.ofRealCLM (meanValueBump x)) =
      Complex.ofRealCLM (∫ x : ℝ, meanValueBump x)
    exact Complex.ofRealCLM.integral_comp_comm
      (meanValueBump.continuous.integrable_of_hasCompactSupport meanValueBump.hasCompactSupport)
  rw [hzero]
  exact_mod_cast hpos.ne'

private theorem fourier_shifted_dilate (f : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (u ξ : ℝ) :
    𝓕 (fun x ↦ f ((x - u) / r)) ξ =
      (Real.fourierChar (-(u * ξ)) : ℂ) * ((r : ℂ) * 𝓕 f (r * ξ)) := by
  simp only [Real.fourier_real_eq, Circle.smul_def, smul_eq_mul]
  calc
    (∫ x : ℝ, (Real.fourierChar (-(x * ξ)) : ℂ) * f ((x - u) / r)) =
        ∫ x : ℝ, (Real.fourierChar (-((x + u) * ξ)) : ℂ) * f (x / r) := by
      symm
      simpa only [add_sub_cancel_right] using
        integral_add_right_eq_self
          (fun x : ℝ ↦ (Real.fourierChar (-(x * ξ)) : ℂ) * f ((x - u) / r)) u
    _ = (Real.fourierChar (-(u * ξ)) : ℂ) *
        ∫ x : ℝ, (Real.fourierChar (-(x * ξ)) : ℂ) * f (x / r) := by
      rw [← integral_const_mul]
      congr with x
      rw [show -((x + u) * ξ) = -(u * ξ) + -(x * ξ) by ring,
        Real.fourierChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
    _ = _ := by
      congr 1
      have hs := Measure.integral_comp_div
        (fun x : ℝ ↦ (Real.fourierChar (-(x * (r * ξ))) : ℂ) * f x) r
      rw [abs_of_pos hr] at hs
      rw [← Complex.real_smul, ← hs]
      congr with x
      rw [← mul_assoc, div_mul_cancel₀ _ hr.ne']

private theorem logPrimeFrequency_gap {N p q : ℕ} (hN : 0 < N)
    (hp : p ∈ (4 * N).primesLE) (hq : q ∈ (4 * N).primesLE) (hpq : p < q) :
    1 / (4 * (N : ℝ)) ≤ Real.log ((q : ℝ) / N) - Real.log ((p : ℝ) / N) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).pos
  have hqN : (q : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast Nat.le_of_mem_primesLE hq
  have hd : (p : ℝ) + 1 ≤ q := by exact_mod_cast (show p + 1 ≤ q from hpq)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp' hq')
  rw [Real.log_div hp'.ne' hq'.ne'] at hlog
  rw [Real.log_div hq'.ne' hN'.ne', Real.log_div hp'.ne' hN'.ne']
  calc
    1 / (4 * (N : ℝ)) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hq' hqN
    _ ≤ 1 - (p : ℝ) / q := by
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hq']
      linarith
    _ ≤ _ := by linarith


private def shiftedMeanValueBump (r u : ℝ) (hr : 0 < r) : 𝓢(ℝ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
    meanValueSchwartz).compSubConstCLM ℂ u

private theorem shiftedMeanValueBump_apply {r u x : ℝ} (hr : 0 < r) :
    shiftedMeanValueBump r u hr x = meanValueSchwartz ((x - u) / r) := by
  simp [shiftedMeanValueBump, ContinuousLinearEquiv.unitsEquivAut_apply, div_eq_mul_inv]

/-- The mean square on `[-T,T]` is bounded by a constant times `T` times
the coefficient square sum, uniformly for `T ≥ N > 0`. -/
theorem logDirichletMeanValue :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ T : ℝ, (N : ℝ) ≤ T → ∀ a : ℕ → ℂ,
    (∫⁻ ξ in Icc (-T) T, ENNReal.ofReal
      (‖∑ q ∈ (4 * N).primesLE, a q *
        (Real.fourierChar (-(Real.log ((q : ℝ) / N) * ξ)) : ℂ)‖^2)) ≤
      ENNReal.ofReal (C * T * ∑ q ∈ (4 * N).primesLE, ‖a q‖^2) := by
  let f := meanValueSchwartz
  let d := ‖(𝓕 f) 0‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr meanValueSchwartz_fourier_ne_zero)
  have hopen : IsOpen {ξ : ℝ | d < ‖(𝓕 f) ξ‖} :=
    isOpen_lt continuous_const (𝓕 f).continuous.norm
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0
    (show d < ‖(𝓕 f) 0‖ from half_lt_self (norm_pos_iff.mpr meanValueSchwartz_fourier_ne_zero))
  let c := min (δ / 2) (1 / 10 : ℝ)
  have hc : 0 < c := lt_min (half_pos hδ) (by norm_num)
  have hcδ : c < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hc₁ : c ≤ 1 / 10 := min_le_right _ _
  let B := ∫ x : ℝ, ‖f x‖ ^ 2
  have hB : 0 < B := by
    apply integral_pos_of_integrable_nonneg_ne_zero (f.continuous.norm.pow 2)
      ((f.memLp 2 volume).integrable_norm_pow (by decide)) (fun _ ↦ sq_nonneg _) (x := 0)
    have h0 : f 0 = 1 := by
      change (meanValueBump 0 : ℂ) = 1
      norm_cast
      exact meanValueBump.one_of_mem_closedBall
        (Metric.mem_closedBall_self meanValueBump.rIn_pos.le)
    simp [h0]
  refine ⟨B / (c * d ^ 2), by positivity, ?_⟩
  intro N hN T hNT a
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hT : 0 < T := hN'.trans_le hNT
  let r := c / T
  have hr : 0 < r := div_pos hc hT
  have hrsep : 2 * r < 1 / (4 * (N : ℝ)) := by
    calc
      2 * r ≤ 2 * ((1 / 10) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_left hc.le hN' hNT).trans
            (div_le_div_of_nonneg_right hc₁ hN'.le)) (by norm_num)
      _ < _ := by
        rw [← mul_div_assoc, ← div_div, div_lt_div_iff_of_pos_right hN']
        norm_num
  let s := (4 * N).primesLE
  let u (q : ℕ) := Real.log ((q : ℝ) / N)
  let b (q : ℕ) := a q • shiftedMeanValueBump r (u q) hr
  let G := ∑ q ∈ s, b q
  let P (ξ : ℝ) := ∑ q ∈ s, a q * (Real.fourierChar (-(u q * ξ)) : ℂ)
  have hb (q : ℕ) (x : ℝ) : b q x = a q * f ((x - u q) / r) := by
    simp [b, f, shiftedMeanValueBump_apply, smul_eq_mul]
  have hnear (x : ℝ) (q : ℕ) (hq : b q x ≠ 0) : |x - u q| < r := by
    have hf : f ((x - u q) / r) ≠ 0 := by
      intro hf
      exact hq (by simp [hb, hf])
    have h := meanValueSchwartz_support hf
    rwa [abs_div, abs_of_pos hr, div_lt_iff₀ hr, one_mul] at h
  have hdisj (x : ℝ) {p q : ℕ} (hp : p ∈ s) (hq : q ∈ s) (hpq : p < q)
      (hpn : b p x ≠ 0) (hqn : b q x ≠ 0) : False := by
    have hgap := logPrimeFrequency_gap hN hp hq hpq
    have hleft := (abs_lt.mp (hnear x p hpn)).2
    have hright := (abs_lt.mp (hnear x q hqn)).1
    change 1 / (4 * (N : ℝ)) ≤ u q - u p at hgap
    linarith
  have hpoint (x : ℝ) : ‖G x‖ ^ 2 = ∑ q ∈ s, ‖b q x‖ ^ 2 := by
    simp only [G, sum_apply]
    by_cases hex : ∃ q ∈ s, b q x ≠ 0
    · obtain ⟨q, hq, hqn⟩ := hex
      have hother (p : ℕ) (hp : p ∈ s) (hpq : p ≠ q) : b p x = 0 := by
        by_contra hpn
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · exact hdisj x hp hq hlt hpn hqn
        · exact hdisj x hq hp hgt hqn hpn
      rw [Finset.sum_eq_single_of_mem q hq hother,
        Finset.sum_eq_single_of_mem q hq (fun p hp hpq ↦ by simp [hother p hp hpq])]
    · push Not at hex
      have hzero : (∑ q ∈ s, ‖b q x‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by simp [hex q hq]
      simp [Finset.sum_eq_zero hex, hzero]
  have hbEnergy (q : ℕ) : (∫ x : ℝ, ‖b q x‖ ^ 2) = r * B * ‖a q‖ ^ 2 := by
    simp_rw [hb, norm_mul, mul_pow]
    rw [integral_const_mul]
    have htranslate :
        (∫ x : ℝ, ‖f ((x - u q) / r)‖ ^ 2) = ∫ x : ℝ, ‖f (x / r)‖ ^ 2 := by
      simpa only [sub_eq_add_neg] using
        integral_add_right_eq_self (fun x : ℝ ↦ ‖f (x / r)‖ ^ 2) (-u q)
    rw [htranslate, Measure.integral_comp_div (fun x ↦ ‖f x‖ ^ 2) r,
      abs_of_pos hr, smul_eq_mul]
    change ‖a q‖ ^ 2 * (r * B) = _
    ring
  have hEnergy : (∫ x : ℝ, ‖G x‖ ^ 2) = r * B * ∑ q ∈ s, ‖a q‖ ^ 2 := by
    simp_rw [hpoint]
    rw [integral_finsetSum s (fun q _ ↦ ((b q).memLp 2 volume).integrable_norm_pow (by decide)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ hbEnergy q
  have hFourier (ξ : ℝ) : (𝓕 G) ξ = (r : ℂ) * (𝓕 f) (r * ξ) * P ξ := by
    have hFourierBump (q : ℕ) : (𝓕 (shiftedMeanValueBump r (u q) hr)) ξ =
        (Real.fourierChar (-(u q * ξ)) : ℂ) * ((r : ℂ) * (𝓕 f) (r * ξ)) := by
      have hshift : (shiftedMeanValueBump r (u q) hr : ℝ → ℂ) =
          fun x ↦ f ((x - u q) / r) := funext fun _ ↦ shiftedMeanValueBump_apply hr
      simpa only [SchwartzMap.fourier_coe, hshift] using fourier_shifted_dilate f hr (u q) ξ
    simp only [G, b, P, fourier_sum, sum_apply, fourier_smul,
      smul_apply, smul_eq_mul, hFourierBump, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hPn : IntegrableOn (fun ξ ↦ ‖P ξ‖ ^ 2) (Icc (-T) T) := by
    have hP : Continuous P := by
      apply continuous_finsetSum
      intro q _
      exact continuous_const.mul (continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (by fun_prop)))
    exact (hP.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hFourierIntegrable : Integrable (fun ξ ↦ ‖(𝓕 G) ξ‖ ^ 2) :=
    ((𝓕 G).memLp 2 volume).integrable_norm_pow (by decide)
  have hdom (ξ : ℝ) (hξ : ξ ∈ Icc (-T) T) :
      r ^ 2 * d ^ 2 * ‖P ξ‖ ^ 2 ≤ ‖(𝓕 G) ξ‖ ^ 2 := by
    have hξc : |r * ξ| ≤ c := by
      rw [abs_mul, abs_of_pos hr]
      calc
        r * |ξ| ≤ r * T := mul_le_mul_of_nonneg_left (abs_le.mpr hξ) hr.le
        _ = c := div_mul_cancel₀ _ hT.ne'
    have hlower : d ≤ ‖(𝓕 f) (r * ξ)‖ :=
      (hball (by simpa [Metric.mem_ball, Real.dist_eq] using hξc.trans_lt hcδ)).le
    rw [hFourier, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      mul_pow, mul_pow]
    gcongr
  have hmean :
      r ^ 2 * d ^ 2 * (∫ ξ in Icc (-T) T, ‖P ξ‖ ^ 2) ≤
        r * B * ∑ q ∈ s, ‖a q‖ ^ 2 := by
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ ξ in Icc (-T) T, ‖(𝓕 G) ξ‖ ^ 2 :=
        setIntegral_mono_on (hPn.const_mul _) hFourierIntegrable.integrableOn measurableSet_Icc hdom
      _ ≤ ∫ ξ : ℝ, ‖(𝓕 G) ξ‖ ^ 2 :=
        setIntegral_le_integral hFourierIntegrable (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ = _ := (SchwartzMap.integral_norm_sq_fourier G).trans hEnergy
  change (∫⁻ ξ in Icc (-T) T, ENNReal.ofReal (‖P ξ‖ ^ 2)) ≤
    ENNReal.ofReal (B / (c * d ^ 2) * T * ∑ q ∈ s, ‖a q‖ ^ 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hPn (ae_of_all _ fun _ ↦ sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (r * B * ∑ q ∈ s, ‖a q‖ ^ 2) / (r ^ 2 * d ^ 2) :=
      (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hmean)
    _ = _ := by
      dsimp [r]
      field_simp [hT.ne', hc.ne', hd.ne']

end LegendreConjecture.Erdos385
