module

public import LegendreConjecture.Erdos385PrimePowers
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import LegendreConjecture.Erdos385ZeroDecay
import LegendreConjecture.GuinandWeil
import LegendreConjecture.TrivialMultiplicity
import LegendreConjecture.ZetaHalfValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The smoothed smaller-prime Fourier estimate used to localize Erdős 385. -/

public section

noncomputable section

namespace LegendreConjecture.Erdos385

open Finset Filter MeasureTheory OneSidedZeros Set
open scoped ArithmeticFunction ComplexConjugate ContDiff FourierTransform SchwartzMap Topology

private def phase (ξ v : ℝ) : ℂ := Real.fourierChar (-(v * ξ))

private theorem phase_eq (ξ v : ℝ) :
    phase ξ v = Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I) := by
  rw [phase, Real.fourierChar_apply]
  congr 3
  ring

private theorem norm_phase (ξ v : ℝ) : ‖phase ξ v‖ = 1 := Circle.norm_coe _

private def kernel (A : ℝ → ℝ) (a ξ : ℝ) (s : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (s * y) * (A (Real.exp (y - a)) : ℂ) * phase ξ (y - a)

private def transform (A : ℝ → ℝ) (a ξ : ℝ) (s : ℂ) : ℂ :=
  ∫ y, kernel A a ξ s y

private def test (A : ℝ → ℝ) (a ξ : ℝ) (η : ℂ) (y : ℝ) : ℝ :=
  Real.exp (y / 2) * (η * ((A (Real.exp (y - a)) : ℂ) * phase ξ (y - a))).re

private theorem cutoff_interval {A : ℝ → ℝ}
    (hA : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1)
    {a y : ℝ} (hy : A (Real.exp (y - a)) ≠ 0) :
    y ∈ Set.Icc (a + Real.log (1 / 2)) a := by
  have h := hA hy
  have hlo := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1 / 2)).mpr
    (show (1 / 2 : ℝ) ≤ Real.exp (y - a) by linarith [h.1])
  have hhi := Real.exp_le_exp.mp (show Real.exp (y - a) ≤ Real.exp 0 by
    rw [Real.exp_zero]
    linarith [h.2])
  exact ⟨by linarith, by linarith⟩

private theorem kernel_integrable {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hs : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1) (a ξ : ℝ) (s : ℂ) :
    Integrable (kernel A a ξ s) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold kernel
    simp only [phase_eq]
    fun_prop
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := a + Real.log (1 / 2)) (b := a))
    intro y hy
    apply cutoff_interval (a := a) hs
    intro hz
    exact hy (by simp [kernel, hz])

private theorem test_smooth {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (a ξ : ℝ) (η : ℂ) :
    ContDiff ℝ ∞ (test A a ξ η) := by
  have hc : ContDiff ℝ ∞ (fun y : ℝ ↦ ((A (Real.exp (y - a)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hA.comp (Real.contDiff_exp.comp
      (contDiff_id.sub contDiff_const)))
  have he : ContDiff ℝ ∞ (fun y : ℝ ↦ -(2 * Real.pi * (y - a) * ξ)) := by fun_prop
  have hp : ContDiff ℝ ∞ (fun y ↦ phase ξ (y - a)) := by
    simp only [phase_eq]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp he).mul contDiff_const)
  exact (Real.contDiff_exp.comp (contDiff_id.div_const 2)).mul
    (Complex.reCLM.contDiff.comp (contDiff_const.mul (hc.mul hp)))

private theorem test_support {A : ℝ → ℝ}
    (hs : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1) (a ξ : ℝ) (η : ℂ) :
    Function.support (test A a ξ η) ⊆ Set.Icc (a + Real.log (1 / 2)) a := by
  intro y hy
  apply cutoff_interval hs
  intro hz
  exact hy (by simp [test, hz])

private theorem transform_shift (A : ℝ → ℝ) (a ξ : ℝ) (s : ℂ) :
    transform A a ξ s = Complex.exp (s * a) * transform A 0 ξ s := by
  unfold transform
  rw [← integral_const_mul, ← integral_sub_right_eq_self
    (fun v ↦ Complex.exp (s * (a : ℂ)) * kernel A 0 ξ s v) a]
  apply integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [kernel, sub_zero, Complex.ofReal_sub]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
  congr 3
  ring

private theorem transform_pole (A : ℝ → ℝ) (N : ℕ) (hN : 0 < N) (ξ : ℝ) :
    transform A (Real.log N) ξ 1 =
      𝓕 (fun v ↦ ((N : ℝ) * Real.exp v * A (Real.exp v) : ℝ) : ℝ → ℂ) ξ := by
  rw [transform_shift, Real.fourier_real_eq, transform, ← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  simp only [kernel, phase, sub_zero, one_mul, Circle.smul_def, Complex.ofReal_mul,
    Complex.ofReal_exp]
  rw [← Complex.ofReal_exp, Real.exp_log hNp]
  ring

private theorem transform_critical (A : ℝ → ℝ) (a ξ : ℝ) (s : ℂ) (hs : s.re = 1 / 2) :
    transform A a ξ s = Complex.exp (s * a) *
      𝓕 (fun v ↦ (Real.exp (v / 2) * A (Real.exp v) : ℝ) : ℝ → ℂ)
        ((2 * Real.pi * ξ - s.im) / (2 * Real.pi)) := by
  rw [transform_shift, Real.fourier_real_eq_integral_exp_smul, transform]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [kernel, sub_zero, phase_eq, smul_eq_mul]
  rw [Complex.ofReal_mul (Real.exp _) (A _), Complex.ofReal_exp]
  rw [mul_comm _ (Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I)),
    ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hi : Real.pi ≠ 0 := Real.pi_ne_zero
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re, hs,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add]
    ring
  · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
    field_simp
    ring

private theorem logTransform_test_re {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hs : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1)
    (a ξ : ℝ) (η s : ℂ) :
    (logTransform (test A a ξ η) s).re =
      ((η * transform A a ξ s).re + (η * transform A a ξ (conj s)).re) / 2 := by
  let f (y : ℝ) := Complex.exp ((s - 1 / 2) * (y : ℂ)) * (test A a ξ η y : ℂ)
  have hf : Integrable f := by
    apply Continuous.integrable_of_hasCompactSupport
    · have h := (test_smooth hA a ξ η).continuous
      unfold f
      fun_prop
    · apply HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := a + Real.log (1 / 2)) (b := a))
      intro y hy
      apply test_support hs a ξ η
      intro hz
      exact hy (by simp [f, hz])
  have h₁ := (kernel_integrable hA hs a ξ s).const_mul η
  have h₂ := (kernel_integrable hA hs a ξ (conj s)).const_mul η
  have h₁' : Integrable (fun y ↦ (η * kernel A a ξ s y).re) := h₁.re
  have h₂' : Integrable (fun y ↦ (η * kernel A a ξ (conj s) y).re) := h₂.re
  have hrf : (∫ y, f y).re = ∫ y, (f y).re := (integral_re hf).symm
  have hr₁ : (∫ y, η * kernel A a ξ s y).re = ∫ y, (η * kernel A a ξ s y).re :=
    (integral_re h₁).symm
  have hr₂ : (∫ y, η * kernel A a ξ (conj s) y).re = ∫ y, (η * kernel A a ξ (conj s) y).re :=
    (integral_re h₂).symm
  change (∫ y, f y).re = _
  rw [hrf, transform, transform, ← integral_const_mul, ← integral_const_mul,
    hr₁, hr₂, ← integral_add h₁' h₂']
  simp only [div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have he : Complex.exp ((s - 1 / 2) * (y : ℂ)) * (Real.exp (y / 2) : ℂ) =
      Complex.exp (s * (y : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hc : Complex.exp (conj s * (y : ℂ)) = conj (Complex.exp (s * (y : ℂ))) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  unfold f test kernel
  rw [Complex.ofReal_mul, ← mul_assoc, he, hc,
    show η * (Complex.exp (s * (y : ℂ)) * (A (Real.exp (y - a)) : ℂ) * phase ξ (y - a)) =
      Complex.exp (s * (y : ℂ)) * (η * ((A (Real.exp (y - a)) : ℂ) * phase ξ (y - a))) by ring,
    show η * (conj (Complex.exp (s * (y : ℂ))) * (A (Real.exp (y - a)) : ℂ) *
        phase ξ (y - a)) =
      conj (Complex.exp (s * (y : ℂ))) *
        (η * ((A (Real.exp (y - a)) : ℂ) * phase ξ (y - a))) by ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, mul_zero, sub_zero]
  ring


private def trivial (k : ℕ) : ℂ := -2 * ((k : ℂ) + 1)

private theorem trivial_injective : Function.Injective trivial := by
  intro k j h
  exact_mod_cast add_right_cancel (mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) h)

private theorem norm_transform_trivial {A : ℝ → ℝ}
    (hs : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1)
    (h₀ : ∀ x, 0 ≤ A x) (h₁ : ∀ x, A x ≤ 1) {N : ℕ} (hN : 4 ≤ N)
    (ξ : ℝ) (k : ℕ) :
    ‖transform A (Real.log N) ξ (trivial k)‖ ≤ (1 / 4 : ℝ)^(k + 1) := by
  let a := Real.log N
  let J := Set.Icc (a + Real.log (1 / 2)) a
  have hNp : 0 < (N : ℝ) := by positivity
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : a + Real.log (1 / 2) ≤ a := by
    linarith [Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  have hleft : Real.log 2 ≤ a + Real.log (1 / 2) := by
    dsimp [a]
    rw [← Real.log_mul hNp.ne' (by norm_num)]
    exact Real.log_le_log (by norm_num) (by linarith)
  unfold transform
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) (fun y hy ↦ by
    have hz : A (Real.exp (y - a)) = 0 := by
      by_contra hn
      exact hy (cutoff_interval hs hn)
    simp [kernel, a, hz])]
  calc
    _ ≤ (1 / 4 : ℝ)^(k + 1) * volume.real J := by
      apply norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
      intro y hy
      rw [kernel, norm_mul, norm_phase, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (h₀ _), Complex.norm_exp]
      refine (mul_le_of_le_one_right (Real.exp_nonneg _) (h₁ _)).trans ?_
      have hy₂ := hleft.trans hy.1
      have hreal : ((trivial k) * (y : ℂ)).re = -2 * ((k : ℝ) + 1) * y := by
        simp [trivial, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hreal]
      calc
        _ ≤ Real.exp (-2 * ((k : ℝ) + 1) * Real.log 2) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy₂
            (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
        _ = _ := by
          rw [show -2 * ((k : ℝ) + 1) * Real.log 2 = ((k + 1 : ℕ) : ℝ) *
            (-(2 * Real.log 2)) by push_cast; ring, Real.exp_nat_mul, Real.exp_neg,
            show (2 : ℝ) * Real.log 2 = (↑(2 : ℕ) : ℝ) * Real.log 2 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          norm_num
    _ ≤ _ := by
      dsimp only [J]
      rw [Real.volume_real_Icc_of_le ha]
      apply mul_le_of_le_one_right (by positivity)
      rw [show a - (a + Real.log (1 / 2)) = Real.log 2 by
        rw [one_div, Real.log_inv]; ring]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem transform_decay {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hs : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ), 0 < N → ∀ (ξ : ℝ) (s : ℂ), s.re = 1 / 2 →
      ‖transform A (Real.log N) ξ s‖ ≤
        D * Real.sqrt N / (1 + |s.im - 2 * Real.pi * ξ|)^3 := by
  let φ (v : ℝ) : ℂ := (Real.exp (v / 2) * A (Real.exp v) : ℝ)
  have hφ : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := Real.log (1 / 2)) (b := 0))
    intro v hv
    have hh := cutoff_interval (a := 0) hs (show A (Real.exp (v - 0)) ≠ 0 by
      simp only [sub_zero]
      intro hz
      exact hv (by simp [φ, hz]))
    simpa only [zero_add] using hh
  have hdφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp
    ((Real.contDiff_exp.comp (contDiff_id.div_const 2)).mul (hA.comp Real.contDiff_exp))
  obtain ⟨C, hC, hbound⟩ := exists_fourier_decay_three (hφ.toSchwartzMap hdφ)
  have hp : 0 < 2 * Real.pi := by positivity
  have hp₁ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨C * (2 * Real.pi)^3, by positivity, ?_⟩
  intro N hN ξ s hsr
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [transform_critical A _ ξ s hsr, norm_mul, Complex.norm_exp,
    show (s * (Real.log (N : ℝ) : ℂ)).re = Real.log N / 2 by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hsr, mul_zero, sub_zero]
      ring]
  rw [← Real.log_sqrt hNp.le, Real.exp_log (Real.sqrt_pos.mpr hNp)]
  let d := |s.im - 2 * Real.pi * ξ|
  have heq : |(2 * Real.pi * ξ - s.im) / (2 * Real.pi)| = d / (2 * Real.pi) := by
    rw [abs_div, abs_of_pos hp, abs_sub_comm]
  have hb := hbound ((2 * Real.pi * ξ - s.im) / (2 * Real.pi))
  change ‖𝓕 φ _‖ ≤ _ at hb
  rw [heq] at hb
  calc
    _ ≤ Real.sqrt N * (C / (1 + d / (2 * Real.pi))^3) :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = (C * (2 * Real.pi)^3) * Real.sqrt N / (2 * Real.pi + d)^3 := by
      have hd : 0 < 2 * Real.pi + d := by dsimp [d]; positivity
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 3)

private theorem test_prime_sum {A : ℝ → ℝ}
    (hs : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1)
    {N : ℕ} (hN : 0 < N) (ξ : ℝ) (η : ℂ) :
    (∑' m : ℕ, Λ m / Real.sqrt m * test A (Real.log N) ξ η (Real.log m)) =
      (η * ∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) *
        ((A ((m : ℝ) / N) : ℂ) * phase ξ (Real.log ((m : ℝ) / N)))).re := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlog (m : ℕ) (hm : 0 < m) : Real.log (m : ℝ) - Real.log (N : ℝ) =
      Real.log ((m : ℝ) / N) := (Real.log_div (by exact_mod_cast hm.ne') hNp.ne').symm
  rw [tsum_eq_sum (s := Finset.Icc 1 N), mul_sum, Complex.re_sum]
  · apply sum_congr rfl
    intro m hm
    have hm' : 0 < m := (Finset.mem_Icc.mp hm).1
    have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm'
    unfold test
    rw [hlog m hm', Real.exp_log (div_pos hm₀ hNp), ← Real.log_sqrt hm₀.le,
      Real.exp_log (Real.sqrt_pos.mpr hm₀)]
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hm₀).ne', mul_left_comm η (Λ m : ℂ)]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · intro m hm
    by_cases hm₀ : m = 0
    · simp [hm₀]
    have hm' := Nat.pos_of_ne_zero hm₀
    have hgt : N < m := by
      by_contra! h
      exact hm (Finset.mem_Icc.mpr ⟨hm', h⟩)
    have hcut : A ((m : ℝ) / N) = 0 := by
      by_contra hn
      have h := (hs hn).2
      have hgt' : (N : ℝ) < m := by exact_mod_cast hgt
      linarith [(lt_div_iff₀ hNp).mpr (by simpa using hgt' : 1 * (N : ℝ) < m)]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm'
    simp [test, hlog m hm', Real.exp_log (div_pos hmR hNp), hcut]


private theorem abs_logTransform_test_re_le {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hs : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1)
    (a ξ : ℝ) {η : ℂ} (hη : ‖η‖ ≤ 1) (s : ℂ) :
    |(logTransform (test A a ξ η) s).re| ≤
      (‖transform A a ξ s‖ + ‖transform A a ξ (conj s)‖) / 2 := by
  rw [logTransform_test_re hA hs a ξ η s, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  all_goals
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hη

private theorem trivial_sum_bound {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hs : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1)
    (h₀ : ∀ x, 0 ≤ A x) (h₁ : ∀ x, A x ≤ 1) {N : ℕ} (hN : 4 ≤ N)
    (ξ : ℝ) {η : ℂ} (hη : ‖η‖ ≤ 1) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ Set.range trivial) :
    (∑ z ∈ S, zeroMass z * |(logTransform (test A (Real.log N) ξ η) z).re|) ≤ 1 := by
  classical
  let T := S.preimage trivial trivial_injective.injOn
  have hT : T.image trivial = S := by
    rw [Finset.image_preimage]
    exact filter_eq_self.mpr hS
  let f (k : ℕ) := (1 / 4 : ℝ)^(k + 1)
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hf : Summable f := by simpa only [f, pow_succ] using hg.mul_right (1 / 4 : ℝ)
  rw [← hT, sum_image trivial_injective.injOn]
  calc
    _ ≤ ∑ k ∈ T, f k := by
      apply sum_le_sum
      intro k _
      have hm : zeroMass (trivial k) = 1 := by
        unfold zeroMass trivial
        rw [trivial_multiplicity, Nat.cast_one]
      rw [hm, one_mul]
      have h := abs_logTransform_test_re_le hA hs (Real.log N) ξ hη (trivial k)
      have hconj : conj (trivial k) = trivial k := by
        have htwo : conj (2 : ℂ) = 2 := by
          change conj ((2 : ℕ) : ℂ) = ((2 : ℕ) : ℂ)
          exact map_natCast _ _
        rw [trivial, map_mul, map_add, map_neg, map_one, map_natCast, htwo]
      rw [hconj] at h
      exact h.trans (by linarith [norm_transform_trivial hs h₀ h₁ hN ξ k])
    _ ≤ ∑' k, f k := hf.sum_le_tsum _ (fun _ _ ↦ by dsimp [f]; positivity)
    _ ≤ 1 := by
      simp only [f, pow_succ, hg.tsum_mul_right]
      rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
      norm_num

private theorem nontrivial_sum_bound {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hs : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ (ξ : ℝ) (η : ℂ), ‖η‖ ≤ 1 →
      ∀ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ z ∉ Set.range trivial) →
      (∑ z ∈ S, zeroMass z * |(logTransform (test A (Real.log N) ξ η) z).re|) ≤
        C * Real.sqrt N * Real.log (|2 * Real.pi * ξ| + 10) := by
  obtain ⟨D, hD, hdecay⟩ := transform_decay hA hs
  obtain ⟨K, hK, htail⟩ := zeta_nonreal_tail_bound
  refine ⟨D * K, by positivity, ?_⟩
  intro N hN ξ η hη S hS
  let t := 2 * Real.pi * ξ
  let w (u : ℝ) (z : ℂ) := zeroMass z / (1 + |z.im - u|)^3
  have hre (z : ℂ) (hz : z ∈ S) : z.re = 1 / 2 := by
    obtain ⟨hz0, hzt⟩ := hS z hz
    exact rh z hz0 (fun ⟨k, hk⟩ ↦ hzt ⟨k, hk.symm⟩)
      (fun h ↦ riemannZeta_one_ne_zero (h ▸ hz0))
  have hnonreal (z : ℂ) (hz : z ∈ S) : riemannZeta z = 0 ∧ z.im ≠ 0 := by
    refine ⟨(hS z hz).1, fun hi ↦ zeta_half_ne_zero ?_⟩
    have he : z = 1 / 2 := by apply Complex.ext <;> norm_num [hre z hz, hi]
    exact he ▸ (hS z hz).1
  have hp := htail t S hnonreal
  have hn := htail (-t) S hnonreal
  change (∑ z ∈ S, w t z) ≤ K * Real.log (|t| + 10) at hp
  change (∑ z ∈ S, w (-t) z) ≤ K * Real.log (|-t| + 10) at hn
  rw [abs_neg] at hn
  calc
    _ ≤ ∑ z ∈ S, (D * Real.sqrt N / 2) * (w t z + w (-t) z) := by
      apply sum_le_sum
      intro z hz
      have hz₁ := hdecay N hN ξ z (hre z hz)
      have hz₂ := hdecay N hN ξ (conj z) (by simpa using hre z hz)
      change ‖transform A (Real.log N) ξ z‖ ≤ _ / (1 + |z.im - t|)^3 at hz₁
      change ‖transform A (Real.log N) ξ (conj z)‖ ≤ _ / (1 + |(conj z).im - t|)^3 at hz₂
      rw [Complex.conj_im, show -z.im - t = -(z.im - (-t)) by ring, abs_neg] at hz₂
      have h := (abs_logTransform_test_re_le hA hs (Real.log N) ξ hη z).trans
        (div_le_div_of_nonneg_right (add_le_add hz₁ hz₂) (by norm_num))
      refine (mul_le_mul_of_nonneg_left h (zeroMass_nonneg _)).trans_eq ?_
      unfold w
      ring
    _ = (D * Real.sqrt N / 2) * ((∑ z ∈ S, w t z) + ∑ z ∈ S, w (-t) z) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ (D * Real.sqrt N / 2) * (K * Real.log (|t| + 10) + K * Real.log (|t| + 10)) :=
      mul_le_mul_of_nonneg_left (add_le_add hp hn) (by positivity)
    _ = _ := by ring

private theorem vonMangoldt_fourier_bound {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hs : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1)
    (h₀ : ∀ x, 0 ≤ A x) (h₁ : ∀ x, A x ≤ 1) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 4 ≤ N → ∀ ξ : ℝ,
      ‖(∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) *
          ((A ((m : ℝ) / N) : ℂ) * phase ξ (Real.log ((m : ℝ) / N)))) -
        transform A (Real.log N) ξ 1‖ ≤
        2 * (C * Real.sqrt N * Real.log (|2 * Real.pi * ξ| + 10) + 1) := by
  classical
  obtain ⟨C, hC, hbound⟩ := nontrivial_sum_bound hA hs rh
  refine ⟨C, hC, ?_⟩
  intro N hN ξ
  let a := Real.log N
  let E := (∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) *
    ((A ((m : ℝ) / N) : ℂ) * phase ξ (Real.log ((m : ℝ) / N)))) - transform A a ξ 1
  have hNp : 0 < N := by omega
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a + Real.log (1 / 2) := by
    dsimp [a]
    rw [← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_pos (by linarith)
  have proj (η : ℂ) (hη : ‖η‖ ≤ 1) :
      |(η * E).re| ≤ C * Real.sqrt N * Real.log (|2 * Real.pi * ξ| + 10) + 1 := by
    let F := test A a ξ η
    let W := logTransform F
    let R (z : ℂ) := if riemannZeta z = 0 then zeroMass z * (W z).re else 0
    let P (z : ℂ) := if z = 1 then (W 1).re else 0
    have hF := test_support hs a ξ η
    have hgw := guinand_weil (test_smooth hA a ξ η)
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hF)
      (fun y hy ↦ by by_contra hn; exact (not_lt_of_ge hy) (ha.trans_le (hF hn).1))
    have hp : HasSum P (W 1).re := hasSum_ite_eq (1 : ℂ) _
    have hterms (z : ℂ) : P z - realResidue W z = R z := by
      by_cases hz : z = 1
      · subst z
        simp [P, R, realResidue, riemannZeta_one_ne_zero]
      · by_cases hz₀ : riemannZeta z = 0 <;> simp [P, R, realResidue, hz, hz₀, zeroMass]
    have hsum := (hp.sub hgw).congr_fun fun z ↦ (hterms z).symm
    have hmain : (W 1).re = (η * transform A a ξ 1).re := by
      have he := logTransform_test_re hA hs a ξ η 1
      simpa only [F, W, map_one, ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        using he
    rw [test_prime_sum hs hNp, hmain, ← Complex.sub_re, ← mul_sub] at hsum
    have he : transform A a ξ 1 - (∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) *
        ((A ((m : ℝ) / N) : ℂ) * phase ξ (Real.log ((m : ℝ) / N)))) = -E := by
      dsimp only [E]
      ring
    rw [he, mul_neg, Complex.neg_re] at hsum
    change HasSum R (-(η * E).re) at hsum
    have hconv : Tendsto (fun T : Finset ℂ ↦ ∑ z ∈ T, R z) atTop (𝓝 (-(η * E).re)) := hsum
    rw [← abs_neg (η * E).re]
    apply le_of_tendsto hconv.abs
    apply Eventually.of_forall
    intro T
    let Z := T.filter (fun z ↦ riemannZeta z = 0)
    let U := Z.filter (fun z ↦ z ∈ Set.range trivial)
    let V := Z.filter (fun z ↦ z ∉ Set.range trivial)
    calc
      _ ≤ ∑ z ∈ T, |R z| := abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ Z, zeroMass z * |(W z).re| := by
        rw [sum_filter]
        refine sum_congr rfl fun z _ ↦ ?_
        by_cases h : riemannZeta z = 0 <;> simp [R, h, abs_mul, abs_of_nonneg (zeroMass_nonneg _)]
      _ = (∑ z ∈ U, zeroMass z * |(W z).re|) + ∑ z ∈ V, zeroMass z * |(W z).re| :=
        (sum_filter_add_sum_filter_not Z (fun z ↦ z ∈ Set.range trivial) _).symm
      _ ≤ _ := by
        have hu := trivial_sum_bound hA hs h₀ h₁ hN ξ hη U (fun z hz ↦ (mem_filter.mp hz).2)
        have hv := hbound N hNp ξ η hη V (fun z hz ↦
          ⟨(mem_filter.mp (mem_filter.mp hz).1).2, (mem_filter.mp hz).2⟩)
        change (∑ z ∈ U, zeroMass z * |(W z).re|) ≤ 1 at hu
        change (∑ z ∈ V, zeroMass z * |(W z).re|) ≤ _ at hv
        linarith
  have hRe : |E.re| ≤ C * Real.sqrt N * Real.log (|2 * Real.pi * ξ| + 10) + 1 := by
    simpa only [one_mul] using proj 1 (by simp)
  have hIm : |E.im| ≤ C * Real.sqrt N * Real.log (|2 * Real.pi * ξ| + 10) + 1 := by
    simpa [Complex.mul_re] using proj (-Complex.I) (by simp)
  exact (Complex.norm_le_abs_re_add_abs_im E).trans (by linarith)

/-- The RH input for localization, for any fixed smooth cutoff supported in
`(1/2, 1)` and taking values in `[0, 1]`. The Fourier convention and both
measures are written out so the estimate can be used independently of localization. -/
theorem halfPrimeFourierBound_of_rh (rh : RiemannHypothesis)
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (hs : Function.support A ⊆ Set.Ioo (1 / 2 : ℝ) 1)
    (h₀ : ∀ x, 0 ≤ A x) (h₁ : ∀ x, A x ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ ξ : ℝ,
      ‖(∑ p ∈ N.primesLE, ((Real.log p * A ((p : ℝ) / N) : ℝ) : ℂ) *
          (Real.fourierChar (-(Real.log ((p : ℝ) / N) * ξ)) : ℂ)) -
        𝓕 (fun v ↦ (↑((N : ℝ) * Real.exp v * A (Real.exp v)) : ℂ)) ξ‖ ≤
        C * Real.sqrt N * Real.log (2 * N + |ξ|) := by
  obtain ⟨C, hC, hB⟩ := vonMangoldt_fourier_bound hA hs h₀ h₁ rh
  let K := Real.log (10 + 2 * Real.pi) + 1
  have hK : 0 < K := by
    dsimp [K]
    have hp := Real.pi_pos
    linarith [Real.log_nonneg (show 1 ≤ 10 + 2 * Real.pi by linarith)]
  refine ⟨2 + 2 * (C * K + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN ξ
  have hNp : 0 < N := by omega
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  let w (n : ℕ) : ℂ := (A ((n : ℝ) / N) : ℂ) * phase ξ (Real.log ((n : ℝ) / N))
  have hw (n : ℕ) : ‖w n‖ ≤ 1 := by
    simpa only [w, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (h₀ _)]
      using h₁ ((n : ℝ) / N)
  let P := ∑ p ∈ N.primesLE, (Real.log p : ℂ) * w p
  let M := ∑ n ∈ Finset.Icc 1 N, (Λ n : ℂ) * w n
  let F := transform A (Real.log N) ξ 1
  let L := Real.log (2 * (N : ℝ) + |ξ|)
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three, abs_nonneg ξ]
  have hlogN : Real.log N ≤ L :=
    Real.log_le_log (by positivity) (by linarith [abs_nonneg ξ])
  have hfreq : Real.log (|2 * Real.pi * ξ| + 10) ≤ K * L := by
    have hp : 0 ≤ 2 * Real.pi := by positivity
    have hbase : 0 < 2 * (N : ℝ) + |ξ| := by positivity
    have hle : |2 * Real.pi * ξ| + 10 ≤ (10 + 2 * Real.pi) * (2 * (N : ℝ) + |ξ|) := by
      rw [abs_mul, abs_of_nonneg hp]
      nlinarith [mul_nonneg hp (show 0 ≤ (N : ℝ) by positivity), abs_nonneg ξ]
    calc
      _ ≤ Real.log ((10 + 2 * Real.pi) * (2 * (N : ℝ) + |ξ|)) :=
        Real.log_le_log (by positivity) hle
      _ = Real.log (10 + 2 * Real.pi) + L := Real.log_mul (by positivity) hbase.ne'
      _ ≤ _ := by
        have h := mul_nonneg (Real.log_nonneg (show 1 ≤ 10 + 2 * Real.pi by linarith))
          (sub_nonneg.mpr hL)
        dsimp [K]
        nlinarith only [h]
  have hroot : 1 ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith
  have hbudget : 1 ≤ Real.sqrt N * L := by
    exact one_le_mul_of_one_le_of_one_le hroot hL
  have hpf : P - F = (P - M) + (M - F) := by ring
  rw [← transform_pole A N hNp ξ]
  simp only [Complex.ofReal_mul, mul_assoc]
  change ‖P - F‖ ≤ _
  rw [hpf]
  calc
    _ ≤ ‖P - M‖ + ‖M - F‖ := norm_add_le _ _
    _ ≤ 2 * Real.sqrt N * Real.log N +
        2 * (C * Real.sqrt N * Real.log (|2 * Real.pi * ξ| + 10) + 1) :=
      add_le_add (norm_prime_sub_vonMangoldt_le_log N hNp w hw) (hB N hN ξ)
    _ ≤ 2 * Real.sqrt N * L +
        2 * (C * Real.sqrt N * (K * L) + Real.sqrt N * L) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          hlogN (by positivity)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine add_le_add (mul_le_mul_of_nonneg_left
          hfreq (by positivity)) hbudget
    _ = _ := by ring

theorem smallPrimeFourierBound_of_rh (rh : RiemannHypothesis)
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (hs : Function.support A ⊆ Set.Ioo (3 / 5 : ℝ) (7 / 10))
    (h₀ : ∀ x, 0 ≤ A x) (h₁ : ∀ x, A x ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ ξ : ℝ,
      ‖(∑ p ∈ N.primesLE, ((Real.log p * A ((p : ℝ) / N) : ℝ) : ℂ) *
          (Real.fourierChar (-(Real.log ((p : ℝ) / N) * ξ)) : ℂ)) -
        𝓕 (fun v ↦ (↑((N : ℝ) * Real.exp v * A (Real.exp v)) : ℂ)) ξ‖ ≤
        C * Real.sqrt N * (Real.log (2 * N + |ξ|))^2 := by
  obtain ⟨C, hC, hb⟩ := halfPrimeFourierBound_of_rh rh A hA
    (hs.trans (Set.Ioo_subset_Ioo (by norm_num) (by norm_num))) h₀ h₁
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4 : ℕ)] with N hN hN' ξ
  have hL : 1 ≤ Real.log (2 * (N : ℝ) + |ξ|) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three, abs_nonneg ξ, show (4 : ℝ) ≤ N by exact_mod_cast hN']
  exact (hN ξ).trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))

end LegendreConjecture.Erdos385
