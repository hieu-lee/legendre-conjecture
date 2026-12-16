module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! # Fourier energy for smooth prime-product tests

The two prime weights and the short one-sided kernel are fixed before N
varies. The constants in the bound may depend on this choice.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Convolution ENNReal FourierTransform RealInnerProductSpace
  SchwartzMap Topology

namespace LegendreConjecture.Erdos385

/-- Fourier transform of a finite log-weighted prime measure, in Mathlib's
`exp(-2π i ξ v)` convention. -/
def primeLogFourier (P : Finset ℕ) (weight : ℝ → ℝ) (N : ℕ) (ξ : ℝ) : ℂ :=
  ∑ p ∈ P, ((Real.log p * weight ((p : ℝ) / N) : ℝ) : ℂ) *
    (Real.fourierChar (-(Real.log ((p : ℝ) / N) * ξ)) : ℂ)

/-- A Dirichlet-polynomial mean-value input for frequencies `log(q/N)` with
`q ≤ 4N`. For `T ≥ N`, the classical mean-value theorem bounds the integral
by a constant times `T` times the coefficient square sum. -/
def LogDirichletMeanValue : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ T : ℝ, (N : ℝ) ≤ T → ∀ a : ℕ → ℂ,
    (∫⁻ ξ in Icc (-T) T, ENNReal.ofReal
      (‖∑ q ∈ (4 * N).primesLE, a q *
        (Real.fourierChar (-(Real.log ((q : ℝ) / N) * ξ)) : ℂ)‖^2)) ≤
      ENNReal.ofReal (C * T * ∑ q ∈ (4 * N).primesLE, ‖a q‖^2)

structure ProductProfile where
  center : ℝ
  small : ContDiffBump center
  small_support : Function.support small ⊆ Ioo (1 / 2 : ℝ) 1
  large : ℝ → ℝ
  large_nonneg : ∀ {x : ℝ}, 0 ≤ large x
  large_le : ∀ {x : ℝ}, large x ≤ 1
  position : ℝ
  window : ContDiffBump position
  window_support : Function.support window ⊆ Icc (0 : ℝ) (1 / 100)

namespace ProductProfile

variable (φ : ProductProfile)

def primeProductTerm (N : ℕ) (u : ℝ) (p q : ℕ) : ℝ :=
  (Real.log p * φ.small ((p : ℝ) / N)) *
    (Real.log q * φ.large ((q : ℝ) / N)) *
    φ.window ((N : ℝ) * (u - Real.log ((p : ℝ) / N) - Real.log ((q : ℝ) / N)))

/-- The log-weighted prime-product convolution with the rescaled window. -/
def smoothedPrimeProducts (N : ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ N.primesLE, ∑ q ∈ (4 * N).primesLE,
    primeProductTerm φ N u p q

theorem primeProductTerm_le {N p q : ℕ} (u : ℝ) (hp : p ∈ N.primesLE)
    (hq : q ∈ (4 * N).primesLE) :
    primeProductTerm φ N u p q ≤ (Real.log (4 * (N : ℝ)))^2 := by
  obtain ⟨hpN, hpP⟩ := Nat.mem_primesLE.mp hp
  obtain ⟨hqN, hqP⟩ := Nat.mem_primesLE.mp hq
  have hlp := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hpP.one_lt.le)
  have hlq := Real.log_nonneg (show 1 ≤ (q : ℝ) by exact_mod_cast hqP.one_lt.le)
  have hp' : Real.log p ≤ Real.log (4 * (N : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hpP.pos) (by exact_mod_cast (show p ≤ 4 * N by omega))
  have hq' : Real.log q ≤ Real.log (4 * (N : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hqP.pos) (by exact_mod_cast hqN)
  have h₁ := mul_nonneg hlp (φ.small.nonneg (x := (p : ℝ) / N))
  have h₂ := mul_nonneg hlq (φ.large_nonneg (x := (q : ℝ) / N))
  rw [primeProductTerm, pow_two]
  refine (mul_le_of_le_one_right (mul_nonneg h₁ h₂) φ.window.le_one).trans ?_
  exact mul_le_mul ((mul_le_of_le_one_right hlp φ.small.le_one).trans hp')
    ((mul_le_of_le_one_right hlq φ.large_le).trans hq') h₂ (hlp.trans hp')

/-- The contribution of each smaller prime is at most one log product
when the larger prime is uniquely determined by the endpoint. -/
theorem products_le_count {N n : ℕ} {u : ℝ} (S : Finset ℕ)
    (hs : ∀ p ∈ N.primesLE, ∀ q ∈ (4 * N).primesLE,
      φ.primeProductTerm N u p q ≠ 0 → p ∈ S ∧ n / p = q) :
    φ.smoothedPrimeProducts N u ≤ (S.card : ℝ) * (Real.log (4 * (N : ℝ)))^2 := by
  let A := N.primesLE.filter fun p => p ∈ S
  have hcard : A.card ≤ S.card := Finset.card_le_card (fun _ hp => (Finset.mem_filter.mp hp).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _))
  let Q := (4 * N).primesLE
  let f := φ.primeProductTerm N u
  change (∑ p ∈ N.primesLE, ∑ q ∈ Q, f p q) ≤ _
  rw [← Finset.sum_subset (show A ⊆ N.primesLE from Finset.filter_subset _ _)
    (fun p hp hm => Finset.sum_eq_zero fun q hq => Classical.byContradiction fun h =>
      hm (Finset.mem_filter.mpr ⟨hp, (hs p hp q hq h).1⟩))]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).1
  by_cases hq : n / p ∈ Q
  · rw [Finset.sum_eq_single_of_mem _ hq (fun q hq' hne =>
      Classical.byContradiction fun h => hne (hs p hp' q hq' h).2.symm)]
    exact primeProductTerm_le φ u hp' hq
  · rw [Finset.sum_eq_zero (fun q hq' =>
      Classical.byContradiction fun h => hq ((hs p hp' q hq' h).2.symm ▸ hq'))]
    exact sq_nonneg _

/-- The convolution with the first prime measure replaced by `N exp(v) A(exp(v)) dv`.
The integration variable here is `r = N (u - log(q/N) - v)`. -/
def smoothedPrimeMain (N : ℕ) (u : ℝ) : ℝ :=
  ∑ q ∈ (4 * N).primesLE,
    (Real.log q * φ.large ((q : ℝ) / N)) *
      ∫ r in Icc (0 : ℝ) (1 / 100),
        Real.exp (u - Real.log ((q : ℝ) / N) - r / N) *
          φ.small (Real.exp (u - Real.log ((q : ℝ) / N) - r / N)) *
          φ.window r

/-- The global square integral of the difference of the two smoothed convolutions. -/
def primeProductEnergy (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, ENNReal.ofReal ((smoothedPrimeProducts φ N u - smoothedPrimeMain φ N u)^2)

/-- The analytic estimate (2) of the localization argument. -/
def PrimeProductEnergyBound (m : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    primeProductEnergy φ N ≤ ENNReal.ofReal (K * N * (1 + Real.log N)^m)

/-- Density replacing the smaller-prime measure in the pole term. -/
def smallPrimeDensity (N : ℕ) (v : ℝ) : ℂ :=
  ↑((N : ℝ) * Real.exp v * φ.small (Real.exp v))

/-- The Fourier error of the smaller-prime factor. -/
def smallPrimeFourierError (N : ℕ) (ξ : ℝ) : ℂ :=
  primeLogFourier N.primesLE φ.small N ξ - 𝓕 (smallPrimeDensity φ N) ξ

/-- The Fourier transform of the larger-prime factor. -/
def largePrimeFourier (N : ℕ) (ξ : ℝ) : ℂ :=
  primeLogFourier (4 * N).primesLE φ.large N ξ

/-- The smaller-prime estimate obtained from the positive-axis explicit formula
under RH. See `halfPrimeFourierBound_of_rh` for the general smooth-cutoff theorem. -/
def SmallPrimeFourierBound (e : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ ξ : ℝ,
    ‖smallPrimeFourierError φ N ξ‖ ≤ C * Real.sqrt N * (Real.log (2 * N + |ξ|))^e

/-- The Dirichlet-polynomial mean value theorem for the larger factor, with
the coefficient square sum bounded using Chebyshev’s upper bound for `θ`. -/
def LargePrimeMeanValueBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, (N : ℝ) ≤ T →
    (∫⁻ ξ in Icc (-T) T, ENNReal.ofReal (‖largePrimeFourier φ N ξ‖^2)) ≤
      ENNReal.ofReal (C * T * N * (1 + Real.log N))

private theorem largePrime_coefficientSquares {N : ℕ} (hN : 0 < N) :
    (∑ q ∈ (4 * N).primesLE, ‖((Real.log q * φ.large ((q : ℝ) / N) : ℝ) : ℂ)‖^2) ≤
      (4 * Real.log 4 * (1 + Real.log 4)) * N * (1 + Real.log N) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN₁
  have hl4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have htheta := Chebyshev.theta_le_log4_mul_x (x := ((4 * N : ℕ) : ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at htheta
  push_cast at htheta
  have hln : Real.log (4 * (N : ℝ)) ≤ (1 + Real.log 4) * (1 + Real.log N) := by
    rw [Real.log_mul (by norm_num) hNp.ne']
    nlinarith [mul_nonneg hl4 hlogN]
  let D := (1 + Real.log 4) * (1 + Real.log (N : ℝ))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ ∑ q ∈ (4 * N).primesLE, Real.log (q : ℝ) * D := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hq, hp⟩ := Nat.mem_primesLE.mp hq
      have hp0 : 0 < (q : ℝ) := by exact_mod_cast hp.pos
      have hlog0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      have hlogD : Real.log (q : ℝ) ≤ D :=
        (Real.log_le_log hp0 (by exact_mod_cast hq)).trans hln
      have hnonneg : 0 ≤ Real.log (q : ℝ) * φ.large ((q : ℝ) / N) :=
        mul_nonneg hlog0 φ.large_nonneg
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      have hcut : Real.log (q : ℝ) * φ.large ((q : ℝ) / N) ≤ Real.log q :=
        mul_le_of_le_one_right hlog0 φ.large_le
      exact (pow_le_pow_left₀ hnonneg hcut 2).trans
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hlogD hlog0)
    _ = (∑ q ∈ (4 * N).primesLE, Real.log (q : ℝ)) * D := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right htheta hD).trans_eq ?_
      dsimp [D]
      ring

theorem largePrimeMeanValueBound_of_dirichlet (hMV : LogDirichletMeanValue) :
    LargePrimeMeanValueBound φ := by
  obtain ⟨C, hC, hMV⟩ := hMV
  have hl4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨C * (4 * Real.log 4 * (1 + Real.log 4)), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  intro T hT
  have hCT : 0 ≤ C * T := mul_nonneg hC.le ((Nat.cast_nonneg N).trans hT)
  refine (hMV N hN T hT fun q ↦ ↑(Real.log q * φ.large ((q : ℝ) / N))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ C * T * ((4 * Real.log 4 * (1 + Real.log 4)) * N * (1 + Real.log N)) :=
      mul_le_mul_of_nonneg_left (largePrime_coefficientSquares φ hN) hCT
    _ = _ := by ring

/-- Fourier transform of the unscaled window. -/
def windowFourier (ξ : ℝ) : ℂ :=
  𝓕 (fun r : ℝ ↦ (φ.window r : ℂ)) ξ

private theorem windowFourier_decay : ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ,
    ‖windowFourier φ ξ‖ ≤ C / (1 + |ξ|)^5 := by
  let w : ℝ → ℂ := fun r ↦ (φ.window r : ℂ)
  have hw : HasCompactSupport w := φ.window.hasCompactSupport.comp_left
    Complex.ofReal_zero
  have hw' : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp φ.window.contDiff
  let F := 𝓕 (hw.toSchwartzMap hw')
  let C : ℝ := 2^5 * (Finset.Iic (5, 0)).sup (fun m ↦
    SchwartzMap.seminorm ℝ m.1 m.2) F
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have hh := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0))
    (k := 5) (n := 0) le_rfl le_rfl F ξ
  rw [mul_comm]
  have hF : F ξ = windowFourier φ ξ := rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hF] at hh
  exact (show _ ≤ C from hh).trans (le_max_right _ _)

private def frequencyBand (N : ℕ) (k : ℕ) : Set ℝ :=
  {ξ : ℝ | (k : ℝ) ≤ |ξ| / N ∧ |ξ| / N < (k : ℝ) + 1}

private theorem iUnion_frequencyBand (N : ℕ) : (⋃ k, frequencyBand N k) = univ := by
  refine eq_univ_of_forall fun ξ ↦ ?_
  exact mem_iUnion.mpr ⟨⌊|ξ| / (N : ℝ)⌋₊,
    Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

/-- Squared Fourier density of the smoothed difference, including window rescaling. -/
def primeProductFourierEnergyDensity (N : ℕ) (ξ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖smallPrimeFourierError φ N ξ‖^2 * ‖windowFourier φ (ξ / N)‖^2 / (N : ℝ)^2) *
    ENNReal.ofReal (‖largePrimeFourier φ N ξ‖^2)

private theorem smallPrimeDensity_compact (N : ℕ) : HasCompactSupport (smallPrimeDensity φ N) := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨Icc (Real.log (1 / 2)) 0, isCompact_Icc, fun v hv ↦ ?_⟩
  have hz : φ.small (Real.exp v) = 0 := by
    by_contra h
    obtain ⟨h₁, h₂⟩ := φ.small_support h
    apply hv
    exact ⟨(Real.log_le_iff_le_exp (by norm_num)).mpr h₁.le,
      Real.exp_le_exp.mp (by rw [Real.exp_zero]; exact h₂.le)⟩
  simp [smallPrimeDensity, hz]

private def densitySchwartz (N : ℕ) : 𝓢(ℝ, ℂ) :=
  (smallPrimeDensity_compact φ N).toSchwartzMap (by
    apply Complex.ofRealCLM.contDiff.comp
    exact (contDiff_const.mul Real.contDiff_exp).mul
      (φ.small.contDiff.comp Real.contDiff_exp))

private def scaledWindowSchwartz (N : ℕ) (hN : 0 < N) : 𝓢(ℝ, ℂ) :=
  let w : ℝ → ℂ := fun v ↦ ↑(φ.window ((N : ℝ) * v))
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hw : HasCompactSupport w :=
    (φ.window.hasCompactSupport.comp_left Complex.ofReal_zero).comp_homeomorph
      (Homeomorph.mulLeft₀ (N : ℝ) hNp.ne')
  hw.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (φ.window.contDiff.comp (by fun_prop)))

private theorem fourier_scaledWindow {N : ℕ} (hN : 0 < N) (ξ : ℝ) :
    𝓕 (scaledWindowSchwartz φ N hN) ξ = (((N : ℝ)⁻¹ : ℝ) : ℂ) * windowFourier φ (ξ / N) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  let f : ℝ → ℂ := fun r ↦ Real.fourierChar (-(r * (ξ / N))) • (φ.window r : ℂ)
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, windowFourier, Real.fourier_real_eq]
  change (∫ v : ℝ, Real.fourierChar (-(v * ξ)) • (φ.window ((N : ℝ) * v) : ℂ)) =
    (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∫ r : ℝ, f r
  have heq (v : ℝ) : -((N : ℝ) * v * (ξ / N)) = -(v * ξ) := by
    field_simp [hNp.ne']
  simpa only [f, heq, abs_of_pos (inv_pos.mpr hNp), Complex.real_smul] using
    (Measure.integral_comp_mul_left f (N : ℝ))

private def shiftedPrimeSum (P : Finset ℕ) (weight : ℝ → ℝ) (N : ℕ)
    (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  ∑ p ∈ P, ((Real.log p * weight ((p : ℝ) / N) : ℝ) : ℂ) •
    f.compSubConstCLM ℂ (Real.log ((p : ℝ) / N))

private theorem shiftedPrimeSum_apply (P : Finset ℕ) (weight : ℝ → ℝ) (N : ℕ)
    (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    shiftedPrimeSum P weight N f x =
      ∑ p ∈ P, ((Real.log p * weight ((p : ℝ) / N) : ℝ) : ℂ) *
        f (x - Real.log ((p : ℝ) / N)) := by
  simp [shiftedPrimeSum, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]

private theorem fourier_shifted (f : 𝓢(ℝ, ℂ)) (a ξ : ℝ) :
    𝓕 (f.compSubConstCLM ℂ a) ξ = (Real.fourierChar (-(a * ξ)) : ℂ) * 𝓕 f ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℝ) (f : ℝ → ℂ) (-a)) ξ
  change 𝓕 (fun x : ℝ ↦ f (x + -a)) ξ =
    Real.fourierChar (innerₗ ℝ (-a) ξ) • 𝓕 (f : ℝ → ℂ) ξ at h
  have hp : innerₗ ℝ (-a) ξ = -(a * ξ) := by
    rw [innerₗ_apply_apply, Real.inner_apply]
    ring
  rw [hp] at h
  simp only [SchwartzMap.fourier_coe]
  change 𝓕 (fun x : ℝ ↦ f (x - a)) ξ =
    (Real.fourierChar (-(a * ξ)) : ℂ) * 𝓕 (f : ℝ → ℂ) ξ
  simpa only [sub_eq_add_neg, Circle.smul_def, smul_eq_mul] using h

private theorem fourier_shiftedPrimeSum (P : Finset ℕ) (weight : ℝ → ℝ) (N : ℕ)
    (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (shiftedPrimeSum P weight N f) ξ = primeLogFourier P weight N ξ * 𝓕 f ξ := by
  simp [shiftedPrimeSum, FourierTransform.fourier_sum, _root_.sum_apply, primeLogFourier,
    Finset.sum_mul, FourierTransform.fourier_smul, _root_.smul_apply, fourier_shifted,
    smul_eq_mul, mul_assoc]

private def densityConvolution (N : ℕ) (hN : 0 < N) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
    (scaledWindowSchwartz φ N hN) (densitySchwartz φ N)

private theorem densityConvolution_apply {N : ℕ} (hN : 0 < N) (u : ℝ) :
    densityConvolution φ N hN u = ↑(∫ r in Icc (0 : ℝ) (1 / 100),
      Real.exp (u - r / N) * φ.small (Real.exp (u - r / N)) * φ.window r) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  let f : ℝ → ℝ := fun r ↦ Real.exp (u - r / N) *
    φ.small (Real.exp (u - r / N)) * φ.window r
  have hset : (∫ r in Icc (0 : ℝ) (1 / 100), f r) = ∫ r, f r := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_
    have hz : φ.window r = 0 := by
      by_contra hh
      exact hr (φ.window_support hh)
    simp [f, hz]
  rw [densityConvolution, SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
  change (∫ v : ℝ, (φ.window ((N : ℝ) * v) : ℂ) * smallPrimeDensity φ N (u - v)) =
    (↑(∫ r in Icc (0 : ℝ) (1 / 100), f r) : ℂ)
  rw [hset]
  have hc : (↑(∫ r : ℝ, f r) : ℂ) = ∫ r : ℝ, (f r : ℂ) := integral_ofReal.symm
  rw [hc]
  calc
    _ = (N : ℂ) * (∫ v : ℝ, (f ((N : ℝ) * v) : ℂ)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with v
      have hv : (N : ℝ) * v / N = v := by field_simp
      simp only [smallPrimeDensity, f, hv, Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun r ↦ (f r : ℂ)), abs_of_pos (inv_pos.mpr hNp),
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast hNp.ne' : (N : ℂ) ≠ 0), one_mul]

private def productDeficitSchwartz (N : ℕ) (hN : 0 < N) : 𝓢(ℝ, ℂ) :=
  shiftedPrimeSum (4 * N).primesLE φ.large N
    (shiftedPrimeSum N.primesLE φ.small N (scaledWindowSchwartz φ N hN) -
      densityConvolution φ N hN)

private theorem productDeficitSchwartz_apply {N : ℕ} (hN : 0 < N) (u : ℝ) :
    productDeficitSchwartz φ N hN u = ↑(smoothedPrimeProducts φ N u - smoothedPrimeMain φ N u) := by
  rw [Complex.ofReal_sub]
  unfold productDeficitSchwartz smoothedPrimeProducts primeProductTerm smoothedPrimeMain
  simp only [shiftedPrimeSum_apply, _root_.sub_apply, densityConvolution_apply,
    mul_sub, Finset.sum_sub_distrib, Complex.ofReal_sum, Complex.ofReal_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  change _ * (_ * (φ.window ((N : ℝ) *
    (u - Real.log ((p : ℝ) / N) - Real.log ((q : ℝ) / N))) : ℂ)) = _
  rw [show (N : ℝ) * (u - Real.log ((p : ℝ) / N) - Real.log ((q : ℝ) / N)) =
    (N : ℝ) * u - N * Real.log ((q : ℝ) / N) - N * Real.log ((p : ℝ) / N) by ring]
  ring

private theorem fourier_productDeficitSchwartz {N : ℕ} (hN : 0 < N) (ξ : ℝ) :
    𝓕 (productDeficitSchwartz φ N hN) ξ =
      smallPrimeFourierError φ N ξ * (((N : ℝ)⁻¹ : ℝ) : ℂ) * windowFourier φ (ξ / N) *
        largePrimeFourier φ N ξ := by
  simp only [productDeficitSchwartz, fourier_shiftedPrimeSum, FourierTransform.fourier_sub,
    _root_.sub_apply, densityConvolution, SchwartzMap.fourier_convolution_apply,
    Real.fourier_mul_convolution_eq (scaledWindowSchwartz φ N hN).integrable
      (densitySchwartz φ N).integrable,
    ← SchwartzMap.fourier_coe, fourier_scaledWindow, smallPrimeFourierError, largePrimeFourier]
  change _ = (primeLogFourier N.primesLE φ.small N ξ -
    𝓕 (densitySchwartz φ N) ξ) * (((N : ℝ)⁻¹ : ℝ) : ℂ) * windowFourier φ (ξ / N) *
      largePrimeFourier φ N ξ
  unfold largePrimeFourier
  ring

/-- Plancherel for the smoothed prime products, including the window rescaling. -/
theorem primeProductPlancherel {N : ℕ} (hN : 0 < N) :
    primeProductEnergy φ N = ∫⁻ ξ : ℝ, primeProductFourierEnergyDensity φ N ξ := by
  let f := productDeficitSchwartz φ N hN
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hspace (u : ℝ) : ‖f u‖^2 = (smoothedPrimeProducts φ N u - smoothedPrimeMain φ N u)^2 := by
    rw [show f u = ↑(smoothedPrimeProducts φ N u - smoothedPrimeMain φ N u) from
      productDeficitSchwartz_apply φ hN u, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hfreq (ξ : ℝ) : ENNReal.ofReal (‖𝓕 f ξ‖^2) = primeProductFourierEnergyDensity φ N ξ := by
    have hz : ‖(((N : ℝ)⁻¹ : ℝ) : ℂ)‖ = (N : ℝ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp)]
    simp only [f, fourier_productDeficitSchwartz, norm_mul, hz, primeProductFourierEnergyDensity,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖smallPrimeFourierError φ N ξ‖^2 *
        ‖windowFourier φ (ξ / N)‖^2 / (N : ℝ)^2)]
    congr 1
    field_simp
  calc
    primeProductEnergy φ N = ∫⁻ u, ENNReal.ofReal (‖f u‖^2) := by simp [primeProductEnergy, hspace]
    _ = ENNReal.ofReal (∫ u, ‖f u‖^2) :=
      (ofReal_integral_eq_lintegral_ofReal ((f.memLp (2 : ℝ≥0∞)).integrable_norm_pow (by decide))
        (ae_of_all _ fun _ ↦ by positivity)).symm
    _ = ENNReal.ofReal (∫ ξ, ‖𝓕 f ξ‖^2) := by rw [SchwartzMap.integral_norm_sq_fourier]
    _ = ∫⁻ ξ, primeProductFourierEnergyDensity φ N ξ := by
      have hi := ((𝓕 f).memLp (2 : ℝ≥0∞)).integrable_norm_pow (p := 2) (by decide)
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ by positivity)]
      simp only [hfreq]

private theorem frequencyBand_bound {e : ℕ} (he : e ≤ 2)
    {N : ℕ} (hN : 0 < N) {A B W : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hW : 0 < W)
    (hsmall : ∀ ξ : ℝ,
      ‖smallPrimeFourierError φ N ξ‖ ≤ A * Real.sqrt N * (Real.log (2 * N + |ξ|))^e)
    (hlarge : ∀ T : ℝ, (N : ℝ) ≤ T →
      (∫⁻ ξ in Icc (-T) T, ENNReal.ofReal (‖largePrimeFourier φ N ξ‖^2)) ≤
        ENNReal.ofReal (B * T * N * (1 + Real.log N)))
    (hwindow : ∀ ξ : ℝ, ‖windowFourier φ ξ‖ ≤ W / (1 + |ξ|)^5) (k : ℕ) :
    (∫⁻ ξ in frequencyBand N k, primeProductFourierEnergyDensity φ N ξ) ≤
      ENNReal.ofReal (81 * A^2 * W^2 * B * N * (1 + Real.log N)^(2 * e + 1) /
        ((k : ℝ) + 1)^5) := by
  let j := (k : ℝ) + 1
  let L := 1 + Real.log N
  have hj : 1 ≤ j := by dsimp [j]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hjp : 0 < j := zero_lt_one.trans_le hj
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN₁]
  have hT : (N : ℝ) ≤ j * N := le_mul_of_one_le_left hNp.le hj
  have hcontain : frequencyBand N k ⊆ Icc (-(j * N)) (j * N) := by
    intro ξ hξ
    have hξ' : (k : ℝ) ≤ |ξ| / N ∧ |ξ| / N < j := hξ
    exact abs_le.mp ((div_lt_iff₀ hNp).mp hξ'.2).le
  let D : ℝ := 81 * A^2 * W^2 * (L^e)^2 / ((N : ℝ) * j^6)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ ∫⁻ ξ in Icc (-(j * N)) (j * N),
        ENNReal.ofReal D * ENNReal.ofReal (‖largePrimeFourier φ N ξ‖^2) := by
      refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hcontain)
      have hm : Measurable (fun ξ : ℝ ↦ |ξ| / (N : ℝ)) := by fun_prop
      rw [ae_restrict_iff' (show MeasurableSet (frequencyBand N k) from
        (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const))]
      filter_upwards with ξ hξ
      change (k : ℝ) ≤ |ξ| / N ∧ |ξ| / N < j at hξ
      have hξT := (div_lt_iff₀ hNp).mp hξ.2
      have hlog₀ : 0 ≤ Real.log (2 * (N : ℝ) + |ξ|) := Real.log_nonneg (by linarith [abs_nonneg ξ])
      have hlog : Real.log (2 * (N : ℝ) + |ξ|) ≤ 3 * j * L := by
        calc
          _ ≤ Real.log ((j + 2) * N) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log (j + 2) + Real.log N :=
            Real.log_mul (by positivity) hNp.ne'
          _ ≤ _ := by
            have hlogj := Real.log_le_sub_one_of_pos (show 0 < j + 2 by positivity)
            have hprod := mul_nonneg (show 0 ≤ j - 1 by linarith) (Real.log_nonneg hN₁)
            dsimp [L]
            nlinarith
      have hs : ‖smallPrimeFourierError φ N ξ‖ ≤ A * Real.sqrt N * ((3 * j)^2 * L^e) := by
        refine (hsmall ξ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine (pow_le_pow_left₀ hlog₀ hlog e).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) he) (by positivity)
      have hw : ‖windowFourier φ (ξ / N)‖ ≤ W / j^5 := by
        refine (hwindow _).trans ?_
        rw [abs_div, abs_of_pos hNp]
        exact div_le_div_of_nonneg_left hW.le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by dsimp [j]; linarith [hξ.1]) 5)
      apply mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      calc
        _ ≤ (A * Real.sqrt N * ((3 * j)^2 * L^e))^2 * (W / j^5)^2 / (N : ℝ)^2 := by
          gcongr
        _ = D := by
          dsimp [D]
          simp only [mul_pow, Real.sq_sqrt hNp.le]
          field_simp
          ring
    _ = ENNReal.ofReal D * ∫⁻ ξ in Icc (-(j * N)) (j * N),
        ENNReal.ofReal (‖largePrimeFourier φ N ξ‖^2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal (B * (j * N) * N * L) :=
      mul_le_mul_right (hlarge _ hT) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hD]
      congr 1
      change _ = 81 * A^2 * W^2 * B * N * L^(2 * e + 1) / j^5
      rw [pow_succ L, pow_mul' L]
      dsimp [D]
      field_simp

/-- Squaring the pointwise estimate costs twice its log exponent.
Chebyshev's estimate for the mean square adds one. -/
theorem primeProductEnergyBound_of_fourier {e : ℕ} (he : e ≤ 2)
    (hA : SmallPrimeFourierBound φ e) (hB : LargePrimeMeanValueBound φ) :
    PrimeProductEnergyBound φ (2 * e + 1) := by
  obtain ⟨A, hApos, hA⟩ := hA
  obtain ⟨B, hBpos, hB⟩ := hB
  obtain ⟨W, hWpos, hW⟩ := windowFourier_decay φ
  let w : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)^5
  have hsum : Summable w := by
    have hh := (Real.summable_one_div_nat_pow (p := 5)).mpr (by decide)
    simpa [w, Nat.cast_add] using (summable_nat_add_iff 1).2 hh
  let M : ℝ≥0∞ := ∑' k, ENNReal.ofReal (w k)
  have hM : M ≠ ⊤ := hsum.tsum_ofReal_ne_top
  let C : ℝ := 81 * A^2 * W^2 * B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C * (1 + M.toReal), by positivity, ?_⟩
  filter_upwards [hA, hB, eventually_gt_atTop (0 : ℕ)] with N ha hb hN
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 0 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN₁]
  let E : ℝ := C * N * (1 + Real.log N)^(2 * e + 1)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  rw [primeProductPlancherel φ hN, ← Measure.restrict_univ (μ := volume), ← iUnion_frequencyBand N]
  calc
    _ ≤ ∑' k, ∫⁻ ξ in frequencyBand N k, primeProductFourierEnergyDensity φ N ξ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k, ENNReal.ofReal E * ENNReal.ofReal (w k) := by
      apply tsum_le_tsum
      intro k
      change _ ≤ ENNReal.ofReal E * ENNReal.ofReal (w k)
      rw [← ENNReal.ofReal_mul hE]
      refine (frequencyBand_bound φ he hN hApos hBpos hWpos ha hb hW k).trans_eq ?_
      congr 1
      dsimp [E, w, C]
      ring
    _ = ENNReal.ofReal (E * M.toReal) := by
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hE, ENNReal.ofReal_toReal hM]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      refine (mul_le_mul_of_nonneg_left (show M.toReal ≤ 1 + M.toReal by linarith) hE).trans_eq ?_
      dsimp [E]
      ring)

end ProductProfile

end LegendreConjecture.Erdos385
