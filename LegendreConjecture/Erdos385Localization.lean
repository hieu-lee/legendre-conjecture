module

public import LegendreConjecture.Erdos385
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

/-! # Log-coordinate localization for Erdős 385

The first prime has size between `0.6 N` and `0.7 N`, where `N = X.sqrt`.
The coordinate is `log(t/N²)`, so the two prime coordinates add exactly.
An exceptional endpoint forces a full log interval with zero smoothed prime-product sum.
The main term and the square-integral budget then bound the number of separated endpoints.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Convolution ENNReal FourierTransform RealInnerProductSpace
  SchwartzMap Topology

namespace LegendreConjecture.Erdos385

/-- The relative cutoff for the smaller prime. -/
def smallPrimeCutoff : ContDiffBump (13 / 20 : ℝ) :=
  ⟨3 / 100, 1 / 20, by norm_num, by norm_num⟩

/-- The relative cutoff for the larger prime. -/
def largePrimeCutoff : ContDiffBump (12 / 5 : ℝ) :=
  ⟨11 / 10, 7 / 5, by norm_num, by norm_num⟩

/-- The one-sided smoothing kernel, supported between `0` and `1/100`. -/
def logWindowCutoff : ContDiffBump (1 / 200 : ℝ) :=
  ⟨1 / 1000, 1 / 200, by norm_num, by norm_num⟩

private theorem mem_bump_ball {c x : ℝ} {f : ContDiffBump c} (hx : f x ≠ 0) :
    |x - c| < f.rOut := by
  have hm : x ∈ Function.support f := hx
  rwa [f.support_eq, Metric.mem_ball, Real.dist_eq] at hm

private theorem bump_one_of_abs_le {c x : ℝ} (f : ContDiffBump c)
    (hx : |x - c| ≤ f.rIn) : f x = 1 :=
  f.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hx)

/-- The log-weighted prime-product convolution with the rescaled window. -/
def smoothedPrimeProducts (N : ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ N.primesLE, ∑ q ∈ (4 * N).primesLE,
    (Real.log p * smallPrimeCutoff ((p : ℝ) / N)) *
      (Real.log q * largePrimeCutoff ((q : ℝ) / N)) *
      logWindowCutoff ((N : ℝ) * (u - Real.log ((p : ℝ) / N) - Real.log ((q : ℝ) / N)))

/-- The convolution with the first prime measure replaced by `N exp(v) A(exp(v)) dv`.
The integration variable here is `r = N (u - log(q/N) - v)`. -/
def smoothedPrimeMain (N : ℕ) (u : ℝ) : ℝ :=
  ∑ q ∈ (4 * N).primesLE,
    (Real.log q * largePrimeCutoff ((q : ℝ) / N)) *
      ∫ r in Icc (0 : ℝ) (1 / 100),
        Real.exp (u - Real.log ((q : ℝ) / N) - r / N) *
          smallPrimeCutoff (Real.exp (u - Real.log ((q : ℝ) / N) - r / N)) *
          logWindowCutoff r

/-- A fixed-length log interval terminating at the endpoint. -/
def exceptionLogInterval (X n : ℕ) : Set ℝ :=
  let v := Real.log ((n : ℝ) / (X.sqrt : ℝ)^2)
  Ioc (v - 1 / (400 * (X.sqrt : ℝ))) v

private theorem endpoint_bounds {X n : ℕ} (hN : 3 ≤ X.sqrt) (hn : n ∈ Finset.Icc X (2 * X)) :
    0 < (X.sqrt : ℝ) ∧ 0 < (X : ℝ) ∧ (X : ℝ) ≤ n ∧ (n : ℝ) ≤ 4 * (X.sqrt : ℝ)^2 := by
  have hn' := Finset.mem_Icc.mp hn
  have hsq : (X.sqrt : ℝ)^2 ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le' X
  have hlt : (X : ℝ) < ((X.sqrt : ℝ) + 1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' X
  have hN' : 3 ≤ (X.sqrt : ℝ) := by exact_mod_cast hN
  have hn₁ : (X : ℝ) ≤ n := by exact_mod_cast hn'.1
  have hn₂ : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn'.2
  have hmul := mul_nonneg (show 0 ≤ (X.sqrt : ℝ) - 3 by linarith)
    (show 0 ≤ (X.sqrt : ℝ) + 1 by positivity)
  exact ⟨by linarith, by nlinarith, hn₁, by nlinarith⟩

/-- The smoothed sum is identically zero on each exceptional endpoint's log interval,
uniformly over margins up to a quarter of `X.sqrt`. -/
theorem smoothedPrimeProducts_eq_zero_of_exception {X n h : ℕ} (hN : 3 ≤ X.sqrt)
    (hh : 4 * h ≤ X.sqrt) (hn : n ∈ dyadicExceptions X h)
    {u : ℝ} (hu : u ∈ exceptionLogInterval X n) :
    smoothedPrimeProducts X.sqrt u = 0 := by
  obtain ⟨hnI, hnF⟩ := Finset.mem_filter.mp hn
  obtain ⟨hNpos, hXpos, hXn, hnupper⟩ := endpoint_bounds hN hnI
  let N : ℝ := X.sqrt
  change 0 < N at hNpos
  change (n : ℝ) ≤ 4 * N ^ 2 at hnupper
  have hhn : 4 * (h : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hh
  have hnpos : 0 < (n : ℝ) := hXpos.trans_le hXn
  have hu' : Real.log ((n : ℝ) / (X.sqrt : ℝ)^2) - 1 / (400 * N) < u ∧
      u ≤ Real.log ((n : ℝ) / (X.sqrt : ℝ)^2) := hu
  unfold smoothedPrimeProducts
  apply Finset.sum_eq_zero
  intro p hp
  apply Finset.sum_eq_zero
  intro q hq
  by_contra hne
  obtain ⟨_, hpP⟩ := Nat.mem_primesLE.mp hp
  obtain ⟨_, hqP⟩ := Nat.mem_primesLE.mp hq
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpP.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hqP.pos
  have hA : smallPrimeCutoff ((p : ℝ) / N) ≠ 0 := by
    intro hz
    exact hne (by simp [show smallPrimeCutoff ((p : ℝ) / X.sqrt) = 0 from hz])
  have hB : largePrimeCutoff ((q : ℝ) / N) ≠ 0 := by
    intro hz
    exact hne (by simp [show largePrimeCutoff ((q : ℝ) / X.sqrt) = 0 from hz])
  have hW : logWindowCutoff (N * (u - Real.log ((p : ℝ) / N) -
      Real.log ((q : ℝ) / N))) ≠ 0 := by
    intro hz
    change logWindowCutoff ((X.sqrt : ℝ) * (u - Real.log ((p : ℝ) / X.sqrt) -
      Real.log ((q : ℝ) / X.sqrt))) = 0 at hz
    exact hne (by rw [hz, mul_zero])
  have hpR := abs_lt.mp (mem_bump_ball hA)
  have hqR := abs_lt.mp (mem_bump_ball hB)
  have hwR := abs_lt.mp (mem_bump_ball hW)
  change -(1 / 20 : ℝ) < (p : ℝ) / N - 13 / 20 ∧
    (p : ℝ) / N - 13 / 20 < 1 / 20 at hpR
  change -(7 / 5 : ℝ) < (q : ℝ) / N - 12 / 5 ∧
    (q : ℝ) / N - 12 / 5 < 7 / 5 at hqR
  have hpl : 3 / 5 * N < (p : ℝ) := (lt_div_iff₀ hNpos).mp (by linarith)
  have hpu : (p : ℝ) < 7 / 10 * N := (div_lt_iff₀ hNpos).mp (by linarith)
  have hql : N < (q : ℝ) := by simpa using (lt_div_iff₀ hNpos).mp (by linarith :
    (1 : ℝ) < (q : ℝ) / N)
  have hpq : p ≤ q := by exact_mod_cast (show (p : ℝ) ≤ q by linarith)
  let v := Real.log ((p : ℝ) / N) + Real.log ((q : ℝ) / N)
  change -(1 / 200 : ℝ) < N * (u - Real.log ((p : ℝ) / N) -
    Real.log ((q : ℝ) / N)) - 1 / 200 ∧ N * (u - Real.log ((p : ℝ) / N) -
    Real.log ((q : ℝ) / N)) - 1 / 200 < 1 / 200 at hwR
  have hvlo : u - 1 / (100 * N) < v := by
    have hw : (u - v) * (100 * N) < 1 := by dsimp [v]; linarith
    linarith [(lt_div_iff₀ (show 0 < 100 * N by positivity)).mpr hw]
  have hvhi : v < u := by
    have hw : 0 < N * (u - v) := by dsimp [v]; linarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hNpos).mp hw)
  have hv : v = Real.log ((p : ℝ) * q / N^2) := by
    dsimp [v]
    rw [← Real.log_mul (ne_of_gt (div_pos hp0 hNpos)) (ne_of_gt (div_pos hq0 hNpos))]
    congr 1
    field_simp [hNpos.ne']
  have hlog : Real.log ((n : ℝ) / (X.sqrt : ℝ)^2) - 1 / (80 * N) < v := by
    have hrat : 1 / (400 * N) + 1 / (100 * N) = 1 / (80 * N) := by
      field_simp [hNpos.ne']
      ring
    linarith [hu'.1]
  have heqN : 0 < N^2 := by positivity
  have hnrat : 0 < (n : ℝ) / N^2 := div_pos hnpos heqN
  have hpqrat : 0 < (p : ℝ) * q / N^2 := div_pos (mul_pos hp0 hq0) heqN
  change Real.log ((n : ℝ) / N^2) - 1 / (80 * N) < v at hlog
  have hm_lt : (p : ℝ) * q < n := by
    have hvn : v < Real.log ((n : ℝ) / N^2) := hvhi.trans_le hu'.2
    rw [hv] at hvn
    exact (div_lt_div_iff_of_pos_right heqN).mp ((Real.log_lt_log_iff hpqrat hnrat).mp hvn)
  have hm_gt : (n : ℝ) * Real.exp (-(1 / (80 * N))) < (p : ℝ) * q := by
    have hexp := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_sub, hv, Real.exp_log hnrat, Real.exp_log hpqrat] at hexp
    rw [Real.exp_neg]
    apply (div_lt_div_iff_of_pos_right heqN).mp
    convert hexp using 1
    ring
  have hdiff : (n : ℝ) - (p : ℝ) * q < N / 20 := by
    have h_exp := Real.add_one_le_exp (-(1 / (80 * N)))
    have hg := mul_le_mul_of_nonneg_left h_exp hnpos.le
    have ht := mul_le_mul_of_nonneg_left hnupper (show 0 ≤ 1 / (80 * N) by positivity)
    have hteq : 1 / (80 * N) * (4 * N^2) = N / 20 := by field_simp; ring
    rw [hteq] at ht
    nlinarith
  have hm_nat : p * q < n := by exact_mod_cast hm_lt
  have hr_nat : n + h < p * q + p := by
    exact_mod_cast (show (n : ℝ) + h < (p : ℝ) * q + p by linarith)
  exact (not_lt_of_ge hnF) (gain_of_semiprime hpP hqP hpq hm_nat hr_nat)

/-- The spacing requirement in natural coordinates makes the log intervals disjoint. -/
theorem disjoint_exceptionLogInterval {X m n : ℕ} (hN : 3 ≤ X.sqrt)
    (hm : m ∈ Finset.Icc X (2 * X)) (hn : n ∈ Finset.Icc X (2 * X))
    (hgap : m + (X.sqrt / 100 + 1) ≤ n) :
    Disjoint (exceptionLogInterval X m) (exceptionLogInterval X n) := by
  obtain ⟨hNpos, hXpos, hXm, _⟩ := endpoint_bounds hN hm
  obtain ⟨_, _, hXn, hnupper⟩ := endpoint_bounds hN hn
  let N : ℝ := X.sqrt
  change 0 < N at hNpos
  change (n : ℝ) ≤ 4 * N ^ 2 at hnupper
  have hmpos : 0 < (m : ℝ) := hXpos.trans_le hXm
  have hnpos : 0 < (n : ℝ) := hXpos.trans_le hXn
  have hd : (X.sqrt : ℝ) < ((X.sqrt / 100 + 1 : ℕ) : ℝ) * 100 := by
    exact_mod_cast (show X.sqrt < (X.sqrt / 100 + 1) * 100 by omega)
  have hgap' : (m : ℝ) + ((X.sqrt / 100 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hgap
  have hgapR : N / 100 ≤ (n : ℝ) - m := by dsimp [N]; linarith
  have hratio : 1 / (400 * N) ≤ ((n : ℝ) - m) / n := by
    apply (le_div_iff₀ hnpos).mpr
    have hu : 1 / (400 * N) * (n : ℝ) ≤ 1 / (400 * N) * (4 * N ^ 2) :=
      mul_le_mul_of_nonneg_left hnupper (by positivity)
    have heq : 1 / (400 * N) * (4 * N ^ 2) = N / 100 := by field_simp; ring
    exact (hu.trans_eq heq).trans hgapR
  have hl := Real.log_le_sub_one_of_pos (div_pos hmpos hnpos)
  have hlogs : Real.log ((m : ℝ) / (X.sqrt : ℝ)^2) - Real.log ((n : ℝ) / (X.sqrt : ℝ)^2) =
      Real.log ((m : ℝ) / n) := by
    have hNz : ((X.sqrt : ℝ)^2) ≠ 0 := by positivity
    rw [Real.log_div hmpos.ne' hNz, Real.log_div hnpos.ne' hNz,
      Real.log_div hmpos.ne' hnpos.ne']
    ring
  have hsub : ((n : ℝ) - m) / n = 1 - (m : ℝ) / n := by field_simp
  rw [hsub] at hratio
  refine Set.disjoint_left.mpr ?_
  intro u hmu hnu
  change _ ∧ u ≤ Real.log ((m : ℝ) / (X.sqrt : ℝ)^2) at hmu
  change Real.log ((n : ℝ) / (X.sqrt : ℝ)^2) - 1 / (400 * N) < u ∧ _ at hnu
  linarith [hmu.2, hnu.1]

theorem volume_exceptionLogInterval {X n : ℕ} :
    volume (exceptionLogInterval X n) = ENNReal.ofReal (1 / (400 * (X.sqrt : ℝ))) := by
  rw [exceptionLogInterval, Real.volume_Ioc]
  congr 1
  ring

private theorem exp_mem_main_range {X n : ℕ} (hN : 100 ≤ X.sqrt)
    (hn : n ∈ Finset.Icc X (2 * X)) {u : ℝ} (hu : u ∈ exceptionLogInterval X n) :
    Real.exp u ∈ Icc (99 / 100 : ℝ) (21 / 10) := by
  obtain ⟨hNpos, hXpos, hXn, _⟩ := endpoint_bounds (by omega : 3 ≤ X.sqrt) hn
  let N : ℝ := X.sqrt
  change 0 < N at hNpos
  have hN100 : 100 ≤ N := by dsimp [N]; exact_mod_cast hN
  have hN2 : 0 < N^2 := by positivity
  have hnratio : 0 < (n : ℝ) / N^2 := div_pos (hXpos.trans_le hXn) hN2
  have hsq : N^2 ≤ (X : ℝ) := by dsimp [N]; exact_mod_cast Nat.sqrt_le' X
  have hlo : 1 ≤ (n : ℝ) / N^2 := (le_div_iff₀ hN2).mpr (by simpa using hsq.trans hXn)
  have hXlt : (X : ℝ) < (N + 1)^2 := by dsimp [N]; exact_mod_cast Nat.lt_succ_sqrt' X
  have hnhi : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hNmul := mul_nonneg (show 0 ≤ N - 100 by linarith) (show 0 ≤ N by positivity)
  have hu' : Real.log ((n : ℝ) / N^2) - 1 / (400 * N) < u ∧
      u ≤ Real.log ((n : ℝ) / N^2) := hu
  have hlow := Real.exp_monotone hu'.1.le
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hnratio] at hlow
  have hsmall : 1 / (400 * N) ≤ 1 / 100 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  constructor
  · calc
      99 / 100 ≤ Real.exp (-(1 / (400 * N))) := by
        linarith [Real.add_one_le_exp (-(1 / (400 * N)))]
      _ ≤ ((n : ℝ) / N^2) * Real.exp (-(1 / (400 * N))) := le_mul_of_one_le_left
        (Real.exp_nonneg _) hlo
      _ ≤ _ := hlow
  · exact (Real.exp_monotone hu'.2).trans (by
      rw [Real.exp_log hnratio]
      apply (div_le_iff₀ hN2).mpr
      nlinarith)

private theorem mainKernel_nonneg (N : ℕ) (u : ℝ) :
    0 ≤ ∫ r in Icc (0 : ℝ) (1 / 100),
      Real.exp (u - r / N) * smallPrimeCutoff (Real.exp (u - r / N)) * logWindowCutoff r :=
  integral_nonneg fun _ ↦ mul_nonneg
    (mul_nonneg (Real.exp_nonneg _) smallPrimeCutoff.nonneg) logWindowCutoff.nonneg

private theorem mainKernel_lower {N : ℕ} (hN : 1 ≤ N) {u : ℝ}
    (hu : Real.exp u ∈ Icc (64 / 100 : ℝ) (66 / 100)) :
    1 / 1000 ≤ ∫ r in Icc (0 : ℝ) (1 / 100),
      Real.exp (u - r / N) * smallPrimeCutoff (Real.exp (u - r / N)) * logWindowCutoff r := by
  let f : ℝ → ℝ := fun r ↦
    Real.exp (u - r / N) * smallPrimeCutoff (Real.exp (u - r / N)) * logWindowCutoff r
  have he : Continuous (fun r : ℝ ↦ Real.exp (u - r / N)) := by fun_prop
  have hf : Continuous f :=
    (he.mul (smallPrimeCutoff.continuous.comp he)).mul logWindowCutoff.continuous
  have hsub : Icc (4 / 1000 : ℝ) (6 / 1000) ⊆ Icc (0 : ℝ) (1 / 100) :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  calc
    1 / 1000 = ∫ _ in Icc (4 / 1000 : ℝ) (6 / 1000), (1 / 2 : ℝ) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal]
      · norm_num
      · norm_num
    _ ≤ ∫ r in Icc (4 / 1000 : ℝ) (6 / 1000), f r := by
      apply setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
        (hf.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
      intro r hr
      have hr' := hsub hr
      have hR₁ : 0 ≤ r / (N : ℝ) := div_nonneg hr'.1 hNpos.le
      have hR₂ : r / (N : ℝ) ≤ 1 / 100 := (div_le_iff₀ hNpos).mpr (by linarith [hr'.2])
      have hE₁ : 99 / 100 ≤ Real.exp (-(r / (N : ℝ))) := by
        linarith [Real.add_one_le_exp (-(r / (N : ℝ)))]
      have hE₂ : Real.exp (-(r / (N : ℝ))) ≤ 1 := by
        simpa using Real.exp_monotone (neg_nonpos.mpr hR₁)
      have hElower : (62 / 100 : ℝ) ≤ Real.exp (u - r / N) := by
        rw [sub_eq_add_neg, Real.exp_add]
        have := mul_le_mul hu.1 hE₁ (by norm_num) (Real.exp_nonneg _)
        linarith
      have hEupper : Real.exp (u - r / N) ≤ 68 / 100 := by
        rw [sub_eq_add_neg, Real.exp_add]
        have := mul_le_mul hu.2 hE₂ (Real.exp_nonneg _) (by norm_num)
        linarith
      have hA : smallPrimeCutoff (Real.exp (u - r / N)) = 1 :=
        bump_one_of_abs_le smallPrimeCutoff (show |Real.exp (u - r / N) - 13 / 20| ≤
          (3 / 100 : ℝ) from abs_le.mpr ⟨by linarith, by linarith⟩)
      have hW : logWindowCutoff r = 1 :=
        bump_one_of_abs_le logWindowCutoff (show |r - 1 / 200| ≤ (1 / 1000 : ℝ) from
          abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      dsimp [f]
      rw [hA, hW, mul_one, mul_one]
      linarith
    _ ≤ _ := setIntegral_mono_set (hf.continuousOn.integrableOn_compact isCompact_Icc)
      (ae_of_all _ fun _ ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _) smallPrimeCutoff.nonneg)
        logWindowCutoff.nonneg) (ae_of_all _ hsub)

private theorem eventually_theta_bounds : ∀ᶠ x : ℝ in atTop,
    (999 / 1000 : ℝ) * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1001 / 1000 : ℝ) * x := by
  have hl := (tendsto_order.mp Chebyshev.tendsto_theta_div_atTop).1 (999 / 1000) (by norm_num)
  have hu := (tendsto_order.mp Chebyshev.tendsto_theta_div_atTop).2 (1001 / 1000) (by norm_num)
  filter_upwards [hl, hu, eventually_gt_atTop (0 : ℝ)] with x h₁ h₂ hx
  exact ⟨(le_div_iff₀ hx).mp h₁.le, (div_le_iff₀ hx).mp h₂.le⟩

/-- A uniform lower bound for the pole term, using the prime number theorem in `θ` form. -/
theorem eventually_smoothedPrimeMain_lower : ∀ᶠ N : ℕ in atTop, ∀ u : ℝ,
    Real.exp u ∈ Icc (99 / 100 : ℝ) (21 / 10) → (N : ℝ) / 30000 ≤ smoothedPrimeMain N u := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp eventually_theta_bounds
  have hNlim : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), hNlim.eventually (eventually_ge_atTop x₀)]
    with N hN hxN
  intro u hu
  let a : ℝ := Real.exp u * N / (66 / 100)
  let b : ℝ := Real.exp u * N / (64 / 100)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hna : (N : ℝ) ≤ a := by
    dsimp [a]
    nlinarith [hu.1, mul_nonneg (sub_nonneg.mpr hu.1) hNpos.le]
  have hab : a ≤ b := by dsimp [a, b]; nlinarith [mul_pos (Real.exp_pos u) hNpos]
  have hb4 : b ≤ (4 * N : ℕ) := by
    push_cast
    dsimp [b]
    nlinarith [hu.2, mul_nonneg (sub_nonneg.mpr hu.2) hNpos.le]
  have htheta : (N : ℝ) / 30 ≤ Chebyshev.theta b - Chebyshev.theta a := by
    have hta := (hx₀ _ (hxN.trans hna)).2
    have htb := (hx₀ _ (hxN.trans (hna.trans hab))).1
    have hg : (N : ℝ) / 30 ≤ (1001 / 1000 : ℝ) * (-a) + (999 / 1000 : ℝ) * b := by
      dsimp [a, b]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.1) hNpos.le]
    linarith
  let P := (⌊b⌋₊.primesLE) \ (⌊a⌋₊.primesLE)
  have hP : P ⊆ (4 * N).primesLE := by
    apply (Finset.sdiff_subset).trans
    apply Nat.primesLE_mono
    exact Nat.floor_le_of_le hb4
  have hmass : ∑ q ∈ P, Real.log (q : ℝ) = Chebyshev.theta b - Chebyshev.theta a := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    exact Finset.sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hab))
  unfold smoothedPrimeMain
  calc
    (N : ℝ) / 30000 ≤ ∑ q ∈ P, Real.log (q : ℝ) * (1 / 1000) := by
      rw [← Finset.sum_mul, hmass]
      linarith
    _ ≤ _ := by
      refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hP ?_)
      · intro q hq
        obtain ⟨hqB, hqA⟩ := Finset.mem_sdiff.mp hq
        obtain ⟨hqle, hp⟩ := Nat.mem_primesLE.mp hqB
        have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hp.pos
        have hlo : a < (q : ℝ) := by
          by_contra! hle
          exact hqA (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' hp.ne_zero).mpr hle, hp⟩)
        have hhi := (Nat.le_floor_iff' hp.ne_zero).mp hqle
        have hqr₁ : (13 / 10 : ℝ) ≤ (q : ℝ) / N := by
          apply (le_div_iff₀ hNpos).mpr
          dsimp [a] at hlo
          nlinarith [mul_nonneg (sub_nonneg.mpr hu.1) hNpos.le]
        have hqr₂ : (q : ℝ) / N ≤ 35 / 10 := by
          apply (div_le_iff₀ hNpos).mpr
          dsimp [b] at hhi
          nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hNpos.le]
        have hB : largePrimeCutoff ((q : ℝ) / N) = 1 :=
          bump_one_of_abs_le largePrimeCutoff (show |(q : ℝ) / N - 12 / 5| ≤ (11 / 10 : ℝ) from
            abs_le.mpr ⟨by linarith, by linarith⟩)
        have hAu : Real.exp (u - Real.log ((q : ℝ) / N)) ∈ Icc (64 / 100 : ℝ) (66 / 100) := by
          rw [Real.exp_sub, Real.exp_log (div_pos hq₀ hNpos), div_div_eq_mul_div]
          constructor
          · apply (le_div_iff₀ hq₀).mpr
            dsimp [b] at hhi
            linarith
          · apply (div_le_iff₀ hq₀).mpr
            dsimp [a] at hlo
            linarith
        have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
        rw [hB, mul_one]
        exact mul_le_mul_of_nonneg_left (mainKernel_lower hN hAu) hlog
      · intro q hq _
        have hp := (Nat.mem_primesLE.mp hq).2
        exact mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
          largePrimeCutoff.nonneg) (mainKernel_nonneg _ _)

/-- Uniform bound on the number of separated exceptional endpoints in a dyadic block. -/
def ClusterBudget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 4 * h ≤ X.sqrt →
    ∀ S : Finset ℕ, S ⊆ dyadicExceptions X h →
      (∀ m ∈ S, ∀ n ∈ S, m < n → m + (X.sqrt / 100 + 1) ≤ n) →
      (S.card : ℝ) ≤ C * (1 + Real.log X)^5

/-- The global square integral of the difference of the two smoothed convolutions. -/
def primeProductEnergy (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, ENNReal.ofReal ((smoothedPrimeProducts N u - smoothedPrimeMain N u)^2)

/-- The analytic estimate (2) of the localization argument. -/
def PrimeProductEnergyBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    primeProductEnergy N ≤ ENNReal.ofReal (K * N * (1 + Real.log N)^5)

private theorem tendsto_nat_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.mpr (fun b ↦ ?_)
  filter_upwards [eventually_ge_atTop (b^2)] with X hX
  exact Nat.le_sqrt'.mpr hX

/-- One exceptional endpoint consumes at least a fixed positive multiple of `X.sqrt`
of the global square-integral budget. -/
theorem exceptionLogInterval_energy {X n h : ℕ} (hN : 100 ≤ X.sqrt)
    (hh : 4 * h ≤ X.sqrt) (hn : n ∈ dyadicExceptions X h)
    (hmain : ∀ u : ℝ, Real.exp u ∈ Icc (99 / 100 : ℝ) (21 / 10) →
      (X.sqrt : ℝ) / 30000 ≤ smoothedPrimeMain X.sqrt u) :
    ENNReal.ofReal ((X.sqrt : ℝ) / (400 * 30000^2)) ≤
      ∫⁻ u in exceptionLogInterval X n,
        ENNReal.ofReal ((smoothedPrimeProducts X.sqrt u - smoothedPrimeMain X.sqrt u)^2) := by
  let N : ℝ := X.sqrt
  have hNp : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < X.sqrt by omega)
  have hnI := (Finset.mem_filter.mp hn).1
  calc
    ENNReal.ofReal (N / (400 * 30000^2)) =
        ∫⁻ _u in exceptionLogInterval X n, ENNReal.ofReal ((N / 30000)^2) := by
      rw [lintegral_const, Measure.restrict_apply_univ, volume_exceptionLogInterval]
      change _ = ENNReal.ofReal ((N / 30000)^2) * ENNReal.ofReal (1 / (400 * N))
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      rw [ae_restrict_iff' (by exact measurableSet_Ioc)]
      filter_upwards with u hu
      rw [smoothedPrimeProducts_eq_zero_of_exception (by omega) hh hn hu, zero_sub, neg_sq]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
        (hmain u (exp_mem_main_range hN hnI hu)) 2)

/-- The square-integral bound controls any separated set of exceptions, uniformly
throughout the allowed range of margins. -/
theorem clusterBudget_of_primeProductEnergy (henergy : PrimeProductEnergyBound) :
    ClusterBudget := by
  obtain ⟨K, hK, henergy⟩ := henergy
  let D : ℝ := 400 * 30000^2
  have hD : 0 < D := by norm_num [D]
  refine ⟨K * D, mul_pos hK hD, ?_⟩
  filter_upwards [tendsto_nat_sqrt_atTop.eventually henergy,
    tendsto_nat_sqrt_atTop.eventually eventually_smoothedPrimeMain_lower,
    eventually_ge_atTop (100^2 : ℕ)] with X hE hM hX
  intro h hh S hS hgap
  let N : ℝ := X.sqrt
  have hN : 100 ≤ X.sqrt := Nat.le_sqrt'.mpr hX
  have hNp : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < X.sqrt by omega)
  have hI {n : ℕ} (hn : n ∈ S) : n ∈ Finset.Icc X (2 * X) :=
    (Finset.mem_filter.mp (hS hn)).1
  have hdisj : (↑S : Set ℕ).PairwiseDisjoint (exceptionLogInterval X) := by
    intro m hm n hn hmn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact disjoint_exceptionLogInterval (by omega) (hI hm) (hI hn) (hgap m hm n hn hlt)
    · exact (disjoint_exceptionLogInterval (by omega) (hI hn) (hI hm) (hgap n hn m hm hlt)).symm
  have hsum : ENNReal.ofReal ((S.card : ℝ) * (N / D)) ≤ primeProductEnergy X.sqrt := by
    calc
      ENNReal.ofReal ((S.card : ℝ) * (N / D)) = ∑ _n ∈ S, ENNReal.ofReal (N / D) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        simp
      _ ≤ ∑ n ∈ S, ∫⁻ u in exceptionLogInterval X n,
          ENNReal.ofReal ((smoothedPrimeProducts X.sqrt u - smoothedPrimeMain X.sqrt u)^2) :=
        Finset.sum_le_sum fun _ hn ↦ exceptionLogInterval_energy hN hh (hS hn) hM
      _ ≤ primeProductEnergy X.sqrt := by
        rw [← lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by
    dsimp [N]; exact_mod_cast (show 1 ≤ X.sqrt by omega))
  have hbound : (S.card : ℝ) * (N / D) ≤ K * N * (1 + Real.log N)^5 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hsum.trans hE)
  have hcard : (S.card : ℝ) ≤ K * D * (1 + Real.log N)^5 := by
    apply (le_of_mul_le_mul_right ?_ hNp)
    have h := (div_le_iff₀ hD).mp (show (S.card : ℝ) * N / D ≤
      K * N * (1 + Real.log N)^5 by rw [mul_div_assoc]; exact hbound)
    linarith only [h, show K * N * (1 + Real.log N)^5 * D =
      K * D * (1 + Real.log N)^5 * N by ring]
  have hlog : Real.log N ≤ Real.log X :=
    Real.log_le_log hNp (by dsimp [N]; exact_mod_cast Nat.sqrt_le_self X)
  exact hcard.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1 + Real.log N ≤ 1 + Real.log X) 5)
    (by positivity))

/-- Fourier transform of a finite log-weighted prime measure, in Mathlib's
`exp(-2π i ξ v)` convention. -/
def primeLogFourier (P : Finset ℕ) (weight : ℝ → ℝ) (N : ℕ) (ξ : ℝ) : ℂ :=
  ∑ p ∈ P, ((Real.log p * weight ((p : ℝ) / N) : ℝ) : ℂ) *
    (Real.fourierChar (-(Real.log ((p : ℝ) / N) * ξ)) : ℂ)

/-- Density replacing the smaller-prime measure in the pole term. -/
def smallPrimeDensity (N : ℕ) (v : ℝ) : ℂ :=
  ↑((N : ℝ) * Real.exp v * smallPrimeCutoff (Real.exp v))

/-- The Fourier error of the smaller-prime factor. -/
def smallPrimeFourierError (N : ℕ) (ξ : ℝ) : ℂ :=
  primeLogFourier N.primesLE smallPrimeCutoff N ξ - 𝓕 (smallPrimeDensity N) ξ

/-- The Fourier transform of the larger-prime factor. -/
def largePrimeFourier (N : ℕ) (ξ : ℝ) : ℂ :=
  primeLogFourier (4 * N).primesLE largePrimeCutoff N ξ

/-- The smaller-prime estimate obtained from the positive-axis explicit formula
under RH. See `smallPrimeFourierBound_of_rh` for the general smooth-cutoff theorem. -/
def SmallPrimeFourierBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ ξ : ℝ,
    ‖smallPrimeFourierError N ξ‖ ≤ C * Real.sqrt N * (Real.log (2 * N + |ξ|))^2

/-- The Dirichlet-polynomial mean value theorem for the larger factor, with
the coefficient square sum bounded using Chebyshev’s upper bound for `θ`. -/
def LargePrimeMeanValueBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, (N : ℝ) ≤ T →
    (∫⁻ ξ in Icc (-T) T, ENNReal.ofReal (‖largePrimeFourier N ξ‖^2)) ≤
      ENNReal.ofReal (C * T * N * (1 + Real.log N))

/-- A Dirichlet-polynomial mean-value input for frequencies `log(q/N)` with
`q ≤ 4N`. For `T ≥ N`, the classical mean-value theorem bounds the integral
by a constant times `T` times the coefficient square sum. -/
def LogDirichletMeanValue : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ T : ℝ, (N : ℝ) ≤ T → ∀ a : ℕ → ℂ,
    (∫⁻ ξ in Icc (-T) T, ENNReal.ofReal
      (‖∑ q ∈ (4 * N).primesLE, a q *
        (Real.fourierChar (-(Real.log ((q : ℝ) / N) * ξ)) : ℂ)‖^2)) ≤
      ENNReal.ofReal (C * T * ∑ q ∈ (4 * N).primesLE, ‖a q‖^2)

private theorem largePrime_coefficientSquares {N : ℕ} (hN : 0 < N) :
    (∑ q ∈ (4 * N).primesLE, ‖((Real.log q * largePrimeCutoff ((q : ℝ) / N) : ℝ) : ℂ)‖^2) ≤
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
      have hnonneg : 0 ≤ Real.log (q : ℝ) * largePrimeCutoff ((q : ℝ) / N) :=
        mul_nonneg hlog0 largePrimeCutoff.nonneg
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      have hcut : Real.log (q : ℝ) * largePrimeCutoff ((q : ℝ) / N) ≤ Real.log q :=
        mul_le_of_le_one_right hlog0 largePrimeCutoff.le_one
      exact (pow_le_pow_left₀ hnonneg hcut 2).trans
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hlogD hlog0)
    _ = (∑ q ∈ (4 * N).primesLE, Real.log (q : ℝ)) * D := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right htheta hD).trans_eq ?_
      dsimp [D]
      ring

theorem largePrimeMeanValueBound_of_dirichlet (hMV : LogDirichletMeanValue) :
    LargePrimeMeanValueBound := by
  obtain ⟨C, hC, hMV⟩ := hMV
  have hl4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨C * (4 * Real.log 4 * (1 + Real.log 4)), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  intro T hT
  have hCT : 0 ≤ C * T := mul_nonneg hC.le ((Nat.cast_nonneg N).trans hT)
  refine (hMV N hN T hT fun q ↦ ↑(Real.log q * largePrimeCutoff ((q : ℝ) / N))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ C * T * ((4 * Real.log 4 * (1 + Real.log 4)) * N * (1 + Real.log N)) :=
      mul_le_mul_of_nonneg_left (largePrime_coefficientSquares hN) hCT
    _ = _ := by ring

/-- Fourier transform of the unscaled window. -/
def windowFourier (ξ : ℝ) : ℂ :=
  𝓕 (fun r : ℝ ↦ (logWindowCutoff r : ℂ)) ξ

private theorem windowFourier_decay : ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ,
    ‖windowFourier ξ‖ ≤ C / (1 + |ξ|)^5 := by
  let w : ℝ → ℂ := fun r ↦ (logWindowCutoff r : ℂ)
  have hw : HasCompactSupport w := logWindowCutoff.hasCompactSupport.comp_left
    Complex.ofReal_zero
  have hw' : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp logWindowCutoff.contDiff
  let F := 𝓕 (hw.toSchwartzMap hw')
  let C : ℝ := 2^5 * (Finset.Iic (5, 0)).sup (fun m ↦
    SchwartzMap.seminorm ℝ m.1 m.2) F
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have hh := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0))
    (k := 5) (n := 0) le_rfl le_rfl F ξ
  rw [mul_comm]
  have hF : F ξ = windowFourier ξ := rfl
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
  ENNReal.ofReal (‖smallPrimeFourierError N ξ‖^2 * ‖windowFourier (ξ / N)‖^2 / (N : ℝ)^2) *
    ENNReal.ofReal (‖largePrimeFourier N ξ‖^2)

private theorem smallPrimeDensity_compact (N : ℕ) : HasCompactSupport (smallPrimeDensity N) := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨Icc (Real.log (3 / 5)) (Real.log (7 / 10)), isCompact_Icc, fun v hv ↦ ?_⟩
  have hz : smallPrimeCutoff (Real.exp v) = 0 := by
    by_contra h
    have hh := abs_lt.mp (mem_bump_ball h)
    change -(1 / 20 : ℝ) < Real.exp v - 13 / 20 ∧
      Real.exp v - 13 / 20 < 1 / 20 at hh
    apply hv
    constructor
    · exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [hh.1])
    · exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [hh.2])
  simp [smallPrimeDensity, hz]

private def densitySchwartz (N : ℕ) : 𝓢(ℝ, ℂ) :=
  (smallPrimeDensity_compact N).toSchwartzMap (by
    apply Complex.ofRealCLM.contDiff.comp
    exact (contDiff_const.mul Real.contDiff_exp).mul
      (smallPrimeCutoff.contDiff.comp Real.contDiff_exp))

private def scaledWindowSchwartz (N : ℕ) (hN : 0 < N) : 𝓢(ℝ, ℂ) :=
  let w : ℝ → ℂ := fun v ↦ ↑(logWindowCutoff ((N : ℝ) * v))
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hw : HasCompactSupport w :=
    (logWindowCutoff.hasCompactSupport.comp_left Complex.ofReal_zero).comp_homeomorph
      (Homeomorph.mulLeft₀ (N : ℝ) hNp.ne')
  hw.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (logWindowCutoff.contDiff.comp (by fun_prop)))

private theorem fourier_scaledWindow {N : ℕ} (hN : 0 < N) (ξ : ℝ) :
    𝓕 (scaledWindowSchwartz N hN) ξ = (((N : ℝ)⁻¹ : ℝ) : ℂ) * windowFourier (ξ / N) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  let f : ℝ → ℂ := fun r ↦ Real.fourierChar (-(r * (ξ / N))) • (logWindowCutoff r : ℂ)
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, windowFourier, Real.fourier_real_eq]
  change (∫ v : ℝ, Real.fourierChar (-(v * ξ)) • (logWindowCutoff ((N : ℝ) * v) : ℂ)) =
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
    (scaledWindowSchwartz N hN) (densitySchwartz N)

private theorem densityConvolution_apply {N : ℕ} (hN : 0 < N) (u : ℝ) :
    densityConvolution N hN u = ↑(∫ r in Icc (0 : ℝ) (1 / 100),
      Real.exp (u - r / N) * smallPrimeCutoff (Real.exp (u - r / N)) * logWindowCutoff r) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  let f : ℝ → ℝ := fun r ↦ Real.exp (u - r / N) *
    smallPrimeCutoff (Real.exp (u - r / N)) * logWindowCutoff r
  have hset : (∫ r in Icc (0 : ℝ) (1 / 100), f r) = ∫ r, f r := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_
    have hz : logWindowCutoff r = 0 := by
      by_contra hh
      have h := abs_lt.mp (mem_bump_ball hh)
      change -(1 / 200 : ℝ) < r - 1 / 200 ∧ r - 1 / 200 < 1 / 200 at h
      exact hr ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [f, hz]
  rw [densityConvolution, SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
  change (∫ v : ℝ, (logWindowCutoff ((N : ℝ) * v) : ℂ) * smallPrimeDensity N (u - v)) =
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
  shiftedPrimeSum (4 * N).primesLE largePrimeCutoff N
    (shiftedPrimeSum N.primesLE smallPrimeCutoff N (scaledWindowSchwartz N hN) -
      densityConvolution N hN)

private theorem productDeficitSchwartz_apply {N : ℕ} (hN : 0 < N) (u : ℝ) :
    productDeficitSchwartz N hN u = ↑(smoothedPrimeProducts N u - smoothedPrimeMain N u) := by
  rw [Complex.ofReal_sub]
  unfold productDeficitSchwartz smoothedPrimeProducts smoothedPrimeMain
  simp only [shiftedPrimeSum_apply, _root_.sub_apply, densityConvolution_apply,
    mul_sub, Finset.sum_sub_distrib, Complex.ofReal_sum, Complex.ofReal_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  change _ * (_ * (logWindowCutoff ((N : ℝ) *
    (u - Real.log ((p : ℝ) / N) - Real.log ((q : ℝ) / N))) : ℂ)) = _
  rw [show (N : ℝ) * (u - Real.log ((p : ℝ) / N) - Real.log ((q : ℝ) / N)) =
    (N : ℝ) * u - N * Real.log ((q : ℝ) / N) - N * Real.log ((p : ℝ) / N) by ring]
  ring

private theorem fourier_productDeficitSchwartz {N : ℕ} (hN : 0 < N) (ξ : ℝ) :
    𝓕 (productDeficitSchwartz N hN) ξ =
      smallPrimeFourierError N ξ * (((N : ℝ)⁻¹ : ℝ) : ℂ) * windowFourier (ξ / N) *
        largePrimeFourier N ξ := by
  simp only [productDeficitSchwartz, fourier_shiftedPrimeSum, FourierTransform.fourier_sub,
    _root_.sub_apply, densityConvolution, SchwartzMap.fourier_convolution_apply,
    Real.fourier_mul_convolution_eq (scaledWindowSchwartz N hN).integrable
      (densitySchwartz N).integrable,
    ← SchwartzMap.fourier_coe, fourier_scaledWindow, smallPrimeFourierError, largePrimeFourier]
  change _ = (primeLogFourier N.primesLE smallPrimeCutoff N ξ -
    𝓕 (densitySchwartz N) ξ) * (((N : ℝ)⁻¹ : ℝ) : ℂ) * windowFourier (ξ / N) * largePrimeFourier N ξ
  unfold largePrimeFourier
  ring

/-- Plancherel for the smoothed prime products, including the window rescaling. -/
theorem primeProductPlancherel {N : ℕ} (hN : 0 < N) :
    primeProductEnergy N = ∫⁻ ξ : ℝ, primeProductFourierEnergyDensity N ξ := by
  let f := productDeficitSchwartz N hN
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hspace (u : ℝ) : ‖f u‖^2 = (smoothedPrimeProducts N u - smoothedPrimeMain N u)^2 := by
    rw [show f u = ↑(smoothedPrimeProducts N u - smoothedPrimeMain N u) from
      productDeficitSchwartz_apply hN u, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hfreq (ξ : ℝ) : ENNReal.ofReal (‖𝓕 f ξ‖^2) = primeProductFourierEnergyDensity N ξ := by
    have hz : ‖(((N : ℝ)⁻¹ : ℝ) : ℂ)‖ = (N : ℝ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp)]
    simp only [f, fourier_productDeficitSchwartz, norm_mul, hz, primeProductFourierEnergyDensity,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖smallPrimeFourierError N ξ‖^2 *
        ‖windowFourier (ξ / N)‖^2 / (N : ℝ)^2)]
    congr 1
    field_simp
  calc
    primeProductEnergy N = ∫⁻ u, ENNReal.ofReal (‖f u‖^2) := by simp [primeProductEnergy, hspace]
    _ = ENNReal.ofReal (∫ u, ‖f u‖^2) :=
      (ofReal_integral_eq_lintegral_ofReal ((f.memLp (2 : ℝ≥0∞)).integrable_norm_pow (by decide))
        (ae_of_all _ fun _ ↦ by positivity)).symm
    _ = ENNReal.ofReal (∫ ξ, ‖𝓕 f ξ‖^2) := by rw [SchwartzMap.integral_norm_sq_fourier]
    _ = ∫⁻ ξ, primeProductFourierEnergyDensity N ξ := by
      have hi := ((𝓕 f).memLp (2 : ℝ≥0∞)).integrable_norm_pow (p := 2) (by decide)
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ by positivity)]
      simp only [hfreq]

private theorem frequencyBand_bound {N : ℕ} (hN : 0 < N) {A B W : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hW : 0 < W)
    (hsmall : ∀ ξ : ℝ,
      ‖smallPrimeFourierError N ξ‖ ≤ A * Real.sqrt N * (Real.log (2 * N + |ξ|))^2)
    (hlarge : ∀ T : ℝ, (N : ℝ) ≤ T →
      (∫⁻ ξ in Icc (-T) T, ENNReal.ofReal (‖largePrimeFourier N ξ‖^2)) ≤
        ENNReal.ofReal (B * T * N * (1 + Real.log N)))
    (hwindow : ∀ ξ : ℝ, ‖windowFourier ξ‖ ≤ W / (1 + |ξ|)^5) (k : ℕ) :
    (∫⁻ ξ in frequencyBand N k, primeProductFourierEnergyDensity N ξ) ≤
      ENNReal.ofReal (81 * A^2 * W^2 * B * N * (1 + Real.log N)^5 / ((k : ℝ) + 1)^5) := by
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
  let D : ℝ := 81 * A^2 * W^2 * L^4 / ((N : ℝ) * j^6)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ ∫⁻ ξ in Icc (-(j * N)) (j * N),
        ENNReal.ofReal D * ENNReal.ofReal (‖largePrimeFourier N ξ‖^2) := by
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
      have hs : ‖smallPrimeFourierError N ξ‖ ≤ A * Real.sqrt N * (3 * j * L)^2 :=
        (hsmall ξ).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlog₀ hlog 2) (by positivity))
      have hw : ‖windowFourier (ξ / N)‖ ≤ W / j^5 := by
        refine (hwindow _).trans ?_
        rw [abs_div, abs_of_pos hNp]
        exact div_le_div_of_nonneg_left hW.le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by dsimp [j]; linarith [hξ.1]) 5)
      apply mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      calc
        _ ≤ (A * Real.sqrt N * (3 * j * L)^2)^2 * (W / j^5)^2 / (N : ℝ)^2 := by
          gcongr
        _ = D := by
          dsimp [D]
          simp only [mul_pow, Real.sq_sqrt hNp.le]
          field_simp
          ring
    _ = ENNReal.ofReal D * ∫⁻ ξ in Icc (-(j * N)) (j * N),
        ENNReal.ofReal (‖largePrimeFourier N ξ‖^2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal (B * (j * N) * N * L) :=
      mul_le_mul_right (hlarge _ hT) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hD]
      congr 1
      dsimp [D]
      field_simp
      ring

/-- Summing frequency bands of width `N` yields the fifth power of the logarithm
from the fourth power in the squared pointwise estimate and one in the mean square. -/
theorem primeProductEnergyBound_of_fourier
    (hA : SmallPrimeFourierBound) (hB : LargePrimeMeanValueBound) : PrimeProductEnergyBound := by
  obtain ⟨A, hApos, hA⟩ := hA
  obtain ⟨B, hBpos, hB⟩ := hB
  obtain ⟨W, hWpos, hW⟩ := windowFourier_decay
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
  let E : ℝ := C * N * (1 + Real.log N)^5
  have hE : 0 ≤ E := by dsimp [E]; positivity
  rw [primeProductPlancherel hN, ← Measure.restrict_univ (μ := volume), ← iUnion_frequencyBand N]
  calc
    _ ≤ ∑' k, ∫⁻ ξ in frequencyBand N k, primeProductFourierEnergyDensity N ξ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k, ENNReal.ofReal E * ENNReal.ofReal (w k) := by
      apply tsum_le_tsum
      intro k
      change _ ≤ ENNReal.ofReal E * ENNReal.ofReal (w k)
      rw [← ENNReal.ofReal_mul hE]
      refine (frequencyBand_bound hN hApos hBpos hWpos ha hb hW k).trans_eq ?_
      congr 1
      dsimp [E, w, C]
      ring
    _ = ENNReal.ofReal (E * M.toReal) := by
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hE, ENNReal.ofReal_toReal hM]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      refine (mul_le_mul_of_nonneg_left (show M.toReal ≤ 1 + M.toReal by linarith) hE).trans_eq ?_
      dsimp [E]
      ring)

theorem clusterBudget_of_primeFourier
    (hA : SmallPrimeFourierBound) (hB : LargePrimeMeanValueBound) : ClusterBudget :=
  clusterBudget_of_primeProductEnergy (primeProductEnergyBound_of_fourier hA hB)

/-- Localization from the RH explicit-formula bound and the Dirichlet-polynomial
mean-value theorem. -/
theorem clusterBudget_of_explicitFormula_and_meanValue
    (hEF : SmallPrimeFourierBound) (hMV : LogDirichletMeanValue) : ClusterBudget :=
  clusterBudget_of_primeFourier hEF (largePrimeMeanValueBound_of_dirichlet hMV)

end LegendreConjecture.Erdos385
