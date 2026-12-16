module

public import LegendreConjecture.Erdos385
public import LegendreConjecture.Erdos385ProductProfile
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

/-- The reference profile used in the explicit grid bounds. -/
def gridProfile : ProductProfile where
  center := 13 / 20
  small := smallPrimeCutoff
  small_support := by
    intro x hx
    rw [smallPrimeCutoff.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    change -(1 / 20) < x - 13 / 20 ∧ x - 13 / 20 < 1 / 20 at hx
    constructor <;> linarith
  large := largePrimeCutoff
  large_nonneg := largePrimeCutoff.nonneg
  large_le := largePrimeCutoff.le_one
  position := 1 / 200
  window := logWindowCutoff
  window_support := by
    intro x hx
    rw [logWindowCutoff.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    change -(1 / 200) < x - 1 / 200 ∧ x - 1 / 200 < 1 / 200 at hx
    constructor <;> linarith

private theorem mem_bump_ball {c x : ℝ} {f : ContDiffBump c} (hx : f x ≠ 0) :
    |x - c| < f.rOut := by
  have hm : x ∈ Function.support f := hx
  rwa [f.support_eq, Metric.mem_ball, Real.dist_eq] at hm

private theorem bump_one_of_abs_le {c x : ℝ} (f : ContDiffBump c)
    (hx : |x - c| ≤ f.rIn) : f x = 1 :=
  f.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hx)

abbrev primeProductTerm := gridProfile.primeProductTerm
abbrev smoothedPrimeProducts := gridProfile.smoothedPrimeProducts
abbrev smoothedPrimeMain := gridProfile.smoothedPrimeMain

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

/-- Each smaller prime is counted at most once. At distance less than
`X.sqrt / 20` the larger prime can only be the integer quotient. -/
def nearPrimes (X n : ℕ) : Finset ℕ :=
  X.sqrt.primesLE.filter fun p =>
    (n / p).Prime ∧ p ≤ n / p ∧ 3 * X.sqrt < 5 * p ∧ 10 * p < 7 * X.sqrt ∧
    p * (n / p) < n ∧ 20 * n < 20 * (p * (n / p)) + X.sqrt

theorem mem_nearPrimes {X n p : ℕ} :
    p ∈ nearPrimes X n ↔ p.Prime ∧ (n / p).Prime ∧ p ≤ n / p ∧
      3 * X.sqrt < 5 * p ∧ 10 * p < 7 * X.sqrt ∧ p * (n / p) < n ∧
      20 * n < 20 * (p * (n / p)) + X.sqrt := by
  rw [nearPrimes, Finset.mem_filter, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by omega, h.1⟩, h.2⟩⟩

private theorem nearPrimes_empty_of_exception {X n h : ℕ} (hh : 4 * h ≤ X.sqrt)
    (hn : n ∈ dyadicExceptions X h) : nearPrimes X n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, hq, hpq, hlo, _, hm, hu⟩ := mem_nearPrimes.mp hp
  exact (not_lt_of_ge (Finset.mem_filter.mp hn).2)
    (gain_of_semiprime hp hq hpq hm (by omega))

theorem primeProductTerm_support {X n p q : ℕ} (hN : 3 ≤ X.sqrt)
    (hnI : n ∈ Finset.Icc X (2 * X)) {u : ℝ} (hu : u ∈ exceptionLogInterval X n)
    (hp : p ∈ X.sqrt.primesLE) (hq : q ∈ (4 * X.sqrt).primesLE)
    (hne : primeProductTerm X.sqrt u p q ≠ 0) :
    p ∈ nearPrimes X n ∧ n / p = q := by
  unfold primeProductTerm ProductProfile.primeProductTerm at hne
  dsimp only [gridProfile] at hne
  obtain ⟨hNpos, hXpos, hXn, hnupper⟩ := endpoint_bounds hN hnI
  let N : ℝ := X.sqrt
  change 0 < N at hNpos
  change (n : ℝ) ≤ 4 * N ^ 2 at hnupper
  have hnpos : 0 < (n : ℝ) := hXpos.trans_le hXn
  have hu' : Real.log ((n : ℝ) / (X.sqrt : ℝ)^2) - 1 / (400 * N) < u ∧
      u ≤ Real.log ((n : ℝ) / (X.sqrt : ℝ)^2) := hu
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
  dsimp only [N] at hpl hpu hdiff
  have hlo : 3 * X.sqrt < 5 * p := by
    exact_mod_cast (show 3 * (X.sqrt : ℝ) < 5 * (p : ℝ) by linarith)
  have hupp : 10 * p < 7 * X.sqrt := by
    exact_mod_cast (show 10 * (p : ℝ) < 7 * (X.sqrt : ℝ) by linarith)
  have hd : 20 * n < 20 * (p * q) + X.sqrt := by
    exact_mod_cast (show 20 * (n : ℝ) < 20 * ((p : ℝ) * q) + (X.sqrt : ℝ) by linarith)
  have he : n / p = q := Nat.div_eq_of_lt_le (by rw [mul_comm]; omega)
    (by rw [Nat.add_mul, one_mul, mul_comm q p]; omega)
  rw [mem_nearPrimes, he]
  exact ⟨⟨hpP, hqP, hpq, hlo, hupp, hm_nat, hd⟩, rfl⟩

/-- The full weight on the interval is bounded by the number of distinct
small primes, with only the two logarithmic weights as overhead. -/
theorem smoothedPrimeProducts_le_count {X n : ℕ} (hN : 3 ≤ X.sqrt)
    (hnI : n ∈ Finset.Icc X (2 * X)) {u : ℝ} (hu : u ∈ exceptionLogInterval X n) :
    smoothedPrimeProducts X.sqrt u ≤
      ((nearPrimes X n).card : ℝ) * (Real.log (4 * (X.sqrt : ℝ)))^2 := by
  exact gridProfile.products_le_count (n := n) (N := X.sqrt) (u := u) (nearPrimes X n)
    (fun _ hp _ hq => primeProductTerm_support hN hnI hu hp hq)

/-- The smoothed sum is identically zero on each exceptional endpoint's log interval,
uniformly over margins up to a quarter of `X.sqrt`. -/
theorem smoothedPrimeProducts_eq_zero_of_exception {X n h : ℕ} (hN : 3 ≤ X.sqrt)
    (hh : 4 * h ≤ X.sqrt) (hn : n ∈ dyadicExceptions X h)
    {u : ℝ} (hu : u ∈ exceptionLogInterval X n) :
    smoothedPrimeProducts X.sqrt u = 0 := by
  change (∑ p ∈ X.sqrt.primesLE, ∑ q ∈ (4 * X.sqrt).primesLE,
    primeProductTerm X.sqrt u p q) = 0
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
  by_contra hne
  have hm := (primeProductTerm_support hN (Finset.mem_filter.mp hn).1 hu hp hq hne).1
  simp [nearPrimes_empty_of_exception hh hn] at hm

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

theorem exp_mem_main_range {X n : ℕ} (hN : 100 ≤ X.sqrt)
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
  unfold smoothedPrimeMain ProductProfile.smoothedPrimeMain
  dsimp only [gridProfile]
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

abbrev primeProductEnergy := gridProfile.primeProductEnergy
abbrev PrimeProductEnergyBound := gridProfile.PrimeProductEnergyBound 5

theorem tendsto_nat_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.mpr (fun b ↦ ?_)
  filter_upwards [eventually_ge_atTop (b^2)] with X hX
  exact Nat.le_sqrt'.mpr hX

private theorem productDeficit_energy {X n : ℕ} (hN : 100 ≤ X.sqrt) {d : ℝ} (hd : 0 < d)
    (hgap : ∀ u ∈ exceptionLogInterval X n,
      (X.sqrt : ℝ) / d ≤ smoothedPrimeMain X.sqrt u - smoothedPrimeProducts X.sqrt u) :
    ENNReal.ofReal ((X.sqrt : ℝ) / (400 * d^2)) ≤
      ∫⁻ u in exceptionLogInterval X n,
        ENNReal.ofReal ((smoothedPrimeProducts X.sqrt u - smoothedPrimeMain X.sqrt u)^2) := by
  let N : ℝ := X.sqrt
  have hNp : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < X.sqrt by omega)
  calc
    ENNReal.ofReal (N / (400 * d^2)) =
        ∫⁻ _u in exceptionLogInterval X n, ENNReal.ofReal ((N / d)^2) := by
      rw [lintegral_const, Measure.restrict_apply_univ, volume_exceptionLogInterval]
      change _ = ENNReal.ofReal ((N / d)^2) * ENNReal.ofReal (1 / (400 * N))
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      rw [ae_restrict_iff' (by exact measurableSet_Ioc)]
      filter_upwards with u hu
      rw [sub_sq_comm]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hgap u hu) 2)

/-- One exceptional endpoint consumes at least a fixed positive multiple of `X.sqrt`
of the global square-integral budget. -/
theorem exceptionLogInterval_energy {X n h : ℕ} (hN : 100 ≤ X.sqrt)
    (hh : 4 * h ≤ X.sqrt) (hn : n ∈ dyadicExceptions X h)
    (hmain : ∀ u : ℝ, Real.exp u ∈ Icc (99 / 100 : ℝ) (21 / 10) →
      (X.sqrt : ℝ) / 30000 ≤ smoothedPrimeMain X.sqrt u) :
    ENNReal.ofReal ((X.sqrt : ℝ) / (400 * 30000^2)) ≤
      ∫⁻ u in exceptionLogInterval X n,
        ENNReal.ofReal ((smoothedPrimeProducts X.sqrt u - smoothedPrimeMain X.sqrt u)^2) := by
  apply productDeficit_energy hN (by norm_num : (0 : ℝ) < 30000)
  intro u hu
  rw [smoothedPrimeProducts_eq_zero_of_exception (by omega) hh hn hu, sub_zero]
  exact hmain u (exp_mem_main_range hN (Finset.mem_filter.mp hn).1 hu)

/-- Fewer than the required number of distinct smaller primes, with an
explicit threshold that avoids division by logarithms. -/
def thinAnchor (X n : ℕ) : Prop :=
  ((nearPrimes X n).card : ℝ) * (Real.log (4 * (X.sqrt : ℝ)))^2 ≤ (X.sqrt : ℝ) / 60000

theorem thinAnchor_of_empty {X n : ℕ} (h : nearPrimes X n = ∅) : thinAnchor X n := by
  rw [thinAnchor, h, Finset.card_empty, Nat.cast_zero, zero_mul]
  positivity

theorem thinAnchor_energy {X n : ℕ} (hN : 100 ≤ X.sqrt)
    (hnI : n ∈ Finset.Icc X (2 * X)) (ht : thinAnchor X n)
    (hmain : ∀ u : ℝ, Real.exp u ∈ Icc (99 / 100 : ℝ) (21 / 10) →
      (X.sqrt : ℝ) / 30000 ≤ smoothedPrimeMain X.sqrt u) :
    ENNReal.ofReal ((X.sqrt : ℝ) / (400 * 60000^2)) ≤
      ∫⁻ u in exceptionLogInterval X n,
        ENNReal.ofReal ((smoothedPrimeProducts X.sqrt u - smoothedPrimeMain X.sqrt u)^2) := by
  apply productDeficit_energy hN (by norm_num : (0 : ℝ) < 60000)
  intro u hu
  have hle := (smoothedPrimeProducts_le_count (by omega) hnI hu).trans ht
  linarith only [hle, hmain u (exp_mem_main_range hN hnI hu)]

/-- A count uniform over all separated families of bad anchors. -/
def SeparatedBudget (m : ℕ) (bad : ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc X (2 * X) →
    (∀ n ∈ S, bad X n) →
    (∀ m ∈ S, ∀ n ∈ S, m < n → m + (X.sqrt / 100 + 1) ≤ n) →
    (S.card : ℝ) ≤ C * (1 + Real.log X)^m

theorem separatedBudget_of_energy {m : ℕ} {bad : ℕ → ℕ → Prop} {φ : ProductProfile}
    (henergy : φ.PrimeProductEnergyBound m) {D : ℝ} (hD : 0 < D)
    (hloc : ∀ᶠ X : ℕ in atTop, ∀ n ∈ Finset.Icc X (2 * X), bad X n →
      ENNReal.ofReal ((X.sqrt : ℝ) / D) ≤ ∫⁻ u in exceptionLogInterval X n,
        ENNReal.ofReal ((φ.smoothedPrimeProducts X.sqrt u - φ.smoothedPrimeMain X.sqrt u) ^ 2)) :
    SeparatedBudget m bad := by
  obtain ⟨K, hK, henergy⟩ := henergy
  refine ⟨K * D, mul_pos hK hD, ?_⟩
  filter_upwards [tendsto_nat_sqrt_atTop.eventually henergy,
    hloc,
    eventually_ge_atTop (100^2 : ℕ)] with X hE hM hX
  intro S hI hS hgap
  let N : ℝ := X.sqrt
  have hN : 100 ≤ X.sqrt := Nat.le_sqrt'.mpr hX
  have hNp : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < X.sqrt by omega)
  have hdisj : (↑S : Set ℕ).PairwiseDisjoint (exceptionLogInterval X) := by
    intro m hm n hn hmn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact disjoint_exceptionLogInterval (by omega) (hI hm) (hI hn) (hgap m hm n hn hlt)
    · exact (disjoint_exceptionLogInterval (by omega) (hI hn) (hI hm) (hgap n hn m hm hlt)).symm
  have hsum : ENNReal.ofReal ((S.card : ℝ) * (N / D)) ≤ φ.primeProductEnergy X.sqrt := by
    calc
      ENNReal.ofReal ((S.card : ℝ) * (N / D)) = ∑ _n ∈ S, ENNReal.ofReal (N / D) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        simp
      _ ≤ ∑ n ∈ S, ∫⁻ u in exceptionLogInterval X n,
          ENNReal.ofReal ((φ.smoothedPrimeProducts X.sqrt u - φ.smoothedPrimeMain X.sqrt u)^2) :=
        Finset.sum_le_sum fun _ hn ↦ hM _ (hI hn) (hS _ hn)
      _ ≤ φ.primeProductEnergy X.sqrt := by
        rw [← lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by
    dsimp [N]; exact_mod_cast (show 1 ≤ X.sqrt by omega))
  have hbound : (S.card : ℝ) * (N / D) ≤ K * N * (1 + Real.log N)^m :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hsum.trans hE)
  have hcard : (S.card : ℝ) ≤ K * D * (1 + Real.log N)^m := by
    apply (le_of_mul_le_mul_right ?_ hNp)
    have h := (div_le_iff₀ hD).mp (show (S.card : ℝ) * N / D ≤
      K * N * (1 + Real.log N)^m by rw [mul_div_assoc]; exact hbound)
    linarith only [h, show K * N * (1 + Real.log N)^m * D =
      K * D * (1 + Real.log N)^m * N by ring]
  have hlog : Real.log N ≤ Real.log X :=
    Real.log_le_log hNp (by dsimp [N]; exact_mod_cast Nat.sqrt_le_self X)
  exact hcard.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1 + Real.log N ≤ 1 + Real.log X) m)
    (by positivity))

abbrev ThinAnchorBudget := SeparatedBudget 3 thinAnchor

theorem thinAnchorBudget_of_primeProductEnergy {m : ℕ}
    (henergy : gridProfile.PrimeProductEnergyBound m) : SeparatedBudget m thinAnchor := by
  apply separatedBudget_of_energy (φ := gridProfile) henergy
    (by norm_num : (0 : ℝ) < 400 * 60000^2)
  filter_upwards [tendsto_nat_sqrt_atTop.eventually eventually_smoothedPrimeMain_lower,
    eventually_ge_atTop (100^2 : ℕ)] with X hM hX n hn ht
  exact thinAnchor_energy (Nat.le_sqrt'.mpr hX) hn ht hM

/-- The square-integral bound controls any separated set of exceptions, uniformly
throughout the allowed range of margins. -/
theorem clusterBudget_of_primeProductEnergy (henergy : PrimeProductEnergyBound) :
    ClusterBudget := by
  obtain ⟨C, hC, h⟩ := thinAnchorBudget_of_primeProductEnergy henergy
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with X hX h hh S hS hgap
  exact hX S (fun _ hn => (Finset.mem_filter.mp (hS hn)).1)
    (fun _ hn => thinAnchor_of_empty (nearPrimes_empty_of_exception hh (hS hn))) hgap

abbrev smallPrimeDensity := gridProfile.smallPrimeDensity
abbrev smallPrimeFourierError := gridProfile.smallPrimeFourierError
abbrev largePrimeFourier := gridProfile.largePrimeFourier
abbrev SmallPrimeFourierBound := gridProfile.SmallPrimeFourierBound 2
abbrev LargePrimeMeanValueBound := gridProfile.LargePrimeMeanValueBound
abbrev windowFourier := gridProfile.windowFourier
abbrev primeProductFourierEnergyDensity := gridProfile.primeProductFourierEnergyDensity

theorem largePrimeMeanValueBound_of_dirichlet (hMV : LogDirichletMeanValue) :
    LargePrimeMeanValueBound :=
  gridProfile.largePrimeMeanValueBound_of_dirichlet hMV

theorem primeProductPlancherel {N : ℕ} (hN : 0 < N) :
    primeProductEnergy N = ∫⁻ ξ : ℝ, primeProductFourierEnergyDensity N ξ :=
  gridProfile.primeProductPlancherel hN

theorem primeProductEnergyBound_of_fourier
    (hA : SmallPrimeFourierBound) (hB : LargePrimeMeanValueBound) : PrimeProductEnergyBound :=
  gridProfile.primeProductEnergyBound_of_fourier (le_refl 2) hA hB

theorem clusterBudget_of_primeFourier
    (hA : SmallPrimeFourierBound) (hB : LargePrimeMeanValueBound) : ClusterBudget :=
  clusterBudget_of_primeProductEnergy (primeProductEnergyBound_of_fourier hA hB)

/-- Localization from the RH explicit-formula bound and the Dirichlet-polynomial
mean-value theorem. -/
theorem clusterBudget_of_explicitFormula_and_meanValue
    (hEF : SmallPrimeFourierBound) (hMV : LogDirichletMeanValue) : ClusterBudget :=
  clusterBudget_of_primeFourier hEF (largePrimeMeanValueBound_of_dirichlet hMV)

end LegendreConjecture.Erdos385
