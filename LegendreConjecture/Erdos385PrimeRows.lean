module

public import LegendreConjecture.Erdos385Lag
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A matching across a whole family of shifted windows

All active pairs, even from different windows at one grid start, can be
recovered by division at the same right endpoint. We integrate the signed
discrepancy separately for each larger prime.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Finset Filter MeasureTheory
open scoped ENNReal

theorem shifted_mem_dyadic {X a s : ℕ} (ha : a ∈ innerStarts X)
    (hs : s ≤ gridStep X) : a + s ∈ Icc X (2 * X) := by
  have h₁ := mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1
  have h₂ := (mem_filter.mp ha).2
  exact mem_Icc.mpr (by omega)

/-- The same division map recovers both partners throughout the shift range. -/
theorem nearPrime_partners {X a b p : ℕ} (hb : b ∈ Icc a (a + gridStep X))
    (hp : p ∈ nearPrimes X b) :
    (a + gridStep X) / p = b / p ∧ (a + gridStep X) / (b / p) = p := by
  obtain ⟨_, _, hpq, hlo, _, hm, hu⟩ := mem_nearPrimes.mp hp
  rw [mem_Icc] at hb
  unfold gridStep at *
  constructor
  · apply Nat.div_eq_of_lt_le
    · rw [mul_comm]
      omega
    · rw [add_mul, one_mul, mul_comm (b / p)]
      omega
  · exact Nat.div_eq_of_lt_le (by omega) (by rw [add_mul, one_mul]; omega)

theorem nearPrime_matching {X a b c p r : ℕ}
    (hb : b ∈ Icc a (a + gridStep X)) (hc : c ∈ Icc a (a + gridStep X))
    (hp : p ∈ nearPrimes X b) (hr : r ∈ nearPrimes X c)
    (he : p = r ∨ p = c / r ∨ b / p = r ∨ b / p = c / r) :
    p = r ∧ b / p = c / r := by
  obtain ⟨hp', hq'⟩ := nearPrime_partners hb hp
  obtain ⟨hr', ht'⟩ := nearPrime_partners hc hr
  have hl := (mem_nearPrimes.mp hp).2.2.1
  have hu := (mem_nearPrimes.mp hr).2.2.1
  rcases he with he | he | he | he
  · exact ⟨he, hp'.symm.trans ((congrArg ((a + gridStep X) / ·) he).trans hr')⟩
  · have := hp'.symm.trans ((congrArg ((a + gridStep X) / ·) he).trans ht')
    omega
  · have := hq'.symm.trans ((congrArg ((a + gridStep X) / ·) he).trans hr')
    omega
  · exact ⟨hq'.symm.trans ((congrArg ((a + gridStep X) / ·) he).trans ht'), he⟩

/-- Pairs active at the two lags have four different cross-window labels. -/
theorem nearPrime_lag_disjoint {X a s p r : ℕ} (hs : allowedLag X s)
    (hp : p ∈ nearPrimes X a) (hr : r ∈ nearPrimes X (a + s)) :
    p ≠ r ∧ p ≠ (a + s) / r ∧ a / p ≠ r ∧ a / p ≠ (a + s) / r := by
  obtain ⟨hs, hs'⟩ := hs
  rw [← not_or, ← not_or, ← not_or]
  intro he
  rcases nearPrime_matching (a := a) (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) hp hr he
    with ⟨rfl, hq⟩
  have h₁ := (mem_nearPrimes.mp hp).2.2.2.2.2.1
  have h₂ := (mem_nearPrimes.mp hr).2.2.2.2.2.2
  rw [← hq] at h₂
  omega

/-- The integrand for the main term of one larger prime. -/
def rowKernel (N q : ℕ) (u r : ℝ) : ℝ :=
  let t := Real.exp (u - Real.log ((q : ℝ) / N) - r / N)
  t * gridProfile.small t * gridProfile.window r

def rowMain (N q : ℕ) (u : ℝ) : ℝ :=
  (Real.log q * gridProfile.large ((q : ℝ) / N)) *
    ∫ r in Set.Icc (0 : ℝ) (1 / 100), rowKernel N q u r

def rowProducts (N q : ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ N.primesLE, primeProductTerm N u p q

def primeRow (X a q : ℕ) : ℝ :=
  ∫ u in exceptionLogInterval X a, rowMain X.sqrt q u - rowProducts X.sqrt q u

def signedDeficit (X a : ℕ) : ℝ :=
  ∑ q ∈ (4 * X.sqrt).primesLE, primeRow X a q

theorem rowMain_continuous (N q : ℕ) : Continuous (rowMain N q) := by
  have h : Continuous (rowKernel N q).uncurry := by
    unfold Function.uncurry rowKernel
    have h₁ := gridProfile.small.continuous
    have h₂ := gridProfile.window.continuous
    fun_prop
  exact continuous_const.mul (continuous_parametric_integral_of_continuous h isCompact_Icc)

theorem rowProducts_continuous (N q : ℕ) : Continuous (rowProducts N q) := by
  unfold rowProducts primeProductTerm ProductProfile.primeProductTerm
  have h := gridProfile.window.continuous
  fun_prop

theorem row_sum_eq (N : ℕ) (u : ℝ) :
    (∑ q ∈ (4 * N).primesLE, (rowMain N q u - rowProducts N q u)) =
      smoothedPrimeMain N u - smoothedPrimeProducts N u := by
  rw [sum_sub_distrib]
  unfold rowProducts
  rw [sum_comm (s := (4 * N).primesLE)]
  rfl

theorem signedDeficit_eq (X a : ℕ) :
    signedDeficit X a = ∫ u in exceptionLogInterval X a,
      smoothedPrimeMain X.sqrt u - smoothedPrimeProducts X.sqrt u := by
  simp_rw [← row_sum_eq]
  exact (integral_finsetSum _ fun q _ =>
    ((rowMain_continuous _ q).sub (rowProducts_continuous _ q)).integrableOn_Ioc).symm

theorem gridDeficit_continuous (N : ℕ) :
    Continuous (fun u => smoothedPrimeMain N u - smoothedPrimeProducts N u) := by
  simp_rw [← row_sum_eq]
  exact continuous_finsetSum _ fun q _ => (rowMain_continuous _ q).sub (rowProducts_continuous _ q)

private theorem rowKernel_le (N q : ℕ) (u r : ℝ) : |rowKernel N q u r| ≤ 1 := by
  let t := Real.exp (u - Real.log ((q : ℝ) / N) - r / N)
  change |t * gridProfile.small t * gridProfile.window r| ≤ 1
  by_cases h : gridProfile.small t = 0
  · simp [h]
  have ht := (gridProfile.small_support h).2
  have htp : 0 ≤ t := (Real.exp_pos _).le
  have hp := mul_nonneg htp (gridProfile.small.nonneg (x := t))
  rw [abs_of_nonneg (mul_nonneg hp gridProfile.window.nonneg)]
  exact (mul_le_of_le_one_right hp gridProfile.window.le_one).trans
    ((mul_le_of_le_one_right htp gridProfile.small.le_one).trans ht.le)

private theorem rowMain_le {N q : ℕ} (hq : q ∈ (4 * N).primesLE) (u : ℝ) :
    |rowMain N q u| ≤ Real.log (4 * (N : ℝ)) := by
  obtain ⟨hqN, hp⟩ := Nat.mem_primesLE.mp hq
  have hl := Real.log_nonneg (show 1 ≤ (q : ℝ) by exact_mod_cast hp.one_lt.le)
  have hb : Real.log q ≤ Real.log (4 * (N : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hqN)
  have hi : |∫ r in Set.Icc (0 : ℝ) (1 / 100), rowKernel N q u r| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      (fun r _ => by rw [Real.norm_eq_abs]; exact rowKernel_le N q u r)).trans ?_
    rw [Real.volume_real_Icc]
    norm_num
  rw [rowMain, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans (by
    rw [abs_of_nonneg (mul_nonneg hl gridProfile.large_nonneg)]
    exact (mul_le_of_le_one_right hl gridProfile.large_le).trans hb)

theorem active_pair {X a p q : ℕ} (hN : 3 ≤ X.sqrt) (ha : a ∈ Icc X (2 * X))
    {u : ℝ} (hu : u ∈ exceptionLogInterval X a) (hp : p ∈ X.sqrt.primesLE)
    (hq : q ∈ (4 * X.sqrt).primesLE) (hne : primeProductTerm X.sqrt u p q ≠ 0) :
    p ∈ nearPrimes X a ∧ a / p = q ∧ a / q = p := by
  obtain ⟨hn, he⟩ := primeProductTerm_support hN ha hu hp hq hne
  refine ⟨hn, he, ?_⟩
  rw [← he]
  obtain ⟨_, _, hpq, hlo, _, hm, hu'⟩ := mem_nearPrimes.mp hn
  exact Nat.div_eq_of_lt_le hm.le (by rw [add_mul, one_mul]; omega)

private theorem rowProducts_le {X a q : ℕ} (hN : 3 ≤ X.sqrt) (ha : a ∈ Icc X (2 * X))
    {u : ℝ} (hu : u ∈ exceptionLogInterval X a) (hq : q ∈ (4 * X.sqrt).primesLE) :
    |rowProducts X.sqrt q u| ≤ Real.log (4 * (X.sqrt : ℝ)) ^ 2 := by
  have hz (p : ℕ) (hp : p ∈ X.sqrt.primesLE) (hne : p ≠ a / q) :
      primeProductTerm X.sqrt u p q = 0 := by
    by_contra h
    exact hne (active_pair hN ha hu hp hq h).2.2.symm
  unfold rowProducts
  by_cases hp : a / q ∈ X.sqrt.primesLE
  · rw [sum_eq_single_of_mem _ hp hz, abs_of_nonneg]
    · exact gridProfile.primeProductTerm_le u hp hq
    · have hp' := Real.log_nonneg (show 1 ≤ ((a / q : ℕ) : ℝ) by
        exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
      have hq' := Real.log_nonneg (show 1 ≤ (q : ℝ) by
        exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_lt.le)
      exact mul_nonneg (mul_nonneg (mul_nonneg hp' gridProfile.small.nonneg)
        (mul_nonneg hq' gridProfile.large_nonneg)) gridProfile.window.nonneg
  · rw [sum_eq_zero fun p hp' => hz p hp' (by rintro rfl; exact hp hp'), abs_zero]
    exact sq_nonneg _

theorem volume_real_exceptionLogInterval (X a : ℕ) :
    volume.real (exceptionLogInterval X a) = 1 / (400 * (X.sqrt : ℝ)) := by
  rw [measureReal_def, volume_exceptionLogInterval, ENNReal.toReal_ofReal (by positivity)]

theorem primeRow_le {X a q : ℕ} (hN : 3 ≤ X.sqrt) (ha : a ∈ Icc X (2 * X))
    (hq : q ∈ (4 * X.sqrt).primesLE) :
    |primeRow X a q| ≤ (1 + Real.log (4 * (X.sqrt : ℝ)))^2 / (400 * X.sqrt) := by
  have hl : 0 ≤ Real.log (4 * (X.sqrt : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * X.sqrt by omega))
  rw [primeRow, ← Real.norm_eq_abs, div_eq_mul_one_div, ← volume_real_exceptionLogInterval X a]
  apply norm_setIntegral_le_of_norm_le_const (by rw [volume_exceptionLogInterval]; exact
    ENNReal.ofReal_lt_top)
  intro u hu
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  linarith [rowMain_le hq u, rowProducts_le hN ha hu hq, sq_nonneg (Real.log (4 * (X.sqrt : ℝ)))]

/-- A bound for the sum of squared row integrals at one anchor. -/
def rowBudget (N : ℕ) : ℝ := (1 + Real.log (4 * (N : ℝ)))^4 / N

theorem sum_primeRow_sq_le {X a : ℕ} (hN : 3 ≤ X.sqrt) (ha : a ∈ Icc X (2 * X)) :
    ∑ q ∈ (4 * X.sqrt).primesLE, primeRow X a q ^ 2 ≤ rowBudget X.sqrt := by
  let N := X.sqrt
  let L := 1 + Real.log (4 * (N : ℝ))
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
  have hc : ((4 * N).primesLE.card : ℝ) ≤ 5 * N := by
    have h := card_le_card (filter_subset Nat.Prime (range (4 * N + 1)))
    rw [card_range] at h
    have h₁ : 3 ≤ N := hN
    exact_mod_cast (show (4 * N).primesLE.card ≤ 5 * N from h.trans (by omega))
  calc
    _ ≤ (4 * N).primesLE.card • (L^2 / (400 * N))^2 := by
      apply sum_le_card_nsmul
      intro q hq
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (primeRow_le hN ha hq) _
    _ ≤ 5 * (N : ℝ) * (L^2 / (400 * N))^2 := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ ≤ L^4 / N := by
      field_simp
      nlinarith [show 0 ≤ L^4 by positivity]

end LegendreConjecture.Erdos385
