module

public import LegendreConjecture.Basic
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Prime counts averaged over consecutive-square intervals

Summing the counts over `a * N ≤ n < b * N` telescopes. The prime number theorem
then gives the asymptotic total and a lower bound for at least one interval in the block.
-/

public section

namespace LegendreConjecture

open Filter Finset Topology
open scoped Nat.Prime

/-- The open square intervals partition the primes between the two outer squares. -/
theorem sum_card_primesBetweenSquares {A B : ℕ} (h : A ≤ B) :
    ∑ n ∈ Ico A B, ((primesBetweenSquares n).card : ℝ) =
      (π (B ^ 2) : ℝ) - π (A ^ 2) := by
  simp_rw [card_primesBetweenSquares,
    Nat.cast_sub (Nat.monotone_primeCounting (Nat.pow_le_pow_left (Nat.le_succ _) 2))]
  exact sum_Ico_sub (fun i : ℕ ↦ (π (i ^ 2) : ℝ)) h

private theorem tendsto_primeCounting_scaled_square {a : ℕ} (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦ (π ((a * N) ^ 2) : ℝ) * Real.log N / (N : ℝ) ^ 2)
      atTop (𝓝 ((a : ℝ) ^ 2 / 2)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hX : Tendsto (fun N : ℕ ↦ (((a * N) ^ 2 : ℕ) : ℝ)) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha')
  have hP := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
  have hcount : Tendsto (fun N : ℕ ↦ (π ((a * N) ^ 2) : ℝ) *
      Real.log ((a : ℝ) * N) * 2 / ((a : ℝ) * N) ^ 2) atTop (𝓝 1) := by
    have h := hP.comp hX
    simp only [Function.comp_def, Pi.div_apply, Nat.floor_natCast] at h
    simpa [Real.log_pow, div_div_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using h
  have hlog : Tendsto (fun N : ℕ ↦ 1 + Real.log a / Real.log N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log a)).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hlim := (hcount.div hlog one_ne_zero).mul_const ((a : ℝ) ^ 2 / 2)
  simp only [div_one, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN := Real.log_pos hN'
  have hlogprod : 0 < Real.log a + Real.log N := by
    linarith [Real.log_natCast_nonneg a]
  simp only [Pi.div_apply, Real.log_mul ha'.ne' (show (N : ℝ) ≠ 0 by positivity)]
  field_simp
  ring

/-- The total over `[aN, bN)`, normalized by `N² / log N`, tends to `(b² - a²) / 2`. -/
theorem tendsto_sum_card_primesBetweenSquares {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Ico (a * N) (b * N), ((primesBetweenSquares n).card : ℝ)) *
        Real.log N / (N : ℝ) ^ 2) atTop (𝓝 (((b : ℝ) ^ 2 - (a : ℝ) ^ 2) / 2)) := by
  simpa only [sum_card_primesBetweenSquares (Nat.mul_le_mul_right _ hab), sub_mul, sub_div]
    using (tendsto_primeCounting_scaled_square (ha.trans_le hab)).sub
      (tendsto_primeCounting_scaled_square ha)

/-- For each `c < 3/2`, every sufficiently large block `N ≤ n < 2N` has a square interval
containing more than `c N / log N` primes. -/
theorem eventually_exists_many_primes_between_squares {c : ℝ} (hc : c < 3 / 2) :
    ∀ᶠ N : ℕ in atTop, ∃ n ∈ Ico N (2 * N),
      c * N / Real.log N < (primesBetweenSquares n).card := by
  have h := tendsto_sum_card_primesBetweenSquares (a := 1) (b := 2) (by decide) (by decide)
  norm_num at h
  filter_upwards [h.eventually_const_lt hc, eventually_gt_atTop 1] with N hsum hN
  apply exists_lt_of_sum_lt (f := fun _ ↦ c * N / Real.log N)
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN := Real.log_pos hN'
  rw [sum_const, Nat.card_Ico, show 2 * N - N = N by omega, nsmul_eq_mul]
  rw [lt_div_iff₀ (by positivity)] at hsum
  rw [← mul_div_assoc, div_lt_iff₀ hlogN]
  linarith only [hsum]

end LegendreConjecture

/-- info: 'LegendreConjecture.tendsto_sum_card_primesBetweenSquares' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.tendsto_sum_card_primesBetweenSquares

/-- info: 'LegendreConjecture.eventually_exists_many_primes_between_squares' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.eventually_exists_many_primes_between_squares
