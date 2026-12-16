module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing proper prime powers from the smoothed prime sum for Erdős 385. -/

public section

namespace LegendreConjecture.Erdos385

open Finset
open scoped ArithmeticFunction

/-- Removing proper prime powers costs their actual Mangoldt mass.
Chebyshev's bound saves one logarithm over counting powers trivially. -/
theorem norm_prime_sub_vonMangoldt_le_mass (N : ℕ)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖(∑ p ∈ N.primesLE, (Real.log p : ℂ) * w p) -
      (∑ n ∈ Icc 1 N, (Λ n : ℂ) * w n)‖ ≤
        Chebyshev.psi N - Chebyshev.theta N := by
  classical
  let I := Icc 1 N
  let P := I.filter Nat.Prime
  have hP : N.primesLE = P := by
    ext p
    simp only [P, I, Nat.mem_primesLE, mem_filter, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
  have hprime : (∑ p ∈ P, (Real.log p : ℂ) * w p) = ∑ p ∈ P, (Λ p : ℂ) * w p := by
    exact sum_congr rfl fun p hp ↦ by rw [ArithmeticFunction.vonMangoldt_apply_prime
      (mem_filter.mp hp).2]
  rw [hP, hprime, ← sum_filter_add_sum_filter_not I Nat.Prime, sub_add_eq_sub_sub, sub_self,
    zero_sub, norm_neg]
  have hi : Ioc 0 N = I := by ext n; simp [I, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, hi]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n hn
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hw n)

/-- Removing proper prime powers costs their actual Mangoldt mass.
Chebyshev's bound saves one logarithm over counting powers trivially. -/
theorem norm_prime_sub_vonMangoldt_le_log (N : ℕ) (hN : 0 < N)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖(∑ p ∈ N.primesLE, (Real.log p : ℂ) * w p) -
      (∑ n ∈ Icc 1 N, (Λ n : ℂ) * w n)‖ ≤
        2 * Real.sqrt N * Real.log N := by
  exact (norm_prime_sub_vonMangoldt_le_mass N w hw).trans
    (Chebyshev.psi_sub_theta_le (x := N) (by exact_mod_cast hN))

/-- The original two-logarithm estimate, with its explicit constant. -/
theorem norm_prime_sub_vonMangoldt_le (N : ℕ) (hN : 0 < N)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖(∑ p ∈ N.primesLE, (Real.log p : ℂ) * w p) -
      (∑ n ∈ Icc 1 N, (Λ n : ℂ) * w n)‖ ≤
        (Real.log 2)⁻¹ * Real.sqrt N * (Real.log N)^2 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hn : 4 ≤ N
  · have hlog : 2 * Real.log 2 ≤ Real.log N := by
      have := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2)
        (show (2 : ℝ) ^ 2 ≤ N by norm_num; exact_mod_cast hn)
      rw [Real.log_pow] at this
      simpa using this
    refine (norm_prime_sub_vonMangoldt_le_log N hN w hw).trans ?_
    have hq := mul_le_mul_of_nonneg_right hlog
      (mul_nonneg (Real.sqrt_nonneg N) (Real.log_natCast_nonneg N))
    field_simp
    nlinarith
  refine (norm_prime_sub_vonMangoldt_le_mass N w hw).trans ?_
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  have hz : ∀ n ∈ (Ioc 0 N).filter (fun n => ¬n.Prime), Λ n = 0 := by
    intro n hn'
    obtain ⟨hn', hp⟩ := mem_filter.mp hn'
    rw [mem_Ioc] at hn'
    have : n ≤ 3 := by omega
    interval_cases n <;> norm_num at *
  rw [sum_eq_zero hz]
  positivity

end LegendreConjecture.Erdos385
