module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing proper prime powers from the smoothed prime sum for Erdős 385. -/

public section

namespace LegendreConjecture.Erdos385

open Finset
open scoped ArithmeticFunction

/-- On weights of modulus at most one, deleting the proper prime powers up to
`N` costs at most `√N (log N)² / log 2`. -/
theorem norm_prime_sub_vonMangoldt_le (N : ℕ) (hN : 0 < N)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖(∑ p ∈ N.primesLE, (Real.log p : ℂ) * w p) -
      (∑ n ∈ Icc 1 N, (Λ n : ℂ) * w n)‖ ≤
        (Real.log 2)⁻¹ * Real.sqrt N * (Real.log N)^2 := by
  classical
  let I := Icc 1 N
  let P := I.filter Nat.Prime
  let S := I.filter fun n ↦ ¬ n.Prime ∧ IsPrimePow n
  have hP : N.primesLE = P := by
    ext p
    simp only [P, I, Nat.mem_primesLE, mem_filter, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
  have heq : (∑ p ∈ N.primesLE, (Real.log p : ℂ) * w p) -
      (∑ n ∈ I, (Λ n : ℂ) * w n) = -(∑ n ∈ S, (Λ n : ℂ) * w n) := by
    rw [hP, ← sum_filter_add_sum_filter_not I Nat.Prime]
    have hprime : (∑ p ∈ P, (Real.log p : ℂ) * w p) = ∑ p ∈ P, (Λ p : ℂ) * w p := by
      exact sum_congr rfl fun p hp ↦ by rw [ArithmeticFunction.vonMangoldt_apply_prime
        (mem_filter.mp hp).2]
    rw [hprime]
    change _ - (_ + _) = _
    rw [sub_add_eq_sub_sub, sub_self, zero_sub]
    congr 1
    symm
    apply sum_subset
    · intro n hn
      exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩
    · intro n hn hnS
      have hn' := mem_filter.mp hn
      have hn0 : Λ n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
        (fun hp ↦ hnS (mem_filter.mpr ⟨hn'.1, hn'.2, hp⟩))
      simp [hn0]
  let T := (Icc 1 N.sqrt) ×ˢ (Icc 1 (Nat.log 2 N))
  have hsubset : S ⊆ T.image (fun pk : ℕ × ℕ ↦ pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hnI, hnp, hpow⟩ := mem_filter.mp hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have hk₂ : 2 ≤ k := by
      have hne : k ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
      omega
    have hle := (mem_Icc.mp hnI).2
    have hpN : p ≤ N.sqrt := Nat.le_sqrt'.mpr
      ((Nat.pow_le_pow_right hp.pos hk₂).trans hle)
    have hkN : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp.two_le k).trans hle)
    exact mem_image.mpr ⟨(p, k), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos, hpN⟩, mem_Icc.mpr ⟨hk, hkN⟩⟩, rfl⟩
  have hcard : S.card ≤ N.sqrt * Nat.log 2 N := by
    refine ((card_le_card hsubset).trans card_image_le).trans ?_
    simp [T, Nat.card_Icc]
  have hsqrt : (N.sqrt : ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' N
  have hlog : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hN.ne')
  rw [heq, norm_neg]
  calc
    _ ≤ ∑ n ∈ S, ‖(Λ n : ℂ) * w n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, Real.log N := by
      apply sum_le_sum
      intro n hn
      have hnI := mem_Icc.mp (mem_filter.mp hn).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      refine (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hw n)).trans
        (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_))
      · exact_mod_cast hnI.1
      · exact_mod_cast hnI.2
    _ ≤ (Real.sqrt N * (Real.log N / Real.log 2)) * Real.log N := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((show (S.card : ℝ) ≤
        (N.sqrt : ℝ) * (Nat.log 2 N : ℝ) by exact_mod_cast hcard).trans
          (mul_le_mul hsqrt hlog (by positivity) (by positivity))) (Real.log_natCast_nonneg _)
    _ = _ := by ring

end LegendreConjecture.Erdos385
