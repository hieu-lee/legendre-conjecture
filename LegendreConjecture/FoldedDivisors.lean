module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
# Complementary divisor weights in a square interval

Pairing each divisor with its cofactor recovers the von Mangoldt weight from
the divisors up to the square root when the Möbius function is negative.
-/

public section

namespace LegendreConjecture

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The logarithmic Möbius weight from divisors at most the left square root. -/
@[expose] noncomputable def halfLogWeight (n m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors with d ≤ n, (μ d : ℝ) * (Real.log m / 2 - Real.log d)

private theorem moebius_log_divisor_sum {m : ℕ} (hm : m ≠ 1) (c : ℝ) :
    ∑ d ∈ m.divisors, (μ d : ℝ) * (c - Real.log d) = vonMangoldt m := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, ← Int.cast_sum, ← coe_zeta_mul_apply,
    coe_zeta_mul_moebius, one_apply_ne hm]
  have hs := sum_moebius_mul_log_eq (n := m)
  simpa only [Int.cast_zero, zero_mul, zero_sub, neg_neg, ArithmeticFunction.log_apply] using
    congrArg Neg.neg hs

/-- For a squarefree number with an odd number of prime factors, the small
divisors account for exactly half of its von Mangoldt weight. -/
theorem two_mul_halfLogWeight_of_moebius_neg {n m : ℕ}
    (hm : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) (hμ : μ m = -1) :
    2 * halfLogWeight n m = vonMangoldt m := by
  have hm0 : m ≠ 0 := (Nat.zero_lt_of_lt hm.1).ne'
  have hm1 : m ≠ 1 := by rintro rfl; simp at hμ
  have hsf := moebius_ne_zero_iff_squarefree.mp (by omega : μ m ≠ 0)
  let w (d : ℕ) : ℝ := (μ d : ℝ) * (Real.log m / 2 - Real.log d)
  let s (d : ℕ) := if d ≤ n then w d else 0
  have hpair (d : ℕ) (hd : d ∈ m.divisors) : s d + s (m / d) = w d := by
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hprod := Nat.mul_div_cancel' hdvd
    have hmul := isMultiplicative_moebius.map_mul_of_coprime
      (Nat.coprime_of_squarefree_mul (by rwa [hprod] : Squarefree (d * (m / d))))
    have hμ' : μ d * μ (m / d) = -1 := hmul.symm.trans (by rwa [hprod])
    have hsign : μ (m / d) = -μ d := by
      rcases moebius_eq_or d with h | h | h <;> rw [h] at hμ' ⊢ <;> omega
    have hw : w (m / d) = w d := by
      dsimp [w]
      rw [hsign, Nat.cast_div hdvd (by exact_mod_cast hd0.ne' : (d : ℝ) ≠ 0),
        Real.log_div (by exact_mod_cast hm0) (by exact_mod_cast hd0.ne'), Int.cast_neg]
      ring
    by_cases hsmall : d ≤ n
    · have hlarge : ¬m / d ≤ n := by
        intro h
        have hle := Nat.mul_le_mul hsmall h
        rw [hprod] at hle
        nlinarith only [hle, hm.1]
      simp [s, hsmall, hlarge]
    · have hsmall' : m / d ≤ n := by
        by_contra! hlarge
        have hle := Nat.mul_le_mul (show n + 1 ≤ d by omega)
          (show n + 1 ≤ m / d by omega)
        rw [hprod] at hle
        nlinarith only [hle, hm.2]
      simp [s, hsmall, hsmall', hw]
  have hsum := sum_congr rfl hpair
  rw [sum_add_distrib, Nat.sum_div_divisors] at hsum
  rw [halfLogWeight, sum_filter]
  change 2 * ∑ d ∈ m.divisors, s d = vonMangoldt m
  rw [two_mul, hsum]
  exact moebius_log_divisor_sum hm1 _

/-- If a composite in the interval has a prime factor beyond the square root,
its logarithmic weight is the von Mangoldt weight of the complementary factor. -/
theorem halfLogWeight_mul_large_prime {n a q : ℕ} (ha : 1 < a) (hq : q.Prime)
    (hnq : n < q) (hm : a * q < (n + 1) ^ 2) :
    halfLogWeight n (a * q) = vonMangoldt a := by
  have han : a ≤ n := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul h hnq, hm]
  have hdiv : (a * q).divisors.filter (· ≤ n) = a.divisors := by
    ext d
    constructor
    · intro h
      obtain ⟨hd, hdn⟩ := mem_filter.mp h
      have hd0 := Nat.pos_of_mem_divisors hd
      have hcop := hq.coprime_iff_not_dvd.mpr
        (fun h ↦ (Nat.le_of_dvd hd0 h).not_gt (hdn.trans_lt hnq))
      exact Nat.mem_divisors.mpr ⟨hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mem_divisors hd),
        by omega⟩
    · intro hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hd) _, Nat.mul_ne_zero (by omega) hq.ne_zero⟩,
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans han⟩
  rw [halfLogWeight, hdiv]
  exact moebius_log_divisor_sum (by omega) _

/-- The total logarithmic weight from the negative Möbius class is exactly half
the sum of logarithms of primes in the open square interval. -/
theorem two_mul_sum_halfLogWeight_neg (n : ℕ) :
    2 * ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2) with μ m = -1, halfLogWeight n m =
      ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2) with m.Prime, Real.log m := by
  rw [sum_filter, sum_filter, mul_sum]
  apply sum_congr rfl
  intro m hm
  have hmem : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) := mem_Ioo.mp hm
  by_cases hp : m.Prime
  · rw [ite_eq_left hp, ite_eq_left (moebius_apply_prime hp),
      two_mul_halfLogWeight_of_moebius_neg hmem (moebius_apply_prime hp),
      vonMangoldt_apply_prime hp]
  · rw [ite_eq_right hp]
    by_cases hμ : μ m = -1
    · rw [ite_eq_left hμ, two_mul_halfLogWeight_of_moebius_neg hmem hμ]
      by_contra h
      have hz := moebius_apply_isPrimePow_not_prime (vonMangoldt_ne_zero_iff.mp h) hp
      omega
    · rw [ite_eq_right hμ, mul_zero]

/-- A rational product certifies the sign of the logarithmic divisor weight. -/
theorem two_mul_halfLogWeight_eq_log_prod (n : ℕ) {m : ℕ} (hm : 0 < m) :
    2 * halfLogWeight n m =
      Real.log (((∏ d ∈ Icc 1 n with d ∣ m, ((m : ℚ) / d ^ 2) ^ (μ d)) : ℚ) : ℝ) := by
  have hdiv : m.divisors.filter (· ≤ n) = (Icc 1 n).filter (· ∣ m) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, hn⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm, hn⟩, hd⟩
    · rintro ⟨⟨_, hn⟩, hd⟩
      exact ⟨⟨hd, hm.ne'⟩, hn⟩
  rw [halfLogWeight, hdiv, mul_sum, Rat.cast_prod, Real.log_prod]
  · apply sum_congr rfl
    intro d hd
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    push_cast
    rw [Real.log_zpow, Real.log_div (by positivity) (by positivity), Real.log_pow]
    ring
  · intro d hd
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    positivity

attribute [local irreducible] halfLogWeight

/-- A six-prime smooth composite contributes strictly positive weight in the interval
with left square root 1271. -/
theorem halfLogWeight_six_prime_example :
    0 < halfLogWeight 1271 1616615 ∧ μ 1616615 = 1 ∧
      1616615 ∈ Set.Ioo (1271 ^ 2 : ℕ) (1272 ^ 2) ∧
      (1616615 : ℕ).primeFactors = {5, 7, 11, 13, 17, 19} := by
  have hprod :
      (∏ d ∈ Icc 1 1271 with d ∣ 1616615, (((1616615 : ℕ) : ℚ) / d ^ 2) ^ (μ d)) =
        9785166015625 / 104329 := by decide +kernel
  have heq := two_mul_halfLogWeight_eq_log_prod 1271 (m := 1616615) (by decide)
  rw [hprod] at heq
  have hpos := Real.log_pos (by norm_num : 1 < ((9785166015625 / 104329 : ℚ) : ℝ))
  have hw : 0 < 2 * halfLogWeight 1271 1616615 := by
    rw [heq]
    exact hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact pos_of_mul_pos_right (a := (2 : ℝ)) (b := halfLogWeight 1271 1616615) hw (by norm_num)
  · decide +kernel
  · norm_num [Set.mem_Ioo]
  · decide +kernel

end LegendreConjecture

/-- info: 'LegendreConjecture.two_mul_sum_halfLogWeight_neg' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.two_mul_sum_halfLogWeight_neg

/-- info: 'LegendreConjecture.halfLogWeight_six_prime_example' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.halfLogWeight_six_prime_example
