module

public import LegendreConjecture.IntervalSieve
public import LegendreConjecture.FoldedDivisors
import Mathlib.Data.Nat.Factorization.Root

/-!
# Sifting the squarefree part of the folded weight

Möbius inversion gives exact floor sums on multiples of any prescribed modulus.
Within a square interval each cofactor has at most one square multiple.
-/

public section

namespace LegendreConjecture

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem floorRoot_two_eq_one_iff (m : ℕ) :
    Nat.floorRoot 2 m = 1 ↔ Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp hp2
    have hd := Nat.pow_dvd_iff_dvd_floorRoot.mp (by simpa [sq] using hp2 : p ^ 2 ∣ m)
    rw [h] at hd
    exact hp.not_dvd_one hd
  · intro h
    by_contra hh
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hh
    apply h p hp
    simpa [sq] using Nat.pow_dvd_iff_dvd_floorRoot.mpr hd

/-- Möbius inversion detects squarefreeness using only indices up to the lower square root. -/
theorem squarefree_indicator_in_square_interval {n m : ℕ} (hm0 : 0 < m)
    (hm : m < (n + 1) ^ 2) :
    (if Squarefree m then (1 : ℤ) else 0) =
      ∑ k ∈ Icc 1 n with k ^ 2 ∣ m, μ k := by
  let r := Nat.floorRoot 2 m
  have hr0 : r ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hm0.ne'⟩
  have hrn : r ≤ n := by
    have hle := Nat.le_of_dvd hm0 (Nat.floorRoot_pow_dvd (n := 2) (a := m))
    change r ^ 2 ≤ m at hle
    by_contra! h
    nlinarith only [Nat.pow_le_pow_left h 2, hle, hm]
  have hs : (Icc 1 n).filter (fun k : ℕ ↦ k ^ 2 ∣ m) = r.divisors := by
    ext k
    simp only [mem_filter, mem_Icc, Nat.pow_dvd_iff_dvd_floorRoot, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hr0⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hr0),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) h).trans hrn⟩, h⟩
  rw [hs, ← coe_zeta_mul_apply, coe_zeta_mul_moebius, ArithmeticFunction.one_apply]
  simp only [r, floorRoot_two_eq_one_iff]

/-- Squaring the sieve modulus and counting joint divisibility gives an exact
double floor sum for each truncated divisor weight on the squarefree subsequence. -/
theorem squarefree_truncated_divisor_sum_on_multiples (n H : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) with Squarefree m ∧ H ∣ m,
      ∑ d ∈ Icc 1 n with d ∣ m, f d) =
      ∑ k ∈ Icc 1 n, (μ k : ℝ) * ∑ d ∈ Icc 1 n, f d *
        ((((n ^ 2 + 2 * n) / Nat.lcm d (Nat.lcm H (k ^ 2)) : ℕ) : ℝ) -
          ((n ^ 2 / Nat.lcm d (Nat.lcm H (k ^ 2)) : ℕ) : ℝ)) := by
  let J := Ioc (n ^ 2) (n ^ 2 + 2 * n)
  let K := Icc 1 n
  let w (m : ℕ) := ∑ d ∈ K with d ∣ m, f d
  change (∑ m ∈ J with Squarefree m ∧ H ∣ m, w m) = _
  rw [sum_filter]
  calc
    _ = ∑ m ∈ J, ∑ k ∈ K, (μ k : ℝ) * (if Nat.lcm H (k ^ 2) ∣ m then w m else 0) := by
      apply sum_congr rfl
      intro m hm
      have hmem := mem_Ioc.mp hm
      have hind := squarefree_indicator_in_square_interval (n := n) (m := m)
        (by omega) (by nlinarith only [hmem.2])
      have hindR : (if Squarefree m then (1 : ℝ) else 0) =
          ∑ k ∈ K with k ^ 2 ∣ m, (μ k : ℝ) := by exact_mod_cast hind
      by_cases hH : H ∣ m
      · simp only [hH, and_true, Nat.lcm_dvd_iff, true_and]
        simp_rw [mul_ite, mul_zero, ← sum_filter]
        rw [← sum_mul, ← hindR]
        split_ifs <;> simp
      · simp [hH, Nat.lcm_dvd_iff]
    _ = ∑ k ∈ K, (μ k : ℝ) * ∑ d ∈ K, f d *
        (((J.filter (Nat.lcm d (Nat.lcm H (k ^ 2)) ∣ ·)).card : ℝ)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← mul_sum]
      congr 1
      calc
        (∑ m ∈ J, if Nat.lcm H (k ^ 2) ∣ m then w m else 0) =
            ∑ m ∈ J, ∑ d ∈ K, if Nat.lcm d (Nat.lcm H (k ^ 2)) ∣ m then f d else 0 := by
          apply sum_congr rfl
          intro m _
          by_cases hm : Nat.lcm H (k ^ 2) ∣ m
          · simp only [Nat.lcm_dvd_iff] at hm ⊢
            simp [w, hm, sum_filter]
          · simp only [Nat.lcm_dvd_iff] at hm ⊢
            simp [hm]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro d _
          rw [← sum_filter]
          simp [mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro k _
      congr 1
      apply sum_congr rfl
      intro d _
      congr 1
      exact_mod_cast multiples_in_interval (Nat.le_add_right (n ^ 2) (2 * n))
        (Nat.lcm d (Nat.lcm H (k ^ 2)))

/-- The unrestricted squarefree folded sum is the case of modulus one. -/
theorem squarefree_truncated_divisor_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) with Squarefree m,
      ∑ d ∈ Icc 1 n with d ∣ m, f d) =
      ∑ k ∈ Icc 1 n, (μ k : ℝ) * ∑ d ∈ Icc 1 n, f d *
        ((((n ^ 2 + 2 * n) / Nat.lcm d (k ^ 2) : ℕ) : ℝ) -
          ((n ^ 2 / Nat.lcm d (k ^ 2) : ℕ) : ℝ)) := by
  simpa using squarefree_truncated_divisor_sum_on_multiples n 1 f



private theorem square_factor_unique {n j k l : ℕ} (hj : 1 ≤ j)
    (hk : n ^ 2 < k ^ 2 * j) (hl : l ^ 2 * j ≤ n ^ 2 + 2 * n) (hkl : k < l) :
    False := by
  have hnj : n < k * j := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 2
    have hmul := Nat.mul_le_mul_left (k ^ 2 * j) hj
    nlinarith only [hk, hpow, hmul]
  have hpow := Nat.mul_le_mul_right j (Nat.pow_le_pow_left hkl 2)
  nlinarith only [hk, hl, hpow, hnj, hj]

/-- Each possible cofactor occurs at most once among square divisors whose
roots exceed the cutoff. This counts pairs, including repeated counts of one
integer when it has several square divisors. -/
theorem large_square_pairs_card_le (n M : ℕ) :
    #{z ∈ (Icc (M + 1) n) ×ˢ (Icc 1 (n ^ 2 + 2 * n)) |
      n ^ 2 < z.1 ^ 2 * z.2 ∧ z.1 ^ 2 * z.2 ≤ n ^ 2 + 2 * n}
        ≤ (n ^ 2 + 2 * n) / (M + 1) ^ 2 := by
  let B := n ^ 2 + 2 * n
  have hcard : #(Icc 1 (B / (M + 1) ^ 2)) = B / (M + 1) ^ 2 := by simp
  change _ ≤ B / (M + 1) ^ 2
  rw [← hcard]
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨k, j⟩ hz
    obtain ⟨hk, hj⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨hkM, _⟩ := mem_Icc.mp hk
    refine mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩
    have hupper := (mem_filter.mp hz).2.2
    exact (Nat.mul_le_mul_left j (Nat.pow_le_pow_left hkM 2)).trans
      (by simpa [mul_comm, B] using hupper)
  · rintro ⟨k, j⟩ hk ⟨l, j'⟩ hl hjl
    change j = j' at hjl
    subst j'
    have hj := (mem_Icc.mp (mem_product.mp (mem_filter.mp hk).1).2).1
    obtain ⟨hk1, hk2⟩ := (mem_filter.mp hk).2
    obtain ⟨hl1, hl2⟩ := (mem_filter.mp hl).2
    rcases lt_trichotomy k l with h | rfl | h
    · exact (square_factor_unique hj hk1 hl2 h).elim
    · rfl
    · exact (square_factor_unique hj hl1 hk2 h).elim

/-- The semiprime contribution selected by a predicate on the smaller prime factor. -/
noncomputable def semiprimeMass (n : ℕ) (P : ℕ → Prop) : ℝ := by
  classical
  exact ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2) with
    μ m = 1 ∧ (m / m.minFac).Prime ∧ P m.minFac, Real.log m.minFac

/-- The remaining signed contribution from squarefree integers of positive Möbius
value after the semiprimes have been removed. -/
noncomputable def higherEvenMass (n : ℕ) : ℝ :=
  ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2) with
    μ m = 1 ∧ ¬(m / m.minFac).Prime, halfLogWeight n m

private theorem fold_of_prime_cofactor {n m : ℕ} (hm : m ∈ Ioo (n ^ 2) ((n + 1) ^ 2))
    (hq : (m / m.minFac).Prime) : halfLogWeight n m = Real.log m.minFac := by
  obtain ⟨hl, hu⟩ := mem_Ioo.mp hm
  have h1 : m ≠ 1 := by rintro rfl; exact Nat.not_prime_one (by simpa using hq)
  have hp := Nat.minFac_prime h1
  have heq : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hpq := Nat.minFac_le_of_dvd hq.two_le (Nat.div_dvd_of_dvd (Nat.minFac_dvd m))
  have hnq : n < m / m.minFac := by
    by_contra! hh
    nlinarith only [Nat.mul_le_mul (hpq.trans hh) hh, heq, hl]
  have h := halfLogWeight_mul_large_prime hp.one_lt hq hnq (heq.trans_lt hu)
  rwa [heq, vonMangoldt_apply_prime hp] at h

/-- A split at any chosen set of smaller prime factors gives an exact identity.
It keeps the higher even contribution signed, including terms of either sign. -/
theorem squarefree_fold_prime_balance (n : ℕ) (P : ℕ → Prop) :
    2 * ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2) with Squarefree m, halfLogWeight n m =
      (∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2) with m.Prime, Real.log m) +
        2 * (semiprimeMass n P + semiprimeMass n (fun p ↦ ¬P p) + higherEvenMass n) := by
  classical
  rw [← two_mul_sum_halfLogWeight_neg, ← mul_add, semiprimeMass, semiprimeMass, higherEvenMass]
  congr 1
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have hsf := moebius_ne_zero_iff_squarefree (n := m)
  rcases moebius_eq_or m with h | h | h <;> by_cases hq : (m / m.minFac).Prime <;>
    by_cases hh : P m.minFac <;>
    simp_all [fold_of_prime_cofactor]

/-- A strict shortfall of the composite contributions forces a genuine prime. -/
theorem prime_between_squares_of_composite_mass_lt {n : ℕ} (P : ℕ → Prop)
    (h : semiprimeMass n P + semiprimeMass n (fun p ↦ ¬P p) + higherEvenMass n <
      ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2) with Squarefree m, halfLogWeight n m) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hb := squarefree_fold_prime_balance n P
  by_contra! hn
  have hn' : ((Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro p hp
    exact hn p (mem_Ioo.mp hp).1 (mem_Ioo.mp hp).2
  rw [hn', sum_empty] at hb
  linarith

end LegendreConjecture

/-- info: 'LegendreConjecture.prime_between_squares_of_composite_mass_lt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.prime_between_squares_of_composite_mass_lt
