module

public import LegendreConjecture.Basic
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic
/-!
# The contribution of higher prime powers between consecutive squares

An open square interval contains at most one `r`-th power for each `r ≥ 2`, and it
contains no squares. Every proper prime power in it is therefore an `r`-th power
for some odd prime `r`. Bounding its von Mangoldt weight by `log B / r` gives a
pointwise threshold for the increase of Chebyshev's `ψ`, with `B = n² + 2n`.
-/

public section

namespace LegendreConjecture

open Finset ArithmeticFunction
open scoped ArithmeticFunction

private theorem le_next_power_of_lt {n a k : ℕ} (hk : 2 ≤ k) (ha : n ^ 2 < a ^ k) :
    (n + 1) ^ 2 ≤ (a + 1) ^ k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hap : 0 < a := by
    by_contra! hz
    simp [show a = 0 by omega, pow_add] at ha
  have hpow : a ^ (2 + l) ≤ (a ^ (l + 1)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hap (by omega)
  have hroot : n ≤ a ^ (l + 1) := by
    by_contra! h
    exact (ha.trans_le hpow).not_ge (Nat.pow_le_pow_left h.le 2)
  have hstep : a ^ l * (a + 1) ^ 2 ≤ (a + 1) ^ (2 + l) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) l)
  rw [pow_add] at ha
  rw [pow_succ] at hroot
  nlinarith [one_le_pow₀ (show 1 ≤ a by omega) (n := l)]

/-- There is at most one distinct `k`-th power in a square interval for any `k ≥ 2`. -/
theorem eq_of_pow_mem_square_interval {n a b k : ℕ} (hk : 2 ≤ k)
    (ha : a ^ k ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2))
    (hb : b ^ k ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (by omega)).symm
  by_contra! hne
  exact hb.2.not_ge ((le_next_power_of_lt hk ha.1).trans (Nat.pow_le_pow_left (by omega) k))

private theorem prime_exponent_witness {n m : ℕ}
    (hm : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) (hpow : IsPrimePow m) (hnp : ¬ m.Prime) :
    ∃ r ∈ (Nat.log 2 (n ^ 2 + 2 * n)).primesLE.erase 2,
      (∃ a : ℕ, a ^ r = m) ∧ Λ m ≤ Real.log (n ^ 2 + 2 * n : ℕ) / r := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpow
  obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by
    rintro rfl
    exact hnp (by simpa using hp))
  have hrle := Nat.le_of_dvd hk hrk
  have hmle : p ^ k ≤ n ^ 2 + 2 * n := by
    have := hm.2
    nlinarith
  have hrlog : r ≤ Nat.log 2 (n ^ 2 + 2 * n) := Nat.le_log_of_pow_le (by decide)
    (((Nat.pow_le_pow_left hp.two_le r).trans (Nat.pow_le_pow_right hp.pos hrle)).trans hmle)
  obtain ⟨d, hd⟩ := hrk
  have heq : (p ^ d) ^ r = p ^ k := by rw [← pow_mul, Nat.mul_comm d r, ← hd]
  have hr2 : r ≠ 2 := by
    rintro rfl
    rw [← heq] at hm
    by_cases hs : p ^ d ≤ n
    · exact hm.1.not_ge (Nat.pow_le_pow_left hs 2)
    · exact hm.2.not_ge (Nat.pow_le_pow_left (by omega) 2)
  refine ⟨r, mem_erase.2 ⟨hr2, Nat.mem_primesLE.2 ⟨hrlog, hr⟩⟩, ⟨_, heq⟩, ?_⟩
  rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp,
    le_div_iff₀ (by exact_mod_cast hr.pos)]
  rw [mul_comm, ← Real.log_pow]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  apply Real.log_le_log (pow_pos hpR _)
  exact_mod_cast (Nat.pow_le_pow_right hp.pos hrle).trans hmle
/-- The total von Mangoldt weight from nonprimes is bounded by a sum over odd prime exponents. -/
theorem sum_vonMangoldt_nonprime_between_squares_le (n : ℕ) :
    ∑ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) with ¬ m.Prime, Λ m ≤
      ∑ r ∈ (Nat.log 2 (n ^ 2 + 2 * n)).primesLE.erase 2,
        Real.log (n ^ 2 + 2 * n : ℕ) / r := by
  classical
  let B := n ^ 2 + 2 * n
  let I := Ioc (n ^ 2) B
  let S := I.filter (fun m ↦ ¬ m.Prime ∧ IsPrimePow m)
  have hs : ∑ m ∈ I with ¬ m.Prime, Λ m = ∑ m ∈ S, Λ m := by
    symm
    apply sum_subset
    · intro m hm
      exact mem_filter.2 ⟨(mem_filter.1 hm).1, (mem_filter.1 hm).2.1⟩
    · intro m hm hmS
      apply vonMangoldt_eq_zero_iff.2
      exact fun hpow ↦ hmS (mem_filter.2 ⟨(mem_filter.1 hm).1, (mem_filter.1 hm).2, hpow⟩)
  have limits (m : S) : (m : ℕ) ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) := by
    obtain ⟨h1, h2⟩ := mem_Ioc.1 (mem_filter.1 m.property).1
    exact ⟨h1, by dsimp [B] at h2; nlinarith⟩
  have hw (m : S) := prime_exponent_witness (limits m)
    (mem_filter.1 m.property).2.2 (mem_filter.1 m.property).2.1
  let r (m : S) := (hw m).choose
  have spec (m : S) : r m ∈ (Nat.log 2 B).primesLE.erase 2 ∧
      (∃ a : ℕ, a ^ r m = m.val) ∧ Λ m.val ≤ Real.log B / r m := (hw m).choose_spec
  rw [hs, ← sum_attach S]
  apply sum_le_sum_of_injOn r
  · intro a _ b _ hab
    have ha := spec a
    have hb := spec b
    change r a = r b at hab
    obtain ⟨x, hx⟩ := ha.2.1
    obtain ⟨y, hy⟩ := hb.2.1
    rw [hab] at hx
    have heq := eq_of_pow_mem_square_interval
      (Nat.mem_primesLE.1 (mem_erase.1 hb.1).2).2.two_le
      (hx ▸ limits a : x ^ r b ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2))
      (hy ▸ limits b : y ^ r b ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2))
    exact Subtype.ext (hx.symm.trans (heq ▸ hy))
  · intro j hj
    obtain ⟨m, _, rfl⟩ := mem_image.1 hj
    exact (spec m).1
  · exact fun m _ ↦ (spec m).2.2
  · intro j _ _
    exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)

/-- A lower bound for the increase of Chebyshev's `ψ` exceeding the contribution
of all possible proper prime powers forces a prime in the open interval. -/
theorem exists_prime_between_squares_of_psi_sub_gt {n : ℕ}
    (h : ∑ r ∈ (Nat.log 2 (n ^ 2 + 2 * n)).primesLE.erase 2,
        Real.log (n ^ 2 + 2 * n : ℕ) / r <
      Chebyshev.psi (n ^ 2 + 2 * n : ℕ) - Chebyshev.psi (n ^ 2 : ℕ)) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  by_contra hnone
  have ht := sum_vonMangoldt_nonprime_between_squares_le n
  have hnp : ∀ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n), ¬ m.Prime := by
    intro m hm hp
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hm
    exact hnone ⟨m, ⟨h1, by nlinarith⟩, hp⟩
  rw [filter_eq_self.2 hnp] at ht
  simp only [Chebyshev.psi, Nat.floor_natCast] at h
  have hsum := sum_Ioc_consecutive (fun m : ℕ ↦ Λ m) (Nat.zero_le (n ^ 2))
    (Nat.le_add_right (n ^ 2) (2 * n))
  linarith

private theorem prime_exponent_sum_le (B : ℕ) :
    ∑ r ∈ (Nat.log 2 B).primesLE.erase 2, Real.log B / r ≤
      Real.log B * (1 + Real.log (Nat.log 2 B)) := by
  simp_rw [div_eq_mul_inv]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
  calc
    _ ≤ ∑ r ∈ Icc 1 (Nat.log 2 B), (r : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        obtain ⟨hrle, hrp⟩ := Nat.mem_primesLE.1 (mem_erase.1 hr).2
        exact mem_Icc.2 ⟨hrp.one_lt.le, hrle⟩
      · intros
        positivity
    _ ≤ _ := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log (Nat.log 2 B)

/-- A uniform lower bound for the `ψ`-increment beyond the checked range would prove Legendre's
conjecture. The right endpoint of the increment is the last integer before the next square. -/
theorem legendre_of_psi_sub_gt_log_bound
    (h : ∀ n : ℕ, 1024 < n →
      let B : ℕ := n ^ 2 + 2 * n
      Real.log B * (1 + Real.log (Nat.log 2 B)) <
        Chebyshev.psi B - Chebyshev.psi (n ^ 2 : ℕ)) : LegendreConjecture := by
  intro n hn
  by_cases hsmall : n ≤ 1024
  · exact exists_prime_between_squares_of_le_1024 hn hsmall
  · exact exists_prime_between_squares_of_psi_sub_gt
      ((prime_exponent_sum_le _).trans_lt (h n (by omega)))

end LegendreConjecture

/-- info: 'LegendreConjecture.exists_prime_between_squares_of_psi_sub_gt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.exists_prime_between_squares_of_psi_sub_gt
