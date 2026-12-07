module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-!
# Primes strictly between consecutive squares

`LegendreConjecture` is the open proposition. The theorems below characterize it
by the prime counting function and by the integer square roots of consecutive primes.
-/

@[expose] public section

/-- Legendre's conjecture. The first interval is `(1, 4)`. -/
def LegendreConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

namespace LegendreConjecture

/-- The primes strictly between the squares of `n` and `n + 1`. -/
def primesBetweenSquares (n : ℕ) : Finset ℕ :=
  (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime

@[simp] theorem mem_primesBetweenSquares {n p : ℕ} :
    p ∈ primesBetweenSquares n ↔ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) ∧ p.Prime := by
  simp [primesBetweenSquares, Set.mem_Ioo]

/-- The upper square contributes no prime when passing from the open interval to `π`. -/
theorem card_primesBetweenSquares (n : ℕ) :
    (primesBetweenSquares n).card =
      Nat.primeCounting ((n + 1) ^ 2) - Nat.primeCounting (n ^ 2) := by
  have heq : primesBetweenSquares n = ((n + 1) ^ 2).primesLE \ (n ^ 2).primesLE := by
    ext p
    simp only [mem_primesBetweenSquares, Set.mem_Ioo, Finset.mem_sdiff, Nat.mem_primesLE]
    have hsq : ¬ ((n + 1) ^ 2).Prime := Nat.Prime.not_prime_pow (by decide)
    grind
  rw [heq, Finset.card_sdiff_of_subset (Nat.primesLE_mono (Nat.pow_le_pow_left n.le_succ 2))]
  simp

/-- The prime count must increase at each successive square starting with `1²`. -/
theorem iff_primeCounting_lt :
    LegendreConjecture ↔ ∀ n : ℕ, 1 ≤ n →
      Nat.primeCounting (n ^ 2) < Nat.primeCounting ((n + 1) ^ 2) := by
  apply forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [← Nat.sub_pos_iff_lt, ← card_primesBetweenSquares, Finset.card_pos]
  simp [Finset.Nonempty]

/-- Legendre's conjecture holds exactly when consecutive primes never skip a square interval. -/
theorem iff_consecutive_prime_sqrt :
    LegendreConjecture ↔ ∀ k : ℕ,
      (Nat.nth Nat.Prime (k + 1)).sqrt ≤ (Nat.nth Nat.Prime k).sqrt + 1 := by
  constructor
  · intro h k
    obtain ⟨r, hr, hrp⟩ := h ((Nat.nth Nat.Prime k).sqrt + 1) (by omega)
    have hpr := (Nat.lt_succ_sqrt' (Nat.nth Nat.Prime k)).trans hr.1
    have hqr := (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hrp).2 hpr
    exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.2 (hqr.trans_lt hr.2))
  · intro h n hn
    let k := Nat.primeCounting (n ^ 2)
    have hq : n ^ 2 < Nat.nth Nat.Prime k :=
      Nat.le_nth_count Nat.infinite_setOfPred_prime (n ^ 2 + 1)
    refine ⟨Nat.nth Nat.Prime k, ⟨hq, ?_⟩, Nat.prime_nth_prime k⟩
    cases hk : k with
    | zero =>
      rw [Nat.nth_prime_zero_eq_two]
      nlinarith
    | succ j =>
      have hj : j < Nat.count Nat.Prime (n ^ 2 + 1) := by
        change j < k
        omega
      have hp : Nat.nth Nat.Prime j ≤ n ^ 2 := Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hj)
      have hne : Nat.nth Nat.Prime j ≠ n ^ 2 := by
        rintro heq
        exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (heq ▸ Nat.prime_nth_prime j)
      have hroot := Nat.sqrt_lt'.2 (hp.lt_of_ne hne)
      exact Nat.sqrt_lt'.1 ((h j).trans_lt (Nat.succ_lt_succ hroot))

/-- A number in this interval is prime exactly when its least prime factor exceeds `n`. -/
theorem prime_iff_lt_minFac {n m : ℕ} (hm : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) :
    m.Prime ↔ n < m.minFac := by
  constructor
  · intro hp
    rw [hp.minFac_eq]
    exact (Nat.le_self_pow (by decide) n).trans_lt hm.1
  · contrapose!
    intro h
    have hs := Nat.le_sqrt'.2 (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hm.1) h)
    exact hs.trans (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.2 hm.2))

/-- Sieving out every divisor shared with `n!` detects primality exactly on this interval. -/
theorem prime_iff_coprime_factorial {n p : ℕ} (hn : 1 ≤ n)
    (hp : p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) :
    p.Prime ↔ p.Coprime n.factorial := by
  have hlo := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt hp.1
  exact (prime_iff_lt_minFac hp).trans (Nat.coprime_factorial_iff (by omega)).symm

/-- If the product of the primes up to `k` fits inside the interval's `2n` integers,
one of them is congruent to one modulo that product and survives the sieve. -/
theorem exists_lt_minFac_of_primorial_le {n k : ℕ} (hn : 1 ≤ n) (hk : primorial k ≤ 2 * n) :
    ∃ m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), k < m.minFac := by
  let P := primorial k
  let t := (n ^ 2 - 1) / P
  let m := P * (t + 1) + 1
  have hsq : 1 ≤ n ^ 2 := hn.trans (Nat.le_self_pow (by decide) n)
  have hlo : n ^ 2 < m := by
    have h := Nat.lt_mul_div_succ (n ^ 2 - 1) (primorial_pos k)
    change n ^ 2 - 1 < P * (t + 1) at h
    dsimp only [m]
    omega
  have hhi : m < (n + 1) ^ 2 := by
    have h : P * t ≤ n ^ 2 - 1 := Nat.mul_div_le _ _
    change P ≤ 2 * n at hk
    dsimp only [m]
    nlinarith [Nat.sub_add_cancel hsq]
  refine ⟨m, ⟨hlo, hhi⟩, ?_⟩
  by_contra! hle
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have hd : m.minFac ∣ P := hp.dvd_primorial_iff.2 hle
  have hone := (Nat.dvd_add_right (hd.mul_right (t + 1))).1 (Nat.minFac_dvd m)
  exact hp.not_dvd_one hone

/-- Every positive square interval contains an integer with least prime factor
strictly greater than `⌊log₄(2n)⌋`. -/
theorem exists_log_lt_minFac {n : ℕ} (hn : 1 ≤ n) :
    ∃ m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.log 4 (2 * n) < m.minFac :=
  exists_lt_minFac_of_primorial_le hn
    ((primorial_le_four_pow _).trans (Nat.pow_log_le_self 4 (by omega)))

/-- Kernel-checked instances of Legendre's conjecture for the first 1,024 positive indices. -/
theorem exists_prime_between_squares_of_le_1024 {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 1024) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  have cert : ∀ i : Fin 1024, ∃ j : Fin 128,
      let m := i.val + 1
      let p := m ^ 2 + (j.val + 1)
      p < (m + 1) ^ 2 ∧ p.Coprime m.factorial := by decide +kernel
  obtain ⟨j, hj⟩ := cert ⟨n - 1, by omega⟩
  dsimp only at hj
  rw [Nat.sub_add_cancel hn] at hj
  have hp : n ^ 2 + (j.val + 1) ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) :=
    ⟨by omega, hj.1⟩
  exact ⟨_, hp, (prime_iff_coprime_factorial hn hp).2 hj.2⟩

end LegendreConjecture

/-- info: 'LegendreConjecture.iff_primeCounting_lt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.iff_primeCounting_lt

/-- info: 'LegendreConjecture.iff_consecutive_prime_sqrt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.iff_consecutive_prime_sqrt

/-- info: 'LegendreConjecture.exists_log_lt_minFac' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.exists_log_lt_minFac

/-- info: 'LegendreConjecture.exists_prime_between_squares_of_le_1024' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.exists_prime_between_squares_of_le_1024
