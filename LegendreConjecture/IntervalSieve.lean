module

public import LegendreConjecture.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-!
# An exact sieve for one square interval

For `P = primorial n`, the integers coprime to `P` in `(n², (n+1)²)` are precisely
the primes. Möbius inversion counts them using only integer quotients at the two
ends of the interval.
-/

public section

namespace LegendreConjecture

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem coprime_indicator {P : ℕ} (hP : P ≠ 0) (m : ℕ) :
    (if m.Coprime P then (1 : ℤ) else 0) =
      ∑ d ∈ P.divisors, if d ∣ m then μ d else 0 := by
  have hs : P.divisors.filter (· ∣ m) = (m.gcd P).divisors := by
    ext d
    simp [Nat.mem_divisors, hP, Nat.gcd_ne_zero_right hP, Nat.dvd_gcd_iff, and_comm]
  rw [← sum_filter, hs, ← coe_zeta_mul_apply, coe_zeta_mul_moebius, ArithmeticFunction.one_apply]

/-- The number of multiples of `d` in `(A, B]` is the difference of the two quotients. -/
theorem multiples_in_interval {A B : ℕ} (h : A ≤ B) (d : ℕ) :
    (#{m ∈ Ioc A B | d ∣ m} : ℤ) = (↑(B / d) : ℤ) - ↑(A / d) := by
  have hs := Ioc_union_Ioc_eq_Ioc (Nat.zero_le A) h
  have hdis := Ioc_disjoint_Ioc_of_le (a := 0) (d := B) (le_refl A)
  have heq := congrArg (fun s : Finset ℕ ↦ (s.filter (d ∣ ·)).card) hs
  have hd' := hdis.mono (filter_subset (d ∣ ·) _) (filter_subset (d ∣ ·) _)
  simp only [filter_union, card_union_of_disjoint hd', Nat.Ioc_filter_dvd_card_eq_div] at heq
  omega

/-- Möbius inversion counts the integers in `(A, B]` coprime to any positive modulus `P`. -/
theorem card_coprime_Ioc_eq_moebius_sum {A B P : ℕ} (hab : A ≤ B) (hP : P ≠ 0) :
    (#{m ∈ Ioc A B | m.Coprime P} : ℤ) =
      ∑ d ∈ P.divisors, μ d * ((↑(B / d) : ℤ) - ↑(A / d)) := by
  rw [← sum_boole]
  simp_rw [coprime_indicator hP]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← multiples_in_interval hab d, ← sum_boole, mul_sum]
  apply sum_congr rfl
  intro m _
  split_ifs <;> simp

/-- In every complete period the integers avoiding all primes through `n` have exactly
the density given by the Euler product, for every starting point `A`. -/
theorem card_coprime_full_primorial_period (A n : ℕ) :
    (#{m ∈ Ioc A (A + primorial n) | (primorial n).Coprime m} : ℚ) =
      primorial n * ∏ p ∈ n.primesLE, (1 - (p : ℚ)⁻¹) := by
  have hs : Ioc A (A + primorial n) = Ico (A + 1) (A + 1 + primorial n) := by
    ext m
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hs, Nat.filter_coprime_Ico_eq_totient, Nat.totient_eq_mul_prod_factors,
    primeFactors_primorial]

/-- Sieving by the product of the primes through `n` leaves exactly the primes. -/
theorem primesBetweenSquares_eq_filter_coprime {n : ℕ} (hn : 1 ≤ n) :
    primesBetweenSquares n = (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (·.Coprime (primorial n)) := by
  ext m
  have htop : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  rw [mem_primesBetweenSquares, mem_filter, mem_Ioc, Set.mem_Ioo, htop, Nat.lt_succ_iff]
  apply and_congr_right
  intro hm
  have hmem : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) := by
    simpa only [Set.mem_Ioo, htop, Nat.lt_succ_iff] using hm
  rw [prime_iff_coprime_factorial hn hmem, ← not_iff_not,
    Nat.Prime.not_coprime_iff_dvd, Nat.Prime.not_coprime_iff_dvd]
  exact exists_congr fun p ↦ and_congr_right fun hp ↦ and_congr_right fun _ ↦
    hp.dvd_factorial.trans hp.dvd_primorial_iff.symm

/-- The exact prime count on one square interval. The last integer included is `n² + 2n`. -/
theorem card_primesBetweenSquares_eq_moebius_sum {n : ℕ} (hn : 1 ≤ n) :
    ((primesBetweenSquares n).card : ℤ) =
      ∑ d ∈ (primorial n).divisors,
        μ d * ((((n ^ 2 + 2 * n) / d : ℕ) : ℤ) - ((n ^ 2 / d : ℕ) : ℤ)) := by
  rw [primesBetweenSquares_eq_filter_coprime hn,
    card_coprime_Ioc_eq_moebius_sum (Nat.le_add_right ..) (primorial_ne_zero _)]

private theorem prod_primeFactors_eq_moebius_sum {P : ℕ} (hP : P ≠ 0) :
    ∏ p ∈ P.primeFactors, (1 - (p : ℚ)⁻¹) =
      ∑ d ∈ P.divisors, (μ d : ℚ) / d := by
  let f : ArithmeticFunction ℚ := ⟨fun d ↦ (d : ℚ)⁻¹, by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · simp [f]
    · intro a b _
      simp [f, mul_comm]
  simpa [f, div_eq_mul_inv] using
    hf.prodPrimeFactors_one_sub f hP

private theorem cast_quotient (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℚ) = ((x : ℚ) - ((x % d : ℕ) : ℚ)) / d := by
  apply (eq_div_iff (by positivity)).2
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.mod_add_div x d)
  push_cast at h
  linarith

/-- The signed endpoint correction to the prime density of a complete primorial period. -/
def sieveRemainder (n : ℕ) : ℚ :=
  ∑ d ∈ (primorial n).divisors,
    (μ d : ℚ) * (((n ^ 2 % d : ℕ) : ℚ) - (((n ^ 2 + 2 * n) % d : ℕ) : ℚ)) / d

/-- The prime count on each individual interval is the Euler product times its length,
plus the signed remainder from the two endpoints. -/
theorem card_primesBetweenSquares_eq_main_add_remainder {n : ℕ} (hn : 1 ≤ n) :
    ((primesBetweenSquares n).card : ℚ) =
      2 * n * ∏ p ∈ n.primesLE, (1 - (p : ℚ)⁻¹) + sieveRemainder n := by
  have h : ((primesBetweenSquares n).card : ℚ) =
      ∑ d ∈ (primorial n).divisors,
        (μ d : ℚ) * ((((n ^ 2 + 2 * n) / d : ℕ) : ℚ) - ((n ^ 2 / d : ℕ) : ℚ)) := by
    exact_mod_cast card_primesBetweenSquares_eq_moebius_sum hn
  rw [h, ← primeFactors_primorial n, prod_primeFactors_eq_moebius_sum (primorial_ne_zero n),
    mul_sum, sieveRemainder, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := Nat.pos_of_mem_divisors hd
  rw [cast_quotient _ _ hd', cast_quotient _ _ hd']
  push_cast
  ring

/-- After the verified finite range, a strict lower bound for the signed remainder is
both necessary and sufficient for Legendre's conjecture. -/
theorem iff_sieveRemainder_gt :
    LegendreConjecture ↔ ∀ n : ℕ, 1024 < n →
      -(2 * n * ∏ p ∈ n.primesLE, (1 - (p : ℚ)⁻¹)) < sieveRemainder n := by
  have pointwise (n : ℕ) (hn : 1 ≤ n) :
      (∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p) ↔
        -(2 * n * ∏ p ∈ n.primesLE, (1 - (p : ℚ)⁻¹)) < sieveRemainder n := by
    rw [neg_lt_iff_pos_add, add_comm (sieveRemainder n),
      ← card_primesBetweenSquares_eq_main_add_remainder hn]
    norm_cast
    rw [Finset.card_pos]
    simp [Finset.Nonempty]
  constructor
  · intro h n hn
    exact (pointwise n (by omega)).1 (h n (by omega))
  · intro h n hn
    by_cases hN : n ≤ 1024
    · exact exists_prime_between_squares_of_le_1024 hn hN
    · exact (pointwise n hn).2 (h n (by omega))

/-- For every fixed width `K`, arbitrarily large square intervals start with `K` composites.
Choose `n ≡ 1` modulo `(K + 1)!` so that `j + 1` divides `n² + j` for each such offset. -/
theorem exists_prime_free_prefix (K N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ K ≤ 2 * n ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ (n ^ 2 + j).Prime := by
  let t := (N + K + 1) * (K + 1).factorial
  have ht : N + K + 1 ≤ t := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  refine ⟨t + 1, by omega, by omega, ?_⟩
  intro j hj hjK hp
  have hf : j + 1 ∣ (K + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hd : j + 1 ∣ t := hf.mul_left _
  have heq : (t + 1) ^ 2 + j = t * (t + 2) + (j + 1) := by ring
  have hdiv : j + 1 ∣ (t + 1) ^ 2 + j := heq ▸ dvd_add (hd.mul_right _) (dvd_refl _)
  rcases (Nat.dvd_prime hp).1 hdiv with h | h
  · omega
  · nlinarith

/-! ### Size of a modulus covering a square interval -/

private theorem card_divisors_of_squarefree {P : ℕ} (hP : Squarefree P) :
    P.divisors.card = 2 ^ P.primeFactors.card := by
  calc
    _ = ∏ p ∈ P.primeFactors, (P.factorization p + 1) := Nat.card_divisors hP.ne_zero
    _ = ∏ _ ∈ P.primeFactors, 2 := prod_congr rfl fun _ hp ↦ by
      rw [Nat.factorization_eq_one_of_squarefree hP (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := prod_const _

/-- The count of integers coprime to `P` falls below its density times the interval
length by at most the number of divisors of `P`. -/
theorem length_mul_density_le_card_coprime_add_card_divisors {A H P : ℕ} (hP : P ≠ 0) :
    (H : ℚ) * ∏ p ∈ P.primeFactors, (1 - (p : ℚ)⁻¹) ≤
      #{m ∈ Ioc A (A + H) | m.Coprime P} + P.divisors.card := by
  have heq := card_coprime_Ioc_eq_moebius_sum (A := A) (Nat.le_add_right A H) hP
  have hsum : ∑ d ∈ P.divisors, (μ d : ℚ) *
      ((((A + H) / d : ℕ) : ℚ) - ((A / d : ℕ) : ℚ)) =
        #{m ∈ Ioc A (A + H) | m.Coprime P} := by exact_mod_cast heq.symm
  rw [prod_primeFactors_eq_moebius_sum hP, mul_sum]
  calc
    _ ≤ ∑ d ∈ P.divisors, ((μ d : ℚ) *
        ((((A + H) / d : ℕ) : ℚ) - ((A / d : ℕ) : ℚ)) + 1) := by
      apply sum_le_sum
      intro d hd
      have hpos := Nat.pos_of_mem_divisors hd
      have hlo : ((A % d : ℕ) : ℚ) < d := by exact_mod_cast Nat.mod_lt A hpos
      have hhi : (((A + H) % d : ℕ) : ℚ) < d := by exact_mod_cast Nat.mod_lt (A + H) hpos
      have hp : (0 : ℚ) < d := by exact_mod_cast hpos
      rw [cast_quotient _ _ hpos, cast_quotient _ _ hpos]
      push_cast
      rcases moebius_eq_or d with e | e | e <;> rw [e] <;> push_cast <;>
        field_simp <;> linarith
    _ = _ := by simp [sum_add_distrib, hsum]

/-- An interval of length `H` covered by the prime factors of a squarefree modulus
`P` satisfies `3 H³ ≤ 4900 P`. Each divisor gives at most one unit of floor error.
After division by the sieve density and cubing, only the primes 2, 3, 5 and 7
contribute factors greater than one to the bound on `H³ / P`. -/
theorem cube_le_of_no_coprime_Ioc {A H P : ℕ} (hP : Squarefree P)
    (h : ∀ m ∈ Ioc A (A + H), ¬ m.Coprime P) : 3 * H ^ 3 ≤ 4900 * P := by
  let s := P.primeFactors
  let d (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹
  -- This is the cubed contribution of one prime to the length bound, divided by that prime.
  let w (p : ℕ) : ℚ := (2 / d p) ^ 3 / p
  have hd {p : ℕ} (hp : p.Prime) : 0 < d p := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    dsimp [d]
    exact sub_pos.2 (inv_lt_one_of_one_lt₀ hp')
  have hw {p : ℕ} (hp : p.Prime) : 0 ≤ w p := by
    have := hd hp
    dsimp [w]
    positivity
  have hD : 0 < ∏ p ∈ s, d p := prod_pos fun _ hp ↦ hd (Nat.prime_of_mem_primeFactors hp)
  have hlen : (H : ℚ) ≤ ∏ p ∈ s, (2 / d p) := by
    rw [prod_div_distrib, prod_const, le_div_iff₀ hD]
    have hzero : (Ioc A (A + H)).filter (·.Coprime P) = ∅ := filter_eq_empty_iff.2 h
    simpa [s, d, hzero, card_divisors_of_squarefree hP] using
      length_mul_density_le_card_coprime_add_card_divisors (A := A) (H := H) hP.ne_zero
  have hlarge {p : ℕ} (hp : 11 ≤ p) : w p ≤ 1 := by
    have hpR : (11 : ℚ) ≤ p := by exact_mod_cast hp
    have hpos : (0 : ℚ) < p := by linarith
    dsimp [w, d]
    field_simp
    rw [div_le_one (pow_pos (by linarith) _)]
    nlinarith only [hpR, sub_nonneg.mpr hpR,
      sq_nonneg ((p : ℚ) - 11), pow_nonneg (sub_nonneg.mpr hpR) 3]
  let small : Finset ℕ := {2, 3, 5, 7}
  have hsubset : s ∩ small ⊆ s := inter_subset_left
  have hsmall : ∏ p ∈ s, w p ≤ 4900 / 3 := calc
    _ ≤ ∏ p ∈ s ∩ small, w p := by
      apply prod_le_prod_of_subset_of_le_one₀ hsubset
        (fun p hp ↦ hw (Nat.prime_of_mem_primeFactors hp))
      intro p hp hns
      apply hlarge
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hnot : p ∉ small := fun hmem ↦ hns (mem_inter.2 ⟨hp, hmem⟩)
      by_contra! hlt
      interval_cases p <;> first | exact hnot (by decide) | exact absurd hpp (by decide)
    _ ≤ ∏ p ∈ small, w p := by
      apply prod_le_prod_of_subset_of_one_le₀ inter_subset_right
        (fun p hp ↦ hw (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1))
      intro p hp _
      simp only [small, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num [w, d]
    _ = _ := by norm_num [small, w, d]
  have hprod : ∏ p ∈ s, (p : ℚ) = P := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.prod_primeFactors_of_squarefree hP
  have hPpos : (0 : ℚ) < P := by exact_mod_cast Nat.pos_of_ne_zero hP.ne_zero
  simp only [w, prod_div_distrib, prod_pow, hprod] at hsmall
  have hib := (div_le_iff₀ hPpos).mp hsmall
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ (H : ℚ)) hlen 3
  rw [prod_div_distrib] at hc
  exact_mod_cast (show (3 : ℚ) * H ^ 3 ≤ 4900 * P by linarith only [hc, hib])

/-- For `n ≥ 817`, any positive modulus sharing a factor with every interior integer
exceeds `(2n)²`. In particular its square residues cannot repeat among bases up to `2n`. -/
theorem four_mul_sq_lt_of_no_coprime_between_squares {n P : ℕ} (hn : 817 ≤ n)
    (hP : 0 < P) (h : ∀ m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), ¬ m.Coprime P) :
    4 * n ^ 2 < P := by
  have hc := cube_le_of_no_coprime_Ioc (A := n ^ 2) (H := 2 * n)
    P.squarefree_prod_primeFactors (by
      intro m hm
      obtain ⟨hl, hu⟩ := mem_Ioc.1 hm
      obtain ⟨p, hpp, hpm, hpP⟩ := Nat.Prime.not_coprime_iff_dvd.1
        (h m ⟨hl, by nlinarith only [hu]⟩)
      exact Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hpp, hpm,
        dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hpp, hpP, hP.ne'⟩)⟩)
  have hrad := Nat.le_of_dvd hP P.prod_primeFactors_dvd
  nlinarith only [hc, hrad, Nat.mul_le_mul_right (n ^ 2) hn,
    one_le_pow₀ (show 1 ≤ n by omega) (n := 2)]

end LegendreConjecture

/-- info: 'LegendreConjecture.card_primesBetweenSquares_eq_main_add_remainder' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.card_primesBetweenSquares_eq_main_add_remainder

/-- info: 'LegendreConjecture.iff_sieveRemainder_gt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.iff_sieveRemainder_gt

/-- info: 'LegendreConjecture.four_mul_sq_lt_of_no_coprime_between_squares' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.four_mul_sq_lt_of_no_coprime_between_squares
