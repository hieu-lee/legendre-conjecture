module

public import LegendreConjecture.Basic
import LegendreConjecture.IntervalSieve
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Prime factors on lines near the divisor hyperbola

The integers between consecutive squares whose least prime factor exceeds `n / 2`
consist of primes and products of two primes. Rational approximation to the tangent
of `q = n² / p` groups the latter pairs on few integer lines in each short block.
-/

public section

namespace LegendreConjecture

open Finset

/-- The integers left after sieving by the primes at most half the square root
of the lower endpoint. -/
def roughAboveHalf (n : ℕ) : Finset ℕ :=
  (Ioo (n ^ 2) ((n + 1) ^ 2)).filter fun m ↦ n < 2 * m.minFac

/-- Pairs of primes above half the square root, ordered by size, with product
strictly between the consecutive squares. -/
def balancedPrimePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc (n / 2) n) ×ˢ (Ioc n (2 * n + 1))).filter fun v ↦
    v.1.Prime ∧ v.2.Prime ∧ n ^ 2 < v.1 * v.2 ∧ v.1 * v.2 < (n + 1) ^ 2

private theorem minFac_of_prime_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p * q).minFac = p := by
  have hpos := Nat.mul_le_mul hp.two_le hq.two_le
  have hr := Nat.minFac_prime (show p * q ≠ 1 by omega)
  have hle := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (p * q)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hr hp).1 h
  · have heqr := (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    omega

private theorem mem_balanced_of_rough_composite {n m : ℕ} (hn : 7 ≤ n)
    (hm : m ∈ roughAboveHalf n) (hc : ¬ m.Prime) :
    (m.minFac, m / m.minFac) ∈ balancedPrimePairs n := by
  obtain ⟨hi, hr⟩ := mem_filter.1 hm
  obtain ⟨hlo, hhi⟩ := mem_Ioo.1 hi
  let p := m.minFac
  let q := m / p
  have hpn : p ≤ n := by
    simpa [p] using not_lt.mp (fun h ↦ hc ((prime_iff_lt_minFac ⟨hlo, hhi⟩).2 h))
  have h4 : 4 ≤ p := by dsimp [p]; omega
  have he : p * q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hqn : n < q := by
    by_contra! h
    have := Nat.mul_le_mul hpn h
    nlinarith only [this, he, hlo]
  have hp := Nat.minFac_prime (show m ≠ 1 by nlinarith)
  have hq : q.Prime := by
    by_contra h
    have hs := Nat.minFac_sq_le_self (by omega) h
    have hrp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hle : p ≤ q.minFac := Nat.minFac_le_of_dvd hrp.two_le
      ((Nat.minFac_dvd q).trans (he ▸ dvd_mul_left q p))
    have h3 := Nat.mul_le_mul_left p ((Nat.pow_le_pow_left hle 2).trans hs)
    have hl : n + 1 ≤ 2 * p := by dsimp [p]; omega
    have hsq := Nat.pow_le_pow_left hl 2
    have h4sq := Nat.mul_le_mul_right (p ^ 2) h4
    nlinarith only [h3, he, hhi, hsq, h4sq]
  have hupper : q ≤ 2 * n + 1 := by
    by_contra! h
    have hl : n + 1 ≤ 2 * p := by dsimp [p]; omega
    have := Nat.mul_le_mul hl (show 2 * (n + 1) ≤ q by omega)
    nlinarith only [this, he, hhi]
  change (p, q) ∈ balancedPrimePairs n
  exact mem_filter.2 ⟨mem_product.2 ⟨mem_Ioc.2 ⟨by dsimp [p]; omega, hpn⟩,
    mem_Ioc.2 ⟨hqn, hupper⟩⟩, hp, hq, he ▸ hlo, he ▸ hhi⟩

/-- Subtracting the number of these prime pairs from the rough count gives the exact
prime count in every square interval with `n ≥ 7`. -/
theorem card_roughAboveHalf {n : ℕ} (hn : 7 ≤ n) :
    (roughAboveHalf n).card = (primesBetweenSquares n).card + (balancedPrimePairs n).card := by
  let R := roughAboveHalf n
  have hpr : R.filter Nat.Prime = primesBetweenSquares n := by
    ext m
    simp only [R, roughAboveHalf, primesBetweenSquares, mem_filter, mem_Ioo]
    constructor
    · rintro ⟨⟨hi, _⟩, hp⟩
      exact ⟨hi, hp⟩
    · rintro ⟨hi, hp⟩
      have hlt := (prime_iff_lt_minFac ⟨hi.1, hi.2⟩).1 hp
      exact ⟨⟨hi, by omega⟩, hp⟩
  have hrest : (R.filter (fun m ↦ ¬ m.Prime)).card = (balancedPrimePairs n).card := by
    refine card_bij' (fun m _ ↦ (m.minFac, m / m.minFac)) (fun v _ ↦ v.1 * v.2) ?_ ?_ ?_ ?_
    · intro m hm
      exact mem_balanced_of_rough_composite hn (mem_filter.1 hm).1 (mem_filter.1 hm).2
    · rintro ⟨p, q⟩ hv
      obtain ⟨hr, hp, hq, hlo, hhi⟩ := mem_filter.1 hv
      obtain ⟨hpp, hqq⟩ := mem_product.1 hr
      obtain ⟨hl, hu⟩ := mem_Ioc.1 hpp
      have hlt := (mem_Ioc.1 hqq).1
      have hf := minFac_of_prime_pair hp hq (by omega)
      apply mem_filter.2
      refine ⟨mem_filter.2 ⟨mem_Ioo.2 ⟨hlo, hhi⟩, ?_⟩, ?_⟩
      · rw [hf]
        omega
      · intro hprime
        have := (prime_iff_lt_minFac ⟨hlo, hhi⟩).1 hprime
        omega
    · intro m _
      exact Nat.mul_div_cancel' (Nat.minFac_dvd m)
    · rintro ⟨p, q⟩ hv
      obtain ⟨hr, hp, hq, _, _⟩ := mem_filter.1 hv
      obtain ⟨h1, h2⟩ := mem_product.1 hr
      have hf := minFac_of_prime_pair hp hq ((mem_Ioc.1 h1).2.trans (mem_Ioc.1 h2).1.le)
      simp [hf, hp.pos]
  rw [← hpr, ← hrest]
  exact (card_filter_add_card_filter_not (s := R) Nat.Prime).symm

/-- A finite upper bound for the balanced prime pairs, given by sifting both factors
through `z`. -/
def siftedFactorPairs (n z : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc (n / 2) n) ×ˢ (Ioc n (2 * n + 1))).filter fun v ↦
    z < v.1.minFac ∧ z < v.2.minFac ∧ n ^ 2 < v.1 * v.2 ∧ v.1 * v.2 < (n + 1) ^ 2

/-- Bonferroni's alternating sum of order `r` for the primes through `n / 2`. -/
def halfSieveSum (n r : ℕ) : ℤ :=
  ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2),
    ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * ((n / 2).primesLE.filter (· ∣ m)).card.choose j

private theorem no_small_factors_iff {n m : ℕ} (hm1 : 1 < m) :
    ((n / 2).primesLE.filter (· ∣ m)).card = 0 ↔ n < 2 * m.minFac := by
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h
    by_contra! hle
    exact @h m.minFac (Nat.mem_primesLE.2 ⟨by omega, Nat.minFac_prime (by omega)⟩)
      (Nat.minFac_dvd m)
  · intro h p hp hd
    obtain ⟨hle, hpp⟩ := Nat.mem_primesLE.1 hp
    have := Nat.minFac_le_of_dvd hpp.two_le hd
    omega

/-- A lower bound for the actual prime count using an odd-order lower sieve and a
two-factor upper sieve. Both sums test divisibility by primes at most `n / 2`. -/
theorem halfSieveSum_sub_siftedFactorPairs_le {n z r : ℕ} (hn : 7 ≤ n) (hz : z ≤ n / 2)
    (hr : Odd r) :
    halfSieveSum n r - (siftedFactorPairs n z).card ≤ (primesBetweenSquares n).card := by
  have hsubset : balancedPrimePairs n ⊆ siftedFactorPairs n z := by
    rintro ⟨p, q⟩ hv
    obtain ⟨hm, hp, hq, hlo, hhi⟩ := mem_filter.1 hv
    obtain ⟨h1, h2⟩ := mem_product.1 hm
    have hpl := (mem_Ioc.1 h1).1
    have hql := (mem_Ioc.1 h2).1
    exact mem_filter.2 ⟨hm, by rw [hp.minFac_eq]; omega, by rw [hq.minFac_eq]; omega, hlo, hhi⟩
  have hminor (k : ℕ) : ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * k.choose j ≤
      if k = 0 then 1 else 0 := by
    cases k with
    | zero => simp [sum_range_succ', Nat.choose_zero_succ]
    | succ k =>
      rw [Int.alternating_sum_range_choose_eq_choose, hr.neg_one_pow]
      simp
  have hlower : halfSieveSum n r ≤ ((roughAboveHalf n).card : ℤ) := by
    unfold halfSieveSum roughAboveHalf
    rw [← sum_boole]
    apply sum_le_sum
    intro m hm
    have hm1 : 1 < m := by have := (mem_Ioo.1 hm).1; nlinarith
    have hempty := no_small_factors_iff (n := n) hm1
    simpa only [hempty] using hminor (((n / 2).primesLE.filter (· ∣ m)).card)
  rw [card_roughAboveHalf hn, Nat.cast_add] at hlower
  have hu : ((balancedPrimePairs n).card : ℤ) ≤ (siftedFactorPairs n z).card := by
    exact_mod_cast card_le_card hsubset
  linarith

/-- A positive finite lower bound gives a prime in the strict interval. -/
theorem exists_prime_of_half_sieve {n z r : ℕ} (hn : 7 ≤ n) (hz : z ≤ n / 2)
    (hr : Odd r) (h : ((siftedFactorPairs n z).card : ℤ) < halfSieveSum n r) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  have hp := halfSieveSum_sub_siftedFactorPairs_le hn hz hr
  have hpos : 0 < (primesBetweenSquares n).card := by omega
  obtain ⟨p, hmem⟩ := card_pos.1 hpos
  exact ⟨p, mem_primesBetweenSquares.1 hmem⟩

/-- Half the distinct prime factors of `m` can be put on a divisor at most `n`.
The corresponding weight controls an omitted binomial term in the lower sieve. -/
theorem exists_small_divisor_for_sieve_tail {n m : ℕ} (hm : 0 < m)
    (hhi : m < (n + 1) ^ 2) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ∣ m) (r : ℕ) :
    ∃ t ⊆ s, (∏ p ∈ t, p) ≤ n ∧ (∏ p ∈ t, p) ∣ m ∧
      2 ^ r * (s.card - 1).choose r ≤ 3 * 9 ^ t.card := by
  have hd {t : Finset ℕ} (ht : t ⊆ s) : (∏ p ∈ t, p) ∣ m :=
    prod_primes_dvd m (fun p hp ↦ (hs p (ht hp)).1.prime) (fun p hp ↦ (hs p (ht hp)).2)
  obtain ⟨u, hu, hcard⟩ := exists_subset_card_eq (s := s) (Nat.div_le_self s.card 2)
  have hpart := prod_sdiff hu (f := fun p : ℕ ↦ p)
  have hfull := Nat.le_of_dvd hm (hd (t := s) (fun _ h ↦ h))
  have hhalf : ∃ t ⊆ s, (∏ p ∈ t, p) ≤ n ∧ s.card ≤ 2 * t.card + 1 := by
    by_cases hlo : (∏ p ∈ u, p) ≤ n
    · exact ⟨u, hu, hlo, by omega⟩
    · refine ⟨s \ u, sdiff_subset, ?_, ?_⟩
      · by_contra! hb
        have hx := Nat.mul_le_mul (show n + 1 ≤ ∏ p ∈ s \ u, p by omega)
          (show n + 1 ≤ ∏ p ∈ u, p by omega)
        rw [hpart] at hx
        nlinarith only [hx, hfull, hhi]
      · rw [card_sdiff_of_subset hu]
        omega
  obtain ⟨t, ht, hprod, hsize⟩ := hhalf
  refine ⟨t, ht, hprod, hd ht, ?_⟩
  have hbin (k : ℕ) : 2 ^ r * k.choose r ≤ 3 ^ k := by
    by_cases hk : r ≤ k
    · have hsum := single_le_sum (f := fun j ↦ 2 ^ j * (1 : ℕ) ^ (k-j) * k.choose j)
          (fun _ _ ↦ Nat.zero_le _) (mem_range.2 (by omega : r < k + 1))
      have he := add_pow (2 : ℕ) 1 k
      simp only [Nat.reduceAdd, one_pow, mul_one] at hsum he
      exact hsum.trans_eq he.symm
    · simp [Nat.choose_eq_zero_of_lt (by omega : k < r)]
  calc
    _ ≤ 3 ^ (s.card - 1) := hbin _
    _ ≤ 3 ^ (2 * t.card + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 3 * 9 ^ t.card := by rw [pow_succ, pow_mul]; norm_num [mul_comm]

private theorem card_multiples_square_le {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    ((Ioo (n ^ 2) ((n + 1) ^ 2)).filter (d ∣ ·)).card * d ≤ 3 * n := by
  let A := n ^ 2
  let B := n ^ 2 + 2 * n
  have hI : Ioo (n ^ 2) ((n + 1) ^ 2) = Ioc A B := by
    ext m
    simp only [mem_Ioo, mem_Ioc, A, B]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by nlinarith only [h2]⟩
  rw [hI]
  have hc := multiples_in_interval (show A ≤ B by dsimp [A, B]; omega) d
  have hadd : ((Ioc A B).filter (d ∣ ·)).card + A / d = B / d := by omega
  have hlow := Nat.mod_add_div A d
  have hhi := Nat.div_mul_le_self B d
  rw [← hadd, add_mul] at hhi
  have hmod := Nat.mod_lt A hd
  dsimp [B] at hhi
  nlinarith only [hhi, hlow, hmod, hdn, (show A = n ^ 2 from rfl)]

/-- Uniform finite bound on the weight lost by stopping inclusion–exclusion at an
odd order. A small divisor accounts for each omitted binomial term. -/
theorem halfSieveSum_error_le {n r : ℕ} (hn : 1 ≤ n) (hr : Odd r) :
    (2 : ℚ) ^ r * ((roughAboveHalf n).card - (halfSieveSum n r : ℚ)) ≤
      9 * n * ∏ p ∈ (n / 2).primesLE, (1 + 9 / (p : ℚ)) := by
  let I := Ioo (n ^ 2) ((n + 1) ^ 2)
  let P := (n / 2).primesLE
  let k (m : ℕ) := (P.filter (· ∣ m)).card
  let D (t : Finset ℕ) := ∏ p ∈ t, p
  have hdiff : ((roughAboveHalf n).card : ℤ) - halfSieveSum n r =
      ∑ m ∈ I, (((k m - 1).choose r : ℕ) : ℤ) := by
    unfold roughAboveHalf halfSieveSum
    rw [← sum_boole, ← sum_sub_distrib]
    apply sum_congr rfl
    intro m hm
    have hm0 := Nat.lt_of_le_of_lt (Nat.le_self_pow (by decide : 2 ≠ 0) n) (mem_Ioo.1 hm).1
    simp only [← no_small_factors_iff (n := n) (m := m) (by omega)]
    change (if k m = 0 then 1 else 0) - ∑ j ∈ range (r+1), (-1 : ℤ)^j * (k m).choose j =
      ((k m - 1).choose r : ℤ)
    cases hkm : k m with
    | zero =>
      obtain ⟨l, rfl⟩ := hr
      simp [sum_range_succ', Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * l + 1)]
    | succ j => simp [Int.alternating_sum_range_choose_eq_choose, hr.neg_one_pow]
  have hdiffQ : (2 : ℚ)^r * ((roughAboveHalf n).card - (halfSieveSum n r : ℚ)) =
      ∑ m ∈ I, (2 : ℚ)^r * (k m - 1).choose r := by
    rw [← mul_sum]
    congr 1
    exact_mod_cast hdiff
  rw [hdiffQ]
  calc
    _ ≤ ∑ m ∈ I, ∑ t ∈ P.powerset,
          (if D t ≤ n ∧ D t ∣ m then (3 : ℚ) * 9 ^ t.card else 0) := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hl, hu⟩ := mem_Ioo.1 hm
      obtain ⟨t, ht, hsmall, hd, hw⟩ := exists_small_divisor_for_sieve_tail
        (Nat.zero_lt_of_lt hl) hu (P.filter (· ∣ m)) (fun p hp ↦
          ⟨(Nat.mem_primesLE.1 (mem_filter.1 hp).1).2, (mem_filter.1 hp).2⟩) r
      apply le_trans _ (single_le_sum
        (f := fun t : Finset ℕ ↦ if D t ≤ n ∧ D t ∣ m then (3 : ℚ) * 9 ^ t.card else 0)
        (fun t _ ↦ by split <;> positivity) (mem_powerset.2 (ht.trans (filter_subset _ _))))
      simp only [ite_eq_left (c := D t ≤ n ∧ D t ∣ m) ⟨hsmall, hd⟩]
      exact_mod_cast hw
    _ = ∑ t ∈ P.powerset, ∑ m ∈ I,
          (if D t ≤ n ∧ D t ∣ m then (3 : ℚ) * 9 ^ t.card else 0) := sum_comm
    _ ≤ ∑ t ∈ P.powerset, (9 : ℚ) * n * (9 ^ t.card / D t) := by
      apply sum_le_sum
      intro t ht
      by_cases hsmall : D t ≤ n
      · have hpos : 0 < D t := prod_pos fun p hp ↦
          (Nat.mem_primesLE.1 (mem_powerset.1 ht hp)).2.pos
        have hcount := card_multiples_square_le hpos hsmall
        have hcountQ : (((I.filter (D t ∣ ·)).card : ℕ) : ℚ) * D t ≤ 3 * n := by
          exact_mod_cast hcount
        have hposQ : (0 : ℚ) < D t := by exact_mod_cast hpos
        simp only [hsmall, true_and, ← sum_filter, sum_const, nsmul_eq_mul]
        rw [← mul_div_assoc, le_div_iff₀ hposQ]
        nlinarith only [mul_le_mul_of_nonneg_right hcountQ (by positivity : 0 ≤ (3 : ℚ)*9^t.card)]
      · simp only [hsmall, false_and, ite_false, sum_const_zero]
        positivity
    _ = _ := by
      rw [← mul_sum, prod_one_add]
      congr 1
      apply sum_congr rfl
      intro t _
      rw [prod_div_distrib, prod_const, ← Nat.cast_prod]

/-- For a prime modulus away from the coefficients and the intercept, divisibility
of either factor removes exactly two residue classes of the line parameter. -/
theorem card_forbidden_line_residues {l : ℕ} [Fact l.Prime] {a b x y : ZMod l}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a * x + b * y ≠ 0) :
    #{t : ZMod l | (x + b * t) * (y - a * t) = 0} = 2 := by
  have hne : -x / b ≠ y / a := by
    intro h
    apply hc
    have hh := (div_eq_div_iff hb ha).1 h
    linear_combination -hh
  have h1 (t : ZMod l) : x + b * t = 0 ↔ t = -x / b := by
    rw [eq_div_iff hb]
    constructor <;> intro h <;> linear_combination h
  have h2 (t : ZMod l) : y - a * t = 0 ↔ t = y / a := by
    rw [eq_div_iff ha]
    constructor <;> intro h <;> linear_combination -h
  have he : univ.filter (fun t : ZMod l ↦ (x + b * t) * (y - a * t) = 0) = {-x / b, y / a} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mul_eq_zero, h1, h2, mem_insert, mem_singleton]
  rw [he]
  simp [hne]

/-- Across a block of width `L`, all factor pairs lie on lines `a p + b q = c`
whose integer intercepts occupy a real interval of length at most `14 Q`. -/
theorem factor_pairs_in_tangent_strip {n u L Q : ℕ} (hn : 0 < n)
    (hu : n ≤ 2 * u) (hun : u ≤ n) (hL : L ^ 2 ≤ n) (hQ : 0 < Q) (hLQ : L ≤ Q ^ 2) :
    ∃ a b : ℤ, 0 < a ∧ a ≤ 5 * Q ∧ 0 < b ∧ b ≤ Q ∧ ∃ C : ℝ, ∀ p q : ℕ,
      u ≤ p → p ≤ u + L → n ^ 2 < p * q → p * q < (n + 1) ^ 2 →
      ((a * p + b * q : ℤ) : ℝ) ∈ Set.Icc (C - (Q : ℝ)) (C + 13 * Q) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu' : (n : ℝ) ≤ 2 * u := by exact_mod_cast hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  let slope : ℝ := (n : ℝ) ^ 2 / (u : ℝ) ^ 2
  obtain ⟨a, b, hb, hbQ, hab⟩ := Real.exists_int_int_abs_mul_sub_le slope hQ
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hbQ' : (b : ℝ) ≤ Q := by exact_mod_cast hbQ
  have hs0 : 0 ≤ slope := by dsimp [slope]; positivity
  have hs4 : slope ≤ 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hu0)).2
    nlinarith only [pow_le_pow_left₀ hn'.le hu' 2]
  have hs1 : 1 ≤ slope := by
    apply (le_div_iff₀ (sq_pos_of_pos hu0)).2
    simpa using pow_le_pow_left₀ hu0.le (by exact_mod_cast hun : (u : ℝ) ≤ n) 2
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show (1 : ℤ) ≤ b by omega)
  have hbnds := abs_le.1 hab
  have hone : 1 / ((Q : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have ha0 : (0 : ℝ) < a := by
    nlinarith only [hbnds.2, hone, hb1, mul_le_mul_of_nonneg_left hs1 hb'.le]
  have ha5 : (a : ℝ) ≤ 5 * Q := by
    nlinarith only [hbnds.1, hone, hbQ', mul_le_mul_of_nonneg_left hs4 hb'.le,
      (show (1 : ℝ) ≤ Q by exact_mod_cast hQ)]
  refine ⟨a, b, by exact_mod_cast ha0, by exact_mod_cast ha5, hb, hbQ,
    (a : ℝ) * u + b * ((n : ℝ) ^ 2 / u), ?_⟩
  intro p q hup hpL hlo hhi
  have hup' : (u : ℝ) ≤ p := by exact_mod_cast hup
  have hp0 : (0 : ℝ) < p := hu0.trans_le hup'
  let t : ℝ := (p : ℝ) - u
  have ht : 0 ≤ t := sub_nonneg.2 hup'
  have htL : t ≤ L := by dsimp [t]; exact_mod_cast (show (p : ℤ) - u ≤ L by omega)
  have htQ : t ≤ (Q : ℝ) ^ 2 := htL.trans (by exact_mod_cast hLQ)
  have ht2 : t ^ 2 ≤ n := (pow_le_pow_left₀ ht htL 2).trans (by exact_mod_cast hL)
  have herr : |((a : ℝ) - b * slope) * t| ≤ Q := by
    rw [abs_mul, abs_of_nonneg ht, abs_sub_comm]
    apply (mul_le_mul_of_nonneg_right hab ht).trans
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith only [htQ, hQ']
  have hcurv : slope * t ^ 2 / p ≤ 8 := by
    apply (div_le_iff₀ hp0).2
    nlinarith only [mul_le_mul hs4 ht2 (sq_nonneg _) (by norm_num), hu', hup']
  have hlo' : (n : ℝ) ^ 2 < (p : ℝ) * q := by exact_mod_cast hlo
  have hhi' : (p : ℝ) * q ≤ (n : ℝ) ^ 2 + 2 * n := by
    exact_mod_cast (show p * q ≤ n ^ 2 + 2 * n by nlinarith only [hhi])
  let e : ℝ := ((p : ℝ) * q - (n : ℝ) ^ 2) / p
  have he0 : 0 ≤ e := div_nonneg (sub_nonneg.2 hlo'.le) hp0.le
  have he4 : e ≤ 4 := by
    apply (div_le_iff₀ hp0).2
    linarith
  have hid : (a : ℝ) * p + b * q - ((a : ℝ) * u + b * ((n : ℝ) ^ 2 / u)) =
      ((a : ℝ) - b * slope) * t + b * (slope * t ^ 2 / p) + b * e := by
    dsimp [t, e, slope]
    field_simp
    ring
  have hcurve0 : 0 ≤ slope * t ^ 2 / p := by positivity
  have hlow := (abs_le.1 herr).1
  have hhigh := (abs_le.1 herr).2
  constructor <;> push_cast
  · linarith only [hid, hlow, mul_nonneg hb'.le hcurve0, mul_nonneg hb'.le he0]
  · linarith only [hid, hhigh, hbQ', hQ', mul_le_mul_of_nonneg_left hcurv hb'.le,
      mul_le_mul_of_nonneg_left he4 hb'.le]

end LegendreConjecture

/-- info: 'LegendreConjecture.exists_prime_of_half_sieve' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.exists_prime_of_half_sieve

/-- info: 'LegendreConjecture.factor_pairs_in_tangent_strip' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.factor_pairs_in_tangent_strip

/-- info: 'LegendreConjecture.halfSieveSum_error_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.halfSieveSum_error_le
