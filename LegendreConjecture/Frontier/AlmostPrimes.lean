module

public import LegendreConjecture.Frontier.PrimeGaps
public import LegendreConjecture.BlockSieve
import Mathlib.Tactic

/-! Almost-prime substitutes and the pointwise part of the logarithmic weighted sieve. -/

@[expose] public section

namespace LegendreConjecture

open Finset Filter
open scoped ArithmeticFunction.Omega

/-- An integer with at most `r` prime factors, with multiplicity, in the `n`-th square interval. -/
def AlmostPrimeBetweenSquares (r n : ℕ) : Prop :=
  ∃ m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Ω m ≤ r

theorem almostPrimeBetweenSquares_mono {r s n : ℕ} (hrs : r ≤ s)
    (h : AlmostPrimeBetweenSquares r n) : AlmostPrimeBetweenSquares s n := by
  obtain ⟨m, hm, hr⟩ := h
  exact ⟨m, hm, hr.trans hrs⟩

theorem almostPrimeBetweenSquares_95 {n : ℕ} (hn : 1 ≤ n) :
    AlmostPrimeBetweenSquares 95 n := by
  obtain ⟨m, hlo, hhi, hm⟩ := Brun.exists_cardFactors_le n hn
  exact ⟨m, ⟨hlo, hhi⟩, hm⟩

theorem legendre_iff_almostPrimeBetweenSquares_one :
    LegendreConjecture ↔ ∀ n : ℕ, 1 ≤ n → AlmostPrimeBetweenSquares 1 n := by
  constructor
  · intro h n hn
    obtain ⟨p, hp, hprime⟩ := h n hn
    exact ⟨p, hp, (ArithmeticFunction.cardFactors_apply_prime hprime).le⟩
  · intro h n hn
    obtain ⟨p, hp, hcount⟩ := h n hn
    have hpos : 0 < Ω p := ArithmeticFunction.cardFactors_pos_iff_one_lt.2
      ((hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)).trans_lt hp.1)
    exact ⟨p, hp, ArithmeticFunction.cardFactors_eq_one_iff_prime.1 (by omega)⟩

/-- With at most two prime factors, a witness of odd factor parity is prime. -/
theorem prime_of_cardFactors_le_two_of_odd {m : ℕ} (h : Ω m ≤ 2) (hodd : Odd (Ω m)) :
    m.Prime := by
  obtain ⟨a, ha⟩ := hodd
  exact ArithmeticFunction.cardFactors_eq_one_iff_prime.1 (by omega)

/-- A finite verified prefix and a weighted sieve tail cover every square interval. -/
theorem almostPrimeBetweenSquares_of_prefix_and_tail {N r : ℕ} (hr : 1 ≤ r)
    (hPrefix : LegendreThrough N)
    (hTail : ∀ n : ℕ, 1 ≤ n → N < n → AlmostPrimeBetweenSquares r n) :
    ∀ n : ℕ, 1 ≤ n → AlmostPrimeBetweenSquares r n := by
  intro n hn
  by_cases h : n ≤ N
  · obtain ⟨p, hp, hpP⟩ := hPrefix n hn h
    exact ⟨p, hp, (ArithmeticFunction.cardFactors_apply_prime hpP).trans_le hr⟩
  · exact hTail n hn (lt_of_not_ge h)

/-- The Richert factor penalty, counted with multiplicity. For squarefree `m` this is the
usual sum over distinct prime divisors below `y`. -/
noncomputable def richertPenalty (y : ℝ) (m : ℕ) : ℝ :=
  m.factorization.sum fun p k ↦ (k : ℝ) * max 0 (1 - Real.log p / Real.log y)

/-- Truncating the factor penalty at zero can only increase its sum. -/
theorem cardFactors_sub_log_div_le_richertPenalty (y : ℝ) (m : ℕ) :
    (Ω m : ℝ) - Real.log m / Real.log y ≤ richertPenalty y m := by
  simp only [richertPenalty, ArithmeticFunction.cardFactors_eq_sum_factorization,
    Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.cast_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  exact sum_le_sum fun p _ ↦ by
    rw [mul_div_assoc, ← mul_one_sub]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

/-- Richert's pointwise test. A positive residual weight bounds the number of prime factors. -/
theorem cardFactors_le_of_richertPenalty_lt {r m : ℕ} {y w : ℝ}
    (hsize : Real.log m / Real.log y ≤ (r : ℝ) + 1 - w)
    (hweight : richertPenalty y m < w) : Ω m ≤ r := by
  have h := cardFactors_sub_log_div_le_richertPenalty y m
  have hlt : (Ω m : ℝ) < (r : ℝ) + 1 := by linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)

/-- A positive logarithmically weighted sieve sum yields an almost prime in the interval. -/
theorem almostPrimeBetweenSquares_of_richert_sum_pos {n r : ℕ} {A : Finset ℕ} {y w : ℝ}
    (hA : ∀ m ∈ A, m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2))
    (hsize : ∀ m ∈ A, Real.log m / Real.log y ≤ (r : ℝ) + 1 - w)
    (hpos : 0 < ∑ m ∈ A, (w - richertPenalty y m)) :
    AlmostPrimeBetweenSquares r n := by
  by_contra h
  refine hpos.not_ge (sum_nonpos fun m hm ↦ sub_nonpos.mpr ?_)
  by_contra! hlt
  exact h ⟨m, hA m hm, cardFactors_le_of_richertPenalty_lt (hsize m hm) hlt⟩

/-- Counting the sifted set by its least prime factor gives the finite Buchstab decomposition.
All elements are greater than one, so each discarded element has a prime least factor. -/
theorem buchstab_card {A : Finset ℕ} {y z : ℕ} (hyz : y ≤ z)
    (hA : ∀ m ∈ A, 1 < m) :
    (A.filter fun m ↦ y ≤ m.minFac).card =
      (A.filter fun m ↦ z ≤ m.minFac).card +
        ∑ p ∈ (Ico y z).filter Nat.Prime, (A.filter fun m ↦ m.minFac = p).card := by
  let B := A.filter fun m ↦ y ≤ m.minFac ∧ m.minFac < z
  let P := (Ico y z).filter Nat.Prime
  have hsplit : (A.filter fun m ↦ z ≤ m.minFac) ∪ B = A.filter fun m ↦ y ≤ m.minFac := by
    ext x
    simp only [B, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, hzx⟩ | ⟨hx, hyx, _⟩)
      · exact ⟨hx, hyz.trans hzx⟩
      · exact ⟨hx, hyx⟩
    · rintro ⟨hx, hyx⟩
      rcases le_or_gt z x.minFac with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, hyx, h⟩
  have hdis : Disjoint (A.filter fun m ↦ z ≤ m.minFac) B := by
    rw [Finset.disjoint_left]
    intro m hmA hmB
    exact (mem_filter.mp hmB).2.2.not_ge (mem_filter.mp hmA).2
  rw [← hsplit, card_union_of_disjoint hdis]
  congr 1
  change B.card = ∑ p ∈ P, (A.filter fun m ↦ m.minFac = p).card
  calc
    B.card = ∑ p ∈ P, (B.filter fun m ↦ m.minFac = p).card := by
      apply card_eq_sum_card_fiberwise
      intro m hm
      obtain ⟨hmA, hlo, hhi⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi⟩, Nat.minFac_prime (by
        have := hA m hmA
        omega)⟩
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp (mem_filter.mp hp).1
      congr 1
      ext m
      simp only [B, mem_filter]
      constructor
      · rintro ⟨⟨hm, _, _⟩, heq⟩
        exact ⟨hm, heq⟩
      · rintro ⟨hm, rfl⟩
        exact ⟨⟨hm, hlo, hhi⟩, rfl⟩

/-- Chen's eventual two-factor conclusion for square intervals. -/
def ChenAlmostPrimes : Prop := ∀ᶠ n : ℕ in atTop, AlmostPrimeBetweenSquares 2 n

/-- Campbell's all-index three-factor conclusion. -/
def CampbellAlmostPrimes : Prop := ∀ n : ℕ, 1 ≤ n → AlmostPrimeBetweenSquares 3 n

/-- The weaker all-index bound obtained by Dudek and Johnston. -/
theorem almostPrimeBetweenSquares_four_of_campbell (h : CampbellAlmostPrimes) (n : ℕ)
    (hn : 1 ≤ n) : AlmostPrimeBetweenSquares 4 n :=
  almostPrimeBetweenSquares_mono (by decide) (h n hn)

end LegendreConjecture
