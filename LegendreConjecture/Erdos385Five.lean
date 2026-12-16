module

public import LegendreConjecture.Erdos385
public import LegendreConjecture.Frontier.AlmostPrimes
public import LegendreConjecture.HarmanLedger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The five-factor sieve for the partner of a prime

The finite parts of the argument are the exponent choices for the
Robert–Sargos estimate, the strict sieve margin and the extraction
of candidates. The estimates for exponential sums are used on paper.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Five

open Finset Real
open scoped ArithmeticFunction.Omega

/-- The exponent of the remaining sieve level after separating a prime
of exponent g. The analytic proof uses slightly smaller levels. -/
def level (g : ℝ) : ℝ :=
  if g ≤ 2 / 25 then 3 / 20 else if g ≤ 1 / 9 then (1 - 5 * g) / 4
  else if g ≤ 2 / 13 then (1 - 4 * g) / 5 else (1 - 5 * g) / 3

theorem level_range {g : ℝ} (hg : g < 1 / 5) :
    0 < level g ∧ level g ≤ 3 / 20 ∧ g + level g < 1 / 4 := by
  unfold level
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The first and last gaps in the ordered offsets 0, g, j, g+j
are min(g,j). The middle gap is |g-j|. -/
theorem gaps {g j : ℝ} (hg : g < 1 / 5)
    (hj : j < level g) :
    min g j < 1 - 4 * (g + j) ∧ |g - j| < 1 - 4 * (g + j) := by
  unfold level at hj
  rw [abs_lt]
  split_ifs at hj <;> constructor
  all_goals first | (apply lt_of_le_of_lt (min_le_left _ _); linarith) |
    (apply lt_of_le_of_lt (min_le_right _ _); linarith) | (constructor <;> linarith)

/-- Choose a standalone factor, or use the second derivative bound when
the short factor has exponent below one third. -/
theorem grouping {g j z : ℝ} (hg : g < 1 / 5)
    (hj : j < level g) (hz : z ≤ 1 / 2) :
    (z < 1 / 3 ∧ z + (g + j) < 1 / 2) ∨
      ∃ u ∈ ({0, g, j, g + j} : Finset ℝ),
        2 * (g + j) < z + u ∧ z + u < 1 - 2 * (g + j) := by
  have h := (level_range hg).2.2
  obtain ⟨hs, hm⟩ := gaps hg hj
  rw [abs_lt] at hm
  by_cases h₀ : z ≤ g + j
  · left
    constructor <;> linarith
  right
  by_cases h₁ : 2 * (g + j) < z
  · exact ⟨0, by simp, by linarith, by linarith⟩
  by_cases h₂ : 2 * (g + j) < z + min g j
  · refine ⟨min g j, ?_, h₂, by linarith⟩
    rcases min_choice g j with he | he <;> simp [he]
  by_cases h₃ : 2 * (g + j) < z + max g j
  · refine ⟨max g j, ?_, h₃, ?_⟩
    · rcases max_choice g j with he | he <;> simp [he]
    · rcases le_total g j with hgj | hgj
      · rw [min_eq_left hgj] at h₂
        rw [max_eq_right hgj]
        linarith
      · rw [min_eq_right hgj] at h₂
        rw [max_eq_left hgj]
        linarith
  exact ⟨g + j, by simp, by linarith, by linarith [min_add_max g j]⟩

/-- The four relative exponents in the Robert–Sargos bound each save
strictly more than the cost of summing the Fourier harmonics. -/
theorem saving {t u w : ℝ} (hw : w ≤ t) (hl : 2 * t < u) (hu : u < 1 - 2 * t) :
    w < (u + 2 * t) / 4 ∧ w < (1 + t + w - u) / 4 ∧ w < u / 2 ∧ w < (1 + w - t) / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The four exact integrals from the successive upper-sieve levels. -/
def loss : ℝ := 20 / 3 * log (8 / 5) - 1 + 4 * log (25 / 18) + 5 * log (18 / 13) +
  5 / 4 * log (9 / 13) + 3 * log (13 / 10)

open HarmanLedger in
theorem strict_margin : loss + 9 / 100 < 5 * log 3 := by
  have h₁ := log_le_two_terms (v := 3 / 13) (by norm_num) (by norm_num)
  have h₂ := log_le_two_terms (v := 7 / 43) (by norm_num) (by norm_num)
  have h₃ := log_le_two_terms (v := 5 / 31) (by norm_num) (by norm_num)
  have h₄ := (log_series_remainder (v := 2 / 11) (by norm_num) (by norm_num) 2).1
  have h₅ := log_le_two_terms (v := 3 / 23) (by norm_num) (by norm_num)
  rw [show (1 + 3 / 13 : ℝ) / (1 - 3 / 13) = 8 / 5 by norm_num] at h₁
  rw [show (1 + 7 / 43 : ℝ) / (1 - 7 / 43) = 25 / 18 by norm_num] at h₂
  rw [show (1 + 5 / 31 : ℝ) / (1 - 5 / 31) = 18 / 13 by norm_num] at h₃
  rw [show (1 + 2 / 11 : ℝ) / (1 - 2 / 11) = (9 / 13 : ℝ)⁻¹ by norm_num, log_inv] at h₄
  rw [show (1 + 3 / 23 : ℝ) / (1 - 3 / 23) = 13 / 10 by norm_num] at h₅
  norm_num [sum_range_succ] at h₄
  unfold loss
  linarith [Real.log_three_gt_d9]

/-- The portion retained by the Richert weight. -/
def kept (P : Finset ℕ) (q : ℕ → ℕ) (y η : ℝ) : Finset ℕ :=
  P.filter fun p => richertPenalty y (q p) < η

theorem five_factors {P : Finset ℕ} {q : ℕ → ℕ} {y η : ℝ}
    (hs : ∀ p ∈ P, log (q p) / log y ≤ 6 - η) {p : ℕ} (hp : p ∈ kept P q y η) :
    Ω (q p) ≤ 5 := by
  obtain ⟨hm, hw⟩ := mem_filter.mp hp
  exact cardFactors_le_of_richertPenalty_lt (by norm_num; exact hs p hm) hw

/-- A signed sum with the prime logarithm gives many distinct labels. -/
theorem supply (P : Finset ℕ) (q : ℕ → ℕ) {y η B : ℝ}
    (hη : η ≤ 1) (hp : ∀ p ∈ P, 0 ≤ log p ∧ log p ≤ B) :
    ∑ p ∈ P, log p * (η - richertPenalty y (q p)) ≤ (kept P q y η).card * B := by
  have he : (kept P q y η).card * B = ∑ _p ∈ kept P q y η, B := by simp
  rw [he, kept, sum_filter]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hl, hu⟩ := hp p h
  split
  · have hn : 0 ≤ richertPenalty y (q p) := by
      unfold richertPenalty Finsupp.sum
      exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (le_max_left _ _)
    exact (mul_le_of_le_one_right hl (by linarith : η - richertPenalty y (q p) ≤ 1)).trans hu
  · exact mul_nonpos_of_nonneg_of_nonpos hl (by linarith)

/-- Count proper subsets of j prime-factor positions. For squarefree q
these label exactly the proper divisors with j prime factors. -/
def slices (q j : ℕ) : ℤ :=
  (((range (Ω q)).powersetCard j).filter fun B => B.card < Ω q).card

theorem slices_eq (q j : ℕ) :
    slices q j = if j < Ω q then ((Ω q).choose j : ℤ) else 0 := by
  unfold slices
  split
  · rename_i h
    rw [filter_true_of_mem (fun a ha => (mem_powersetCard.mp ha).2.trans_lt h),
      card_powersetCard, card_range]
  · rename_i h
    have hm : (((range (Ω q)).powersetCard j).filter fun B => B.card < Ω q) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨ha, hh⟩ := mem_filter.mp ha
      exact h ((mem_powersetCard.mp ha).2.symm.trans_lt hh)
    rw [hm, card_empty, Nat.cast_zero]

def score (q : ℕ) : ℤ := 30 - 15 * slices q 1 + 5 * slices q 2 - slices q 4

theorem score_eq {q : ℕ} (h : 1 < q) (hk : Ω q ≤ 6) :
    score q = if q.Prime then 30 else 0 := by
  have hl := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr h
  simp only [score, slices_eq, ← ArithmeticFunction.cardFactors_eq_one_iff_prime]
  generalize Ω q = k at *
  interval_cases k <;> norm_num [Nat.choose]

/-- Evaluate the three shared sums on the positive part of the sieve. -/
theorem prime_mass (P : Finset ℕ) (q : ℕ → ℕ) {y η : ℝ}
    (hs : ∀ p ∈ P, log (q p) / log y ≤ 6 - η) (hq : ∀ p ∈ P, 1 < q p) :
    ∑ p ∈ kept P q y η, score (q p) =
      30 * ((kept P q y η).filter fun p => (q p).Prime).card := by
  have h (p : ℕ) (hp : p ∈ kept P q y η) :=
    score_eq (hq p (mem_filter.mp hp).1) ((five_factors hs hp).trans (by decide : 5 ≤ 6))
  rw [sum_congr rfl h, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

private theorem choose_three {k : ℕ} (hk : 6 ≤ k) :
    5 * k ≤ k.choose 3 + 15 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    have ht : 15 ≤ k.choose 2 := Nat.choose_le_choose 2 h
    rw [Nat.choose_succ_succ k 2, show Nat.succ 2 = 3 by rfl]
    omega

private theorem tail {k : ℕ} (hk : 6 ≤ k) :
    30 - 15 * (k : ℤ) + 5 * (k.choose 2 : ℤ) - k.choose 4 ≤ 0 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    have ht := choose_three h
    rw [Nat.choose_succ_succ k 1, Nat.choose_succ_succ k 3, Nat.choose_one_right,
      show Nat.succ 1 = 2 by rfl, show Nat.succ 3 = 4 by rfl]
    omega

/-- The same three sums give a lower bound on any set of candidate
partners, even before sieving. -/
theorem score_le {q : ℕ} (hq : 1 < q) :
    score q ≤ if q.Prime then 30 else 0 := by
  by_cases hk : Ω q ≤ 6
  · exact (score_eq hq hk).le
  have hn : ¬q.Prime := fun h => hk ((ArithmeticFunction.cardFactors_apply_prime h).le.trans
    (by decide : 1 ≤ 6))
  simp only [score, slices_eq, ite_eq_right hn, ite_eq_left (show 1 < Ω q by omega),
    ite_eq_left (show 2 < Ω q by omega), ite_eq_left (show 4 < Ω q by omega), Nat.choose_one_right]
  exact tail (by omega)

/-- A positive total on any subset of eligible rows yields an actual witness. -/
theorem gain_of_positive_sum {n h : ℕ} (P : Finset ℕ) (q : ℕ → ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ q p ∧ p * q p < n ∧ n + h < p * q p + p)
    (hpos : 0 < ∑ p ∈ P, score (q p)) : n + h < F n := by
  by_contra hn
  apply hpos.not_ge
  apply sum_nonpos
  intro p hm
  obtain ⟨hpr, hl, hu, hh⟩ := hp p hm
  apply (score_le (hpr.one_lt.trans_le hl)).trans
  have hnp : ¬ (q p).Prime := fun hq => hn (gain_of_semiprime hpr hq hl hu hh)
  simp [hnp]

end LegendreConjecture.Erdos385.Five
