module

public import LegendreConjecture.Basic
public import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Charging empty intervals between squares to disjoint parts of prime gaps
-/

public section

namespace LegendreConjecture.GapPacking

open Finset

/-- The next prime after a prime index. -/
@[expose] noncomputable def following (p : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)

/-- Indices of empty square intervals in one dyadic block. -/
def emptyIndices (N : ℕ) : Finset ℕ :=
  (Ico N (2 * N)).filter (fun n ↦ (primesBetweenSquares n) = ∅)

/-- Prime starting points for gaps long enough to enclose a square interval in the block. -/
noncomputable def longGapStarts (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioo (N ^ 2 / 2) ((2 * N) ^ 2)).filter
    (fun p ↦ p.Prime ∧ 2 * N + 3 ≤ following p - p)

theorem mem_longGapStarts {N p : ℕ} :
    p ∈ longGapStarts N ↔
      p ∈ Ioo (N ^ 2 / 2) ((2 * N) ^ 2) ∧ p.Prime ∧ 2 * N + 3 ≤ following p - p := by
  classical
  exact mem_filter

theorem mem_emptyIndices {N n : ℕ} :
    n ∈ emptyIndices N ↔ n ∈ Ico N (2 * N) ∧ primesBetweenSquares n = ∅ :=
  mem_filter

/-- An empty square interval lies strictly inside a qualifying consecutive-prime gap. -/
theorem surrounding_gap {N n : ℕ} (hN : 2 ≤ N) (hn : n ∈ emptyIndices N) :
    ∃ p ∈ longGapStarts N, p < n ^ 2 ∧ (n + 1) ^ 2 < following p := by
  classical
  obtain ⟨hnI, he⟩ := mem_filter.mp hn
  obtain ⟨hnl, hnu⟩ := mem_Ico.mp hnI
  have hn2 : 2 ≤ n := hN.trans hnl
  have hsq2 : 4 ≤ n ^ 2 := by nlinarith
  obtain ⟨r, hr, hrl, hru⟩ := Nat.exists_prime_lt_and_le_two_mul (n ^ 2 / 2) (by omega)
  have hrs : r ∈ (n ^ 2).primesLE := Nat.mem_primesLE.mpr ⟨by omega, hr⟩
  let p := (n ^ 2).primesLE.max' ⟨r, hrs⟩
  have hpS : p ∈ (n ^ 2).primesLE := max'_mem _ _
  obtain ⟨hple, hp⟩ := Nat.mem_primesLE.mp hpS
  have hplt : p < n ^ 2 := by
    refine lt_of_le_of_ne hple ?_
    intro heq
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (heq ▸ hp)
  have hrp : r ≤ p := le_max' _ _ hrs
  have hpq : p < following p := by
    simpa [following, Nat.nth_count hp] using
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (Nat.count Nat.Prime p)))
  have hq := Nat.prime_nth_prime (Nat.count Nat.Prime p + 1)
  change (following p).Prime at hq
  have hql : n ^ 2 < following p := by
    by_contra! hle
    exact hpq.not_ge (le_max' _ _ (Nat.mem_primesLE.mpr ⟨hle, hq⟩))
  have hqu : (n + 1) ^ 2 < following p := by
    by_contra! hle
    have hne : following p ≠ (n + 1) ^ 2 := by
      rintro heq
      exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (heq ▸ hq)
    have hin := LegendreConjecture.mem_primesBetweenSquares.mpr ⟨⟨hql, hle.lt_of_ne hne⟩, hq⟩
    simp [he] at hin
  refine ⟨p, mem_filter.mpr ⟨mem_Ioo.mpr ⟨?_, ?_⟩, hp, ?_⟩, hplt, hqu⟩
  · exact (Nat.div_le_div_right (Nat.pow_le_pow_left hnl 2)).trans_lt (hrl.trans_le hrp)
  · exact hplt.trans_le (Nat.pow_le_pow_left hnu.le 2)
  · have hwidth : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega

private theorem disjoint_cells (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (fun n ↦ Ico (n ^ 2) ((n + 1) ^ 2)) := by
  intro n _ m _ hne
  apply Finset.disjoint_left.mpr
  intro x hxn hxm
  obtain ⟨hxn1, hxn2⟩ := mem_Ico.mp hxn
  obtain ⟨hxm1, hxm2⟩ := mem_Ico.mp hxm
  rcases lt_or_gt_of_ne hne with h | h
  · exact hxn2.not_ge ((Nat.pow_le_pow_left h 2).trans hxm1)
  · exact hxm2.not_ge ((Nat.pow_le_pow_left h 2).trans hxn1)

/-- Each skipped cell consumes its entire width in a qualifying prime gap. The two outermost
units of each prime gap are reserved by strict inequalities at the bounding squares. -/
theorem missed_width_le_gap_mass {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ emptyIndices N, (2 * n + 1) ≤
      ∑ p ∈ longGapStarts N, (following p - p - 2) := by
  classical
  let cell := fun n : ℕ ↦ Ico (n ^ 2) ((n + 1) ^ 2)
  let gap := fun p : ℕ ↦ Ico (p + 1) (following p - 1)
  have hle : (emptyIndices N).biUnion cell ⊆ (longGapStarts N).biUnion gap := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_biUnion.mp hx
    obtain ⟨p, hp, hpl, hqu⟩ := surrounding_gap hN hn
    obtain ⟨hlo, hup⟩ := mem_Ico.mp hxn
    exact mem_biUnion.mpr ⟨p, hp, mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hcardcell (n : ℕ) : (cell n).card = 2 * n + 1 := by
    simp only [cell, Nat.card_Ico]
    rw [show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring]
    omega
  have hcardgap (p : ℕ) : (gap p).card = following p - p - 2 := by
    simp only [gap, Nat.card_Ico]
    omega
  calc
    _ = ((emptyIndices N).biUnion cell).card := by
      rw [card_biUnion (disjoint_cells _)]
      exact sum_congr rfl fun n _ ↦ (hcardcell n).symm
    _ ≤ ((longGapStarts N).biUnion gap).card := card_le_card hle
    _ ≤ ∑ p ∈ longGapStarts N, (gap p).card := card_biUnion_le
    _ = _ := sum_congr rfl fun p _ ↦ hcardgap p

/-- The dyadic exceptional count loses exactly one factor of the minimum square-interval width. -/
theorem missed_count_le_gap_mass {N : ℕ} (hN : 2 ≤ N) :
    (emptyIndices N).card * (2 * N + 1) ≤
      ∑ p ∈ longGapStarts N, (following p - p - 2) := by
  calc
    _ = ∑ _ ∈ emptyIndices N, (2 * N + 1) := by simp
    _ ≤ ∑ n ∈ emptyIndices N, (2 * n + 1) := by
      apply sum_le_sum
      intro n hn
      have h := (mem_Ico.mp (mem_filter.mp hn).1).1
      omega
    _ ≤ _ := missed_width_le_gap_mass hN

/-- If more disjoint blocks fit into a dyadic interval than there are empty
cells, one full block of consecutive square intervals contains primes. -/
theorem exists_run_of_prime_cells {N K : ℕ}
    (hsize : ((emptyIndices N).card + 1) * K ≤ N) :
    ∃ L : ℕ, N ≤ L ∧ L + K ≤ 2 * N ∧
      ∀ n ∈ Ico L (L + K), (primesBetweenSquares n).Nonempty := by
  classical
  by_contra h
  let E := emptyIndices N
  let start (j : Fin (E.card + 1)) := N + j.val * K
  have hstart (j : Fin (E.card + 1)) : N ≤ start j ∧ start j + K ≤ 2 * N := by
    have hj : j.val + 1 ≤ E.card + 1 := j.isLt
    have hle := (Nat.mul_le_mul_right K hj).trans hsize
    dsimp [start]
    rw [Nat.succ_mul] at hle
    omega
  have hex (j : Fin (E.card + 1)) :
      ∃ n : ℕ, n ∈ Ico (start j) (start j + K) ∧ n ∈ E := by
    by_contra! hh
    apply h
    refine ⟨start j, (hstart j).1, (hstart j).2, ?_⟩
    intro n hn
    apply nonempty_iff_ne_empty.mpr
    intro hempty
    apply hh n hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(hstart j).1.trans hl, hu.trans_le (hstart j).2⟩, hempty⟩
  choose f hblock hE using hex
  let g (j : Fin (E.card + 1)) : E := ⟨f j, hE j⟩
  have ordered {i j : Fin (E.card + 1)} (hij : i.val < j.val) : f i < f j := by
    have hle := Nat.mul_le_mul_right K (show i.val + 1 ≤ j.val from hij)
    rw [Nat.succ_mul] at hle
    have hi := (mem_Ico.mp (hblock i)).2
    have hj := (mem_Ico.mp (hblock j)).1
    dsimp [start] at hi hj
    omega
  have hinj : Function.Injective g := by
    intro i j heq
    have hf : f i = f j := congrArg Subtype.val heq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact ((ordered h).ne hf).elim
    · exact h
    · exact ((ordered h).ne hf.symm).elim
  have hcard := Fintype.card_le_of_injective g hinj
  simp at hcard

private theorem lower_margin {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hlt : p < n ^ 2) :
    p + 2 ≤ n ^ 2 := by
  by_contra! hbad
  have he : p = (n - 1) * (n + 1) := by
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    have : (n - 1) * (n + 1) + 1 = n ^ 2 := by
      conv_rhs => rw [← hsub]
      conv_lhs => arg 1; arg 2; rw [← hsub]
      ring
    omega
  have hd : n - 1 ∣ p := he ▸ dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · nlinarith [Nat.sub_add_cancel (show 1 ≤ n by omega)]

/-- The factorization of `n² - 1` improves the pointwise additive gap margin beyond
any checked prefix that contains the first two square intervals. -/
theorem legendre_of_gap_le_two_sqrt_add_five_of_prefix {N : ℕ} (hN : 2 ≤ N)
    (hPrefix : ∀ n : ℕ, 1 ≤ n → n ≤ N → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime)
    (h : ∀ p : ℕ, p.Prime → N ^ 2 / 2 < p → following p - p ≤ 2 * p.sqrt + 5) :
    LegendreConjecture := by
  intro n hn
  by_cases hsmall : n ≤ N
  · exact hPrefix n hn hsmall
  by_contra he
  have hnone : primesBetweenSquares n = ∅ := eq_empty_iff_forall_notMem.mpr (by
    intro p hp
    exact he ⟨p, (mem_primesBetweenSquares.mp hp).1, (mem_primesBetweenSquares.mp hp).2⟩)
  have hem : n ∈ emptyIndices n := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, hnone⟩
  obtain ⟨p, hp, hpL, hpR⟩ := surrounding_gap (by omega : 2 ≤ n) hem
  obtain ⟨hpI, hpr, _⟩ := mem_filter.mp hp
  have hp1 := (mem_Ioo.mp hpI).1
  have hlim := h p hpr
    ((Nat.div_le_div_right (Nat.pow_le_pow_left (by omega : N ≤ n) 2)).trans_lt hp1)
  have hleft := lower_margin (by omega : 3 ≤ n) hpr hpL
  have hs := Nat.sqrt_lt'.mpr hpL
  have hw : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  omega

/-- The additive gap criterion using the original 1024-interval kernel certificate. -/
theorem legendre_of_gap_le_two_sqrt_add_five
    (h : ∀ p : ℕ, p.Prime → 1024 ^ 2 / 2 < p → following p - p ≤ 2 * p.sqrt + 5) :
    LegendreConjecture :=
  legendre_of_gap_le_two_sqrt_add_five_of_prefix (by decide)
    (fun _ hn hN ↦ exists_prime_between_squares_of_le_1024 hn hN) h

end LegendreConjecture.GapPacking

/-- info: 'LegendreConjecture.GapPacking.legendre_of_gap_le_two_sqrt_add_five' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.GapPacking.legendre_of_gap_le_two_sqrt_add_five
