module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # A support lower bound for a simultaneous divisor test

Each subset indexes the product of its distinct prime labels. If the
empty coefficient is nonzero modulo a prime p, testing all products of p
labels forces many coefficients on the full products themselves.
-/

@[expose] public section

namespace LegendreConjecture.Erdos385.DivisorSupport

open Finset

variable {p : ℕ} [Fact p.Prime]

private theorem multiplicity {j : ℕ} (hj : j < p) :
    (((2 * p - 1 - j).choose (p - j) : ℕ) : ZMod p) = if j = 0 then 1 else 0 := by
  have hp := (Fact.out : p.Prime).pos
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
    (n := 2 * p - 1 - j) (k := p - j)
  rw [← ZMod.natCast_eq_natCast_iff] at h
  rw [h, show 2 * p - 1 - j = p - 1 - j + 1 * p by omega, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ hp, Nat.mod_eq_of_lt (show p - 1 - j < p by omega),
    Nat.div_eq_of_lt (show p - 1 - j < p by omega)]
  by_cases hj' : j = 0
  · subst j
    simp [Nat.div_self hp]
  · rw [Nat.mod_eq_of_lt (show p - j < p by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp [hj']

variable {α : Type*}

/-- Contribution of the proper divisors of a squarefree product. -/
def proper (w : Finset α → ZMod p) (A : Finset α) : ZMod p :=
  ∑ B ∈ A.powerset with B.card < A.card, w B

/-- Every nonempty proper subset occurs with multiplicity divisible by p. -/
theorem sum_proper (w : Finset α → ZMod p) (R : Finset α) (hr : R.card = 2 * p - 1) :
    ∑ A ∈ R.powersetCard p, proper w A = w ∅ := by
  classical
  have hp := (Fact.out : p.Prime).pos
  let F := R.powerset.filter (fun B => B.card < p)
  have he (A : Finset α) (ha : A ∈ R.powersetCard p) :
      proper w A = ∑ B ∈ F, if B ⊆ A then w B else 0 := by
    rw [← sum_filter]
    unfold proper
    refine sum_congr ?_ fun _ _ => rfl
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp ha
    ext B
    simp only [F, mem_filter, mem_powerset, hc]
    exact ⟨fun h => ⟨⟨h.1.trans hs, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [sum_congr rfl he, sum_comm]
  have hb (B : Finset α) (hB : B ∈ F) :
      (∑ A ∈ R.powersetCard p, if B ⊆ A then w B else 0) =
        if B = ∅ then w B else 0 := by
    obtain ⟨hs, hl⟩ := mem_filter.mp hB
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_powersetCard_subset B R p
      (mem_powerset.mp hs) hl.le, hr, multiplicity hl]
    simp [ite_mul]
  rw [sum_congr rfl hb]
  simp [F, hp]

/-- At least one full-product correction is needed per set of 2p-1 labels.
The inequality counts all such sets with their exact overlap. -/
theorem support_lower (w : Finset α → ZMod p) (hw : w ∅ ≠ 0)
    (P : Finset α) (hp : 2 * p - 1 ≤ P.card) :
    P.card.choose p ≤ (2 * p - 1).choose p *
      ((P.powersetCard p).filter fun A => proper w A ≠ 0).card := by
  classical
  let F := (P.powersetCard p).filter fun A => proper w A ≠ 0
  let k := 2 * p - 1
  have hpk : p ≤ k := by unfold k; omega
  have h₁ (R : Finset α) (hr : R ∈ P.powersetCard k) :
      1 ≤ ∑ A ∈ F, if A ⊆ R then 1 else 0 := by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hr
    obtain ⟨A, ha, hn⟩ := exists_ne_zero_of_sum_ne_zero
      ((sum_proper w R hc).trans_ne hw)
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact card_pos.mpr ⟨A, mem_filter.mpr
      ⟨mem_filter.mpr ⟨powersetCard_mono hs ha, hn⟩, (mem_powersetCard.mp ha).1⟩⟩
  have h₂ (A : Finset α) (ha : A ∈ F) :
      (∑ R ∈ P.powersetCard k, if A ⊆ R then 1 else 0) = (P.card - p).choose (k - p) := by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp (mem_filter.mp ha).1
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one,
      card_filter_powersetCard_subset A P k hs (hc.trans_le hpk), hc]
  have h := sum_le_sum h₁
  rw [sum_comm, sum_congr rfl h₂, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    mul_one, card_powersetCard] at h
  apply le_of_mul_le_mul_right _ (Nat.choose_pos (show k - p ≤ P.card - p by omega))
  rw [← Nat.choose_mul hpk]
  change P.card.choose k * k.choose p ≤ k.choose p * F.card * (P.card - p).choose (k - p)
  rw [mul_comm (P.card.choose k), mul_assoc]
  exact Nat.mul_le_mul_left _ h

/-- For an exact test the proper-divisor residue must be cancelled by
the coefficient of the product itself. -/
theorem full_product_lower (w : Finset α → ZMod p) (hw : w ∅ ≠ 0)
    (P : Finset α) (hp : 2 * p - 1 ≤ P.card)
    (he : ∀ A ∈ P.powersetCard p, ∑ B ∈ A.powerset, w B = 0) :
    P.card.choose p ≤ (2 * p - 1).choose p *
      ((P.powersetCard p).filter fun A => w A ≠ 0).card := by
  classical
  refine (support_lower w hw P hp).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro A hA
  obtain ⟨ha, hn⟩ := mem_filter.mp hA
  refine mem_filter.mpr ⟨ha, fun h => hn ?_⟩
  refine Eq.trans ?_ (he A ha)
  unfold proper
  apply sum_subset (filter_subset _ _)
  intro B hb ho
  have hs := mem_powerset.mp hb
  have hc := le_of_not_gt fun hl => ho (mem_filter.mpr ⟨hb, hl⟩)
  rwa [eq_of_subset_of_card_le hs hc]

private theorem triangular (k : ℕ) (hk : k < p) :
    ∃ f : ℕ → ZMod p, f 0 = 1 ∧ ∀ m ≤ k,
      ∑ j ∈ range m, m.choose j * f j = if m = 1 then 1 else 0 := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, rfl, ?_⟩
    intro m hm
    simp [show m = 0 by omega]
  | succ k ih =>
    obtain ⟨f, hf, he⟩ := ih (by omega)
    by_cases h : k = 0
    · subst k
      refine ⟨f, hf, ?_⟩
      intro m hm
      interval_cases m <;> simp [hf]
    let x : ZMod p := ∑ j ∈ range k, (k + 1).choose j * f j
    let g : ℕ → ZMod p := fun j => if j = k then -x / (↑(k + 1) : ZMod p) else f j
    have hg (m : ℕ) (hm : m ≤ k) (l : ℕ) :
        ∑ j ∈ range m, l.choose j * g j = ∑ j ∈ range m, l.choose j * f j := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      simp [g, show j ≠ k by omega]
    refine ⟨g, by simp [g, Ne.symm h, hf], ?_⟩
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hl
    · have hu : (↑(k + 1) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hk
      rw [sum_range_succ, hg k le_rfl, Nat.choose_succ_self_right,
        ite_eq_right (show k + 1 ≠ 1 by omega)]
      change x + (↑(k + 1) : ZMod p) * g k = 0
      rw [show g k = _ from ite_eq_left (rfl : k = k), mul_div_cancel₀ _ hu, add_neg_cancel]
    · rw [hg m (by omega), he m (by omega)]

/-- The converse below the characteristic. The same coefficients work
for every subset of fewer than p distinct positions. -/
theorem exists_proper_test (p : ℕ) [Fact p.Prime] :
    ∃ f : ℕ → ZMod p, f 0 = 1 ∧ ∀ (A : Finset α), A.card < p →
      proper (fun B => f B.card) A = if A.card = 1 then 1 else 0 := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨f, hf, he⟩ := triangular (p - 1) (p := p) (by omega)
  refine ⟨f, hf, fun A hA => ?_⟩
  rw [proper, sum_filter, sum_powerset]
  let g (j : ℕ) := if j < A.card then f j else 0
  change ∑ j ∈ range (A.card + 1), ∑ B ∈ A.powersetCard j, g B.card = _
  simp_rw [sum_powersetCard, nsmul_eq_mul]
  rw [sum_range_succ, show g A.card = 0 from ite_eq_right (lt_irrefl _), mul_zero, add_zero,
    ← he A.card (by omega)]
  exact sum_congr rfl fun j hj => by rw [show g j = f j from ite_eq_left (mem_range.mp hj)]

/-- Prime factors are indexed by occurrence so repeated factors are
counted separately. No term uses the entire set of positions. -/
theorem exists_quotient_test (p : ℕ) [Fact p.Prime] :
    ∃ f : ℕ → ZMod p, f 0 = 1 ∧ ∀ q : ℕ, q.primeFactorsList.length < p →
      proper (fun B => f B.card) (range q.primeFactorsList.length) =
        if q.Prime then 1 else 0 := by
  obtain ⟨f, hf, he⟩ := exists_proper_test (α := ℕ) p
  refine ⟨f, hf, fun q hq => ?_⟩
  rw [he _ (by simpa using hq), card_range, ← ArithmeticFunction.cardFactors_apply]
  simp only [ArithmeticFunction.cardFactors_eq_one_iff_prime]

end LegendreConjecture.Erdos385.DivisorSupport
