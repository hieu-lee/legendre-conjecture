module

public import LegendreConjecture.Erdos385PrimeRows
public import LegendreConjecture.Erdos385Signs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Perturbations invisible to separate linear tests

At one grid start, the same pair of complementary weights erases all
active products at every shift. The running prime count changes by at
most one, with simultaneous square-root bounds for a family of tests.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Finset

/-- Smaller prime labels in the union over all shifts. -/
def nearPool (X a : ℕ) : Finset ℕ :=
  (Icc a (a + gridStep X)).biUnion (nearPrimes X)

def gridMate (X a p : ℕ) : ℕ := (a + gridStep X) / p

theorem nearPool_pair {X a p : ℕ} (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (hp : p ∈ nearPool X a) :
    p ∈ X.sqrt.primesLE ∧ gridMate X a p ∈ (4 * X.sqrt).primesLE ∧
      X.sqrt < gridMate X a p ∧ gridMate X a (gridMate X a p) = p := by
  obtain ⟨b, hb, hp⟩ := mem_biUnion.mp hp
  obtain ⟨he, hf⟩ := nearPrime_partners hb hp
  obtain ⟨hp, hq, _, hl, hu, hm, hj⟩ := mem_nearPrimes.mp hp
  have h₁ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have h₂ := (mem_filter.mp ha).2
  rw [mem_Icc] at hb
  have hq₁ : X.sqrt < b / p := by
    by_contra! h
    have h₃ := Nat.mul_le_mul_left p h
    have h₄ := Nat.mul_le_mul_right X.sqrt hu.le
    nlinarith [Nat.sqrt_le' X]
  have hq₂ : b / p ≤ 4 * X.sqrt := by
    by_contra! h
    have h₃ := Nat.mul_le_mul_left p h.le
    have h₄ := Nat.mul_le_mul_right X.sqrt hl.le
    nlinarith [Nat.lt_succ_sqrt' X]
  unfold gridMate
  rw [he]
  exact ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, Nat.mem_primesLE.mpr ⟨hq₂, hq⟩, hq₁, hf⟩

/-- Opposite changes at the ends of an edge. -/
def pairChange (X a : ℕ) (σ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ p ∈ nearPool X a, σ p * ((if p = i then 1 else 0) - (if gridMate X a p = i then 1 else 0))

theorem pairChange_sum {X a : ℕ} (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (σ f : ℕ → ℝ) :
    (∑ i ∈ (4 * X.sqrt).primesLE, pairChange X a σ i * f i) =
      ∑ p ∈ nearPool X a, σ p * (f p - f (gridMate X a p)) := by
  simp only [pairChange, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hl, hu, _⟩ := nearPool_pair ha hN hp
  obtain ⟨hl, hpr⟩ := Nat.mem_primesLE.mp hl
  have hmem := Nat.mem_primesLE.mpr ⟨show p ≤ 4 * X.sqrt by omega, hpr⟩
  simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq, hmem, hu, ite_true]

theorem pairChange_at_pair {X a p : ℕ} (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (hp : p ∈ nearPool X a) (σ : ℕ → ℝ) :
    pairChange X a σ p = σ p ∧ pairChange X a σ (gridMate X a p) = -σ p := by
  obtain ⟨hl, _, hu, hrev⟩ := nearPool_pair ha hN hp
  have hl' := (Nat.mem_primesLE.mp hl).1
  have hpq : p < gridMate X a p := hl'.trans_lt hu
  constructor
  · rw [pairChange, sum_eq_single_of_mem _ hp]
    · simp [hpq.ne']
    · intro i hi hne
      have hm := (nearPool_pair ha hN hi).2.2.1
      simp [hne, (hl'.trans_lt hm).ne']
  · rw [pairChange, sum_eq_single_of_mem _ hp]
    · simp [hpq.ne]
    · intro i hi hne
      obtain ⟨hi', _, _, hr⟩ := nearPool_pair ha hN hi
      have hn : gridMate X a i ≠ gridMate X a p :=
        fun he => hne (hr.symm.trans ((congrArg (gridMate X a) he).trans hrev))
      simp [hn, ((Nat.mem_primesLE.mp hi').1.trans_lt hu).ne]

theorem pairChange_zero {X a i : ℕ} (σ : ℕ → ℝ) (hi : i ∉ nearPool X a)
    (hj : i ∉ (nearPool X a).image (gridMate X a)) : pairChange X a σ i = 0 := by
  refine sum_eq_zero fun p hp => ?_
  have h : p ≠ i := by rintro rfl; exact hi hp
  have h' : gridMate X a p ≠ i := by rintro rfl; exact hj (mem_image_of_mem _ hp)
  simp [h, h']

/-- As the smaller labels increase, the larger ones decrease. After both
ends of an edge have entered the initial segment their changes cancel. -/
theorem pairChange_prefix {X a : ℕ} (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    {σ : ℕ → ℝ} (hs : BalancedSigns (nearPool X a) σ) (k : ℕ) :
    |∑ i ∈ k.primesLE, pairChange X a σ i| ≤ 1 := by
  have hsum : (∑ i ∈ k.primesLE, pairChange X a σ i) =
      ∑ p ∈ nearPool X a, σ p *
        ((if p ≤ k then 1 else 0) - (if gridMate X a p ≤ k then 1 else 0)) := by
    unfold pairChange
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hl, hu, _⟩ := nearPool_pair ha hN hp
    have hp' := (Nat.mem_primesLE.mp hl).2
    have hq' := (Nat.mem_primesLE.mp hu).2
    rw [← mul_sum, sum_sub_distrib]
    simp [Nat.mem_primesLE, hp', hq']
  rw [hsum]
  by_cases h : k ≤ X.sqrt
  · refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) (hs.2 k)
    intro p hp
    simp only [ite_eq_right (h.trans_lt (nearPool_pair ha hN hp).2.2.1).not_ge, sub_zero]
  · refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_)))
      (hs.2 ((a + gridStep X) / (k + 1)))
    intro p hp
    obtain ⟨hpN, hpr⟩ := Nat.mem_primesLE.mp (nearPool_pair ha hN hp).1
    have he : k < gridMate X a p ↔ p ≤ (a + gridStep X) / (k + 1) := by
      rw [gridMate, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hpr.pos,
        Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
    simp only [ite_eq_left (show p ≤ k by omega), ← he]
    by_cases hq : k < gridMate X a p
    · rw [ite_eq_right hq.not_ge, ite_eq_left hq, sub_zero]
    · rw [ite_eq_left (not_lt.mp hq), ite_eq_right hq, sub_self]

/-- A perturbation supported on the matched primes, balanced in every
initial segment and with opposite unit changes on every active pair. -/
structure PairPerturbation (X a : ℕ) (e : ℕ → ℝ) : Prop where
  values : ∀ i, e i = 0 ∨ e i = 1 ∨ e i = -1
  support : ∀ i, e i ≠ 0 → i ∈ nearPool X a ∨ i ∈ (nearPool X a).image (gridMate X a)
  prefix_bound : ∀ k : ℕ, |∑ i ∈ k.primesLE, e i| ≤ 1
  opposite : ∀ b ∈ Icc a (a + gridStep X), ∀ p ∈ nearPrimes X b,
    (e p = 1 ∨ e p = -1) ∧ e (b / p) = -e p

theorem pairPerturbation_of_balanced {X a : ℕ} (ha : a ∈ innerStarts X)
    (hN : 100 ≤ X.sqrt) {σ : ℕ → ℝ} (hσ : BalancedSigns (nearPool X a) σ) :
    PairPerturbation X a (pairChange X a σ) := by
  refine ⟨?_, ?_, pairChange_prefix ha hN hσ, ?_⟩
  · intro i
    by_cases hi : i ∈ nearPool X a
    · rw [(pairChange_at_pair ha hN hi σ).1]
      exact Or.inr (hσ.1 _ hi)
    by_cases hj : i ∈ (nearPool X a).image (gridMate X a)
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
      rw [(pairChange_at_pair ha hN hp σ).2]
      rcases hσ.1 _ hp with hh | hh <;> simp [hh]
    exact Or.inl (pairChange_zero σ hi hj)
  · intro i hi
    by_contra! hn
    exact hi (pairChange_zero σ hn.1 hn.2)
  · intro b hb p hp
    have hm : p ∈ nearPool X a := mem_biUnion.mpr ⟨b, hb, hp⟩
    have he : gridMate X a p = b / p := (nearPrime_partners hb hp).1
    rw [← he, (pairChange_at_pair ha hN hm σ).1, (pairChange_at_pair ha hN hm σ).2]
    exact ⟨hσ.1 _ hm, rfl⟩

/-- A single perturbation controls all the tests, with a bound depending
only on their squared variation across the matching. -/
theorem exists_pairPerturbation {ι : Type*} {X a : ℕ} (ha : a ∈ innerStarts X)
    (hN : 100 ≤ X.sqrt) (f : ι → ℕ → ℝ) (V L : ι → ℝ)
    (hV : ∀ i, 0 < V i) (hL : ∀ i, 0 < L i)
    (hv : ∀ i, ∑ p ∈ nearPool X a, (f i p - f i (gridMate X a p)) ^ 2 ≤ V i)
    (hc : ∀ T : Finset ι, ∑ i ∈ T, Real.exp (-L i) ≤ 1 / 4) :
    ∃ e, PairPerturbation X a e ∧ ∀ i,
      |∑ p ∈ (4 * X.sqrt).primesLE, e p * f i p| < 2 * √(L i) * √(V i) := by
  obtain ⟨σ, hσ, hs⟩ := exists_balanced_signs (nearPool X a)
    (fun i p => f i p - f i (gridMate X a p)) V L hV hL hv hc
  refine ⟨_, pairPerturbation_of_balanced ha hN hσ, fun i => ?_⟩
  rw [pairChange_sum ha hN]
  exact hs i

def weightedProducts (w : ℕ → ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ N.primesLE, ∑ q ∈ (4 * N).primesLE,
    w p * w q * primeProductTerm N u p q

/-- An exact quadratic identity at every amplitude, including ±1, when
the two complementary nonnegative weight systems both erase every term. -/
theorem PairPerturbation.products {X a : ℕ} {e : ℕ → ℝ}
    (he : PairPerturbation X a e) (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    {b : ℕ} (hb : b ∈ Icc a (a + gridStep X)) {u : ℝ} (hu : u ∈ exceptionLogInterval X b)
    (t : ℝ) :
    weightedProducts (fun p => 1 + t * e p) X.sqrt u =
      (1 - t ^ 2) * smoothedPrimeProducts X.sqrt u := by
  have hb' : b ∈ Icc X (2 * X) := by
    have h₁ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
    have h₂ := (mem_filter.mp ha).2
    rw [mem_Icc] at hb ⊢
    omega
  unfold weightedProducts smoothedPrimeProducts ProductProfile.smoothedPrimeProducts
  simp only [mul_sum]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  by_cases hn : primeProductTerm X.sqrt u p q = 0
  · simp only [hn, mul_zero]
  obtain ⟨hp', rfl⟩ := primeProductTerm_support (by omega) hb' hu hp hq hn
  obtain ⟨h₁, h₂⟩ := he.opposite b hb p hp'
  rw [h₂]
  rcases h₁ with h | h <;> rw [h] <;> ring

end LegendreConjecture.Erdos385
