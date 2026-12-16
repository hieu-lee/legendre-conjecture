module

public import LegendreConjecture.Erdos385
import Mathlib.Tactic.ByContra

/-! # A common endpoint for many quotient tests

In a cell of length `L`, a witness from a prime at least `L + h` must
cover a prefix or a suffix. Two divisions per prime suffice to recover
the exact set of simultaneous failures, without scanning the interior.
-/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Finset

/-- Success at one specified least prime factor. -/
def primeHit (n h p : ℕ) : Prop :=
  p.Prime ∧ p * p < n ∧ 0 < n % p ∧ h + n % p < p ∧ p ≤ (n / p).minFac

instance (n h p : ℕ) : Decidable (primeHit n h p) := by
  unfold primeHit
  infer_instance

theorem gain_iff_primeHit (n h : ℕ) : n + h < F n ↔ ∃ p, primeHit n h p := by
  rw [gain_iff_quotient]
  constructor
  · rintro ⟨p, hp, hpr, hr⟩
    have hs := Nat.le_sqrt.mp (mem_Icc.mp hp).2
    have h2 := hpr.two_le
    have := Nat.mul_le_mul h2 h2
    exact ⟨p, hpr, by omega, hr⟩
  · rintro ⟨p, hp, hsq, hr⟩
    exact ⟨p, mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt.mpr (by omega)⟩, hp, hr⟩

private theorem product_quotient {p q x h : ℕ} (hl : p * q < x) (hu : x + h < p * q + p) :
    x / p = q :=
  Nat.div_eq_of_lt_le (by rw [mul_comm]; omega)
    (by rw [Nat.add_mul, one_mul, mul_comm q p]; omega)

theorem primeHit_iff_product {n h p : ℕ} :
    primeHit n h p ↔ ∃ q : ℕ, p.Prime ∧ p ≤ q ∧ p ≤ q.minFac ∧
      p * q < n ∧ n + h < p * q + p := by
  constructor
  · rintro ⟨hp, hs, hr, hu, hq⟩
    have he := Nat.div_add_mod n p
    exact ⟨n / p, hp, (Nat.le_div_iff_mul_le hp.pos).mpr hs.le, hq, by omega, by omega⟩
  · rintro ⟨q, hp, hpq, hq, hl, hu⟩
    have he := product_quotient hl hu
    have hm := Nat.div_add_mod n p
    rw [he] at hm
    exact ⟨hp, (Nat.mul_le_mul_left _ hpq).trans_lt hl, by omega, by omega, he.symm ▸ hq⟩

/-- Number of positions reached from the first endpoint by its last multiple of `p`. -/
def prefixReach (a L h p : ℕ) : ℕ :=
  if primeHit a h p then min L (p - (a % p + h)) else 0

/-- Number of positions reached back from the last endpoint by its last multiple of `p`. -/
def suffixReach (a L h p : ℕ) : ℕ :=
  let b := a + L - 1
  if primeHit b h p then min L (b % p) else 0

theorem prefixReach_le (a L h p : ℕ) : prefixReach a L h p ≤ L := by
  unfold prefixReach
  split <;> omega

theorem suffixReach_le (a L h p : ℕ) : suffixReach a L h p ≤ L := by
  unfold suffixReach
  dsimp only
  split <;> omega

/-- No restriction on the prime is needed to transport a success inwards. -/
theorem hit_of_edge {a L h p i : ℕ} (hi : i < L)
    (hedge : i < prefixReach a L h p ∨ L - 1 - i < suffixReach a L h p) :
    primeHit (a + i) h p := by
  rw [primeHit_iff_product]
  rcases hedge with hl | hr
  · unfold prefixReach at hl
    split at hl
    · rename_i ha
      have he := Nat.div_add_mod a p
      exact ⟨_, ha.1, (Nat.le_div_iff_mul_le ha.1.pos).mpr ha.2.1.le,
        ha.2.2.2.2, by have := ha.2.2.1; omega, by omega⟩
    · omega
  · simp only [suffixReach] at hr
    split at hr
    · rename_i hb
      have he := Nat.div_add_mod (a + L - 1) p
      exact ⟨_, hb.1, (Nat.le_div_iff_mul_le hb.1.pos).mpr hb.2.1.le,
        hb.2.2.2.2, by omega, by have := hb.2.2.2.1; omega⟩
    · omega

/-- At the exact threshold `p = L + h` a product equal to the first endpoint
can still cover every later position, including the last. -/
theorem primeHit_iff_edge {a L h p i : ℕ} (hi : i < L) (hp : L + h ≤ p) :
    primeHit (a + i) h p ↔
      i < prefixReach a L h p ∨ L - 1 - i < suffixReach a L h p := by
  refine ⟨fun hh => ?_, hit_of_edge hi⟩
  obtain ⟨q, hpr, hpq, hq, hm, hu⟩ := primeHit_iff_product.mp hh
  rcases lt_or_ge (p * q) a with hl | hl
  · left
    have hr : a + h < p * q + p := by omega
    have ha : primeHit a h p := primeHit_iff_product.mpr ⟨q, hpr, hpq, hq, hl, hr⟩
    have he := Nat.div_add_mod a p
    rw [product_quotient hl hr] at he
    rw [prefixReach, ite_eq_left ha]
    omega
  · right
    have hb₁ : p * q < a + L - 1 := by omega
    have hb₂ : a + L - 1 + h < p * q + p := by omega
    have hb : primeHit (a + L - 1) h p :=
      primeHit_iff_product.mpr ⟨q, hpr, hpq, hq, hb₁, hb₂⟩
    have he := Nat.div_add_mod (a + L - 1) p
    rw [product_quotient hb₁ hb₂] at he
    simp only [suffixReach, ite_eq_left hb]
    omega

/-- Offsets where every candidate fails at the same integer. -/
def commonMisses (a L h : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (range L).filter fun i => ∀ p ∈ P, ¬ primeHit (a + i) h p

theorem commonMisses_subset (a L h : ℕ) (P : Finset ℕ) :
    commonMisses a L h P ⊆ Ico (P.sup (prefixReach a L h)) (L - P.sup (suffixReach a L h)) := by
  intro i hi
  obtain ⟨hi, hmiss⟩ := mem_filter.mp hi
  have hiL := mem_range.mp hi
  have hle (p) (hp : p ∈ P) : prefixReach a L h p ≤ i ∧ suffixReach a L h p ≤ L - 1 - i :=
    ⟨le_of_not_gt fun hx => hmiss p hp (hit_of_edge hiL (.inl hx)),
      le_of_not_gt fun hx => hmiss p hp (hit_of_edge hiL (.inr hx))⟩
  have hs : P.sup (suffixReach a L h) ≤ L - 1 - i := Finset.sup_le_iff.mpr fun p hp => (hle p hp).2
  exact mem_Ico.mpr ⟨Finset.sup_le_iff.mpr fun p hp => (hle p hp).1, by omega⟩

/-- The intersection of all failure sets has no interior holes. -/
theorem commonMisses_eq {a L h : ℕ} {P : Finset ℕ} (hlong : ∀ p ∈ P, L + h ≤ p) :
    commonMisses a L h P =
      Ico (P.sup (prefixReach a L h)) (L - P.sup (suffixReach a L h)) := by
  apply Subset.antisymm (commonMisses_subset ..)
  intro i hi
  obtain ⟨hu, hv⟩ := mem_Ico.mp hi
  have hiL : i < L := by omega
  refine mem_filter.mpr ⟨mem_range.mpr hiL, ?_⟩
  intro p hp hs
  have hleft := (le_sup (f := prefixReach a L h) hp).trans hu
  have hright := le_sup (f := suffixReach a L h) hp
  have := (primeHit_iff_edge hiL (hlong p hp)).mp hs
  omega

/-- Two (possibly identical) candidates retain the full intersection. -/
theorem commonMisses_two {a L h : ℕ} {P : Finset ℕ} (hne : P.Nonempty)
    (hlong : ∀ p ∈ P, L + h ≤ p) :
    ∃ p ∈ P, ∃ q ∈ P, commonMisses a L h {p,q} = commonMisses a L h P := by
  obtain ⟨p, hp, hep⟩ := exists_mem_eq_sup P hne (prefixReach a L h)
  obtain ⟨q, hq, heq⟩ := exists_mem_eq_sup P hne (suffixReach a L h)
  have hsub : ({p, q} : Finset ℕ) ⊆ P := insert_subset hp (singleton_subset_iff.mpr hq)
  refine ⟨p, hp, q, hq, Subset.antisymm ?_ ?_⟩
  · rw [commonMisses_eq hlong, hep, heq]
    intro i hi
    obtain ⟨hl, hr⟩ := mem_Ico.mp (commonMisses_subset _ _ _ _ hi)
    have ha := le_sup (f := prefixReach a L h) (mem_insert_self p {q})
    have hb := le_sup (f := suffixReach a L h) (show q ∈ ({p,q} : Finset ℕ) by simp)
    exact mem_Ico.mpr ⟨ha.trans hl, hr.trans_le (Nat.sub_le_sub_left hb L)⟩
  · intro i hi
    obtain ⟨hi, hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, fun _ hr => hm _ (hsub hr)⟩

/-- A strict cover criterion using only two divisions per prime, valid
even when some primes are too small for the converse. -/
theorem gain_on_cell_of_edges {a L h : ℕ} {P : Finset ℕ}
    (hcover : L ≤ P.sup (prefixReach a L h) + P.sup (suffixReach a L h))
    {n : ℕ} (hn : n ∈ Ico a (a + L)) : n + h < F n := by
  obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
  by_contra hbad
  have hm : n - a ∈ commonMisses a L h P := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), fun p _ hp => hbad ?_⟩
    rw [Nat.add_sub_of_le hn₁] at hp
    exact (gain_iff_primeHit ..).mpr ⟨_, hp⟩
  have := mem_Ico.mp (commonMisses_subset _ _ _ _ hm)
  omega

end LegendreConjecture.Erdos385
