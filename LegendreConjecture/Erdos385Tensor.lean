module

public import LegendreConjecture.Erdos385
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! # A bounded three-index divisor test for Erdős 385

A prime and two divisors are tested on the same predecessor. The split of the
divisor depends only on its prime factors and the size bound. -/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Finset

/-- A factorization of the given integer with both factors at most `L`. -/
def SplitsAt (L d : ℕ) : Prop := ∃ a ≤ L, ∃ b ≤ L, a * b = d

private theorem split_at_threshold {S : Finset ℕ} {L : ℕ} (hL : 1 ≤ L)
    (h : ∀ a b r : ℕ, r ∈ S → a * b = ∏ x ∈ S, x → L < a * r → b ≤ L) :
    SplitsAt L (∏ x ∈ S, x) := by
  let family := S.powerset.filter fun A => (∏ x ∈ A, x) ≤ L
  have hne : family.Nonempty := ⟨∅, by simp [family, hL]⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image family card hne
  obtain ⟨hAS, ha⟩ := mem_filter.mp hA
  have hsub := mem_powerset.mp hAS
  have hab : (∏ x ∈ A, x) * (∏ x ∈ S \ A, x) = ∏ x ∈ S, x := by
    rw [mul_comm, prod_sdiff hsub]
  refine ⟨_, ha, _, ?_, hab⟩
  rcases (S \ A).eq_empty_or_nonempty with he | ⟨r, hr⟩
  · simpa only [he, prod_empty] using hL
  obtain ⟨hrS, hrA⟩ := mem_sdiff.mp hr
  apply h _ _ r hrS hab
  by_contra! hle
  have hi : insert r A ∈ family := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hrS hsub), ?_⟩
    rwa [prod_insert hrA, mul_comm]
  have := hmax _ hi
  rw [card_insert_of_notMem hrA] at this
  omega

/-- The distinguished prime `p` pays for the last factor at the cutoff. -/
theorem split_below_prime {p L : ℕ} {S : Finset ℕ} (hL : 1 ≤ L)
    (hs : ∀ r ∈ S, r ≤ p) (h : p * (∏ x ∈ S, x) < (L + 1) * (L + 1)) :
    SplitsAt L (∏ x ∈ S, x) := by
  apply split_at_threshold hL
  intro a b r hr hab har
  by_contra! hb
  apply h.not_ge
  rw [← hab, ← mul_assoc, mul_comm p a]
  exact Nat.mul_le_mul (har.trans_le (Nat.mul_le_mul_left a (hs r hr))) hb

/-- A sharper bound when the quotient is small. No factor exceeds `B²`.
A factor above `B` can be used alone, and otherwise crossing `B²` already
requires a partial product above `B`. -/
theorem split_below_cube {B : ℕ} {S : Finset ℕ} (hB : 0 < B)
    (hs : ∀ r ∈ S, r ≤ B ^ 2) (h : (∏ x ∈ S, x) ≤ B ^ 3) :
    SplitsAt (B ^ 2) (∏ x ∈ S, x) := by
  have hcut : ∀ a b : ℕ, a * b = ∏ x ∈ S, x → B ≤ a → b ≤ B ^ 2 := by
    intro a b hab ha
    apply Nat.le_of_mul_le_mul_left _ hB
    calc
      B * b ≤ a * b := Nat.mul_le_mul_right _ ha
      _ ≤ B ^ 3 := hab ▸ h
      _ = B * B ^ 2 := by ring
  by_cases hbig : ∃ r ∈ S, B ≤ r
  · obtain ⟨r, hr, hBr⟩ := hbig
    have he := mul_prod_erase S (fun x => x) hr
    exact ⟨_, hs r hr, _, hcut _ _ he hBr, he⟩
  apply split_at_threshold (Nat.one_le_pow _ _ hB)
  intro a b r hr hab har
  apply hcut _ _ hab
  by_contra! ha
  rw [pow_two] at har
  exact har.not_ge (Nat.mul_le_mul ha.le (le_of_not_ge fun hh => hbig ⟨r, hr, hh⟩))

/-- The row with prime `p` is zero unless its last multiple has the required
strict remainder. A nonzero entry measures two divisors of that same quotient. -/
def quotientTensor (n h p a b : ℕ) : ℤ :=
  if 0 < n % p ∧ h + n % p < p ∧ a * b ∣ n / p then 1 else 0

/-- The set of possible smaller primes at the chosen bound. -/
def quotientTests (p L : ℕ) : Finset ℕ := p.primesBelow.filter (· ≤ L)

private theorem tests_empty_iff {p q L : ℕ} (hL : q.sqrt ≤ L) (hpq : p ≤ q) (hp : 2 ≤ p) :
    (quotientTests p L).filter (· ∣ q) = ∅ ↔ p ≤ q.minFac := by
  constructor
  · intro he
    by_contra! hl
    have hn : ¬q.Prime := fun hq => by rw [hq.minFac_eq] at hl; omega
    have hq : q.minFac ≤ q.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)
    have hm : q.minFac ∈ (quotientTests p L).filter (· ∣ q) := by
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesBelow.mpr
        ⟨hl, Nat.minFac_prime (by omega)⟩, hq.trans hL⟩, Nat.minFac_dvd _⟩
    simp [he] at hm
  · intro hl
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hr, hd⟩ := mem_filter.mp hr
    have ⟨hrp, hprime⟩ := Nat.mem_primesBelow.mp (mem_filter.mp hr).1
    exact (hl.trans (Nat.minFac_le_of_dvd hprime.two_le hd)).not_gt hrp

open scoped Classical in
/-- Choose the coordinates using only the bound and the divisor. The choice
can be made once for an entire family of endpoints. -/
noncomputable def divisorProbe (L d : ℕ) (T : ℕ → ℕ → ℤ) : ℤ :=
  if hd : SplitsAt L d then T hd.choose hd.choose_spec.2.choose else 0

/-- A signed linear combination of entries of one slice. -/
noncomputable def tensorProjection (p L : ℕ) (T : ℕ → ℕ → ℤ) : ℤ :=
  ∑ S ∈ (quotientTests p L).powerset,
    (-1 : ℤ) ^ S.card * divisorProbe L (∏ r ∈ S, r) T

/-- No entry outside the advertised square is used. -/
theorem tensorProjection_congr {p L : ℕ} {T U : ℕ → ℕ → ℤ}
    (he : ∀ a ≤ L, ∀ b ≤ L, T a b = U a b) :
    tensorProjection p L T = tensorProjection p L U := by
  apply sum_congr rfl
  intro S _
  unfold divisorProbe
  split
  · rename_i hd
    rw [he _ hd.choose_spec.1 _ hd.choose_spec.2.choose_spec.1]
  · rfl

private theorem probe_eq {n h p L d : ℕ} (hs : 0 < n % p → d ∣ n / p → SplitsAt L d) :
    divisorProbe L d (quotientTensor n h p) =
      if 0 < n % p ∧ h + n % p < p ∧ d ∣ n / p then 1 else 0 := by
  unfold divisorProbe quotientTensor
  split
  · rename_i hd
    rw [hd.choose_spec.2.choose_spec.2]
  · rename_i hn
    rw [ite_eq_right (fun h => hn (hs h.1 h.2.2))]

private theorem projection_eq {n h p L : ℕ} (hp : 2 ≤ p) (hpq : p ≤ n / p)
    (hL : (n / p).sqrt ≤ L)
    (hs : ∀ S ⊆ quotientTests p L, 0 < n % p → (∏ r ∈ S, r) ∣ n / p → SplitsAt L (∏ r ∈ S, r)) :
    tensorProjection p L (quotientTensor n h p) =
      if 0 < n % p ∧ h + n % p < p ∧ p ≤ (n / p).minFac then 1 else 0 := by
  let R := (quotientTests p L).filter (· ∣ n / p)
  have hdiv : ∀ S ⊆ quotientTests p L, (∏ r ∈ S, r) ∣ n / p ↔ S ⊆ R := by
    intro S hS
    constructor
    · exact fun hd r hr => mem_filter.mpr
        ⟨hS hr, (dvd_prod_of_mem (fun x => x) hr).trans hd⟩
    · intro hr
      exact prod_primes_dvd _ (fun r h => (Nat.mem_primesBelow.mp
        (mem_filter.mp (hS h)).1).2.prime) (fun r h => (mem_filter.mp (hr h)).2)
  by_cases hv : 0 < n % p ∧ h + n % p < p
  · simp only [show (0 < n % p ∧ h + n % p < p ∧ p ≤ (n / p).minFac) ↔ R = ∅ by
      simp only [hv.1, hv.2, true_and, R, tests_empty_iff hL hpq hp]]
    rw [← sum_powerset_neg_one_pow_card]
    have hfilter : R.powerset = (quotientTests p L).powerset.filter (· ⊆ R) := by
      ext S
      simp only [mem_filter, mem_powerset, iff_and_self]
      exact fun hS => hS.trans (filter_subset _ _)
    rw [hfilter, sum_filter]
    apply sum_congr rfl
    intro S hS
    have hsub := mem_powerset.mp hS
    rw [probe_eq (hs S hsub)]
    simp [hv.1, hv.2, hdiv S hsub]
  · rw [ite_eq_right (fun h => hv ⟨h.1, h.2.1⟩)]
    apply sum_eq_zero
    intro S hS
    rw [probe_eq (hs S (mem_powerset.mp hS)), ite_eq_right (fun h => hv ⟨h.1, h.2.1⟩), mul_zero]

/-- The full square-root window. The projection is either zero or one. -/
theorem tensorProjection_full {n h p : ℕ} (hp : 2 ≤ p) (hpL : p ≤ (n - 1).sqrt) :
    tensorProjection p (n - 1).sqrt (quotientTensor n h p) =
      if 0 < n % p ∧ h + n % p < p ∧ p ≤ (n / p).minFac then 1 else 0 := by
  have hsq := Nat.le_sqrt.mp hpL
  have hpq : p ≤ n / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hq : n / p ≤ n - 1 := by
    have := (Nat.mul_le_mul_left (n / p) hp).trans (Nat.div_mul_le_self n p)
    omega
  apply projection_eq hp hpq (Nat.sqrt_le_sqrt hq)
  intro S hS hv hd
  apply split_below_prime (p := p) (by omega)
    (fun r hr => (Nat.mem_primesBelow.mp (mem_filter.mp (hS hr)).1).1.le)
  have hmul := Nat.mul_le_mul_left p (Nat.le_of_dvd (by omega : 0 < n / p) hd)
  exact hmul.trans_lt (lt_of_le_of_lt (by have := Nat.div_add_mod n p; omega)
    (Nat.lt_succ_sqrt (n - 1)))

/-- If the quotient is at most `B³`, two divisor coordinates of size `B²` suffice. -/
theorem tensorProjection_cube {n h p B : ℕ} (hp : 2 ≤ p) (hpq : p ≤ n / p)
    (hB : 0 < B) (hq : n / p ≤ B ^ 3) :
    tensorProjection p (B ^ 2) (quotientTensor n h p) =
      if 0 < n % p ∧ h + n % p < p ∧ p ≤ (n / p).minFac then 1 else 0 := by
  have hqL : (n / p).sqrt ≤ B ^ 2 := by
    apply Nat.lt_succ_iff.mp
    apply Nat.sqrt_lt'.mpr
    calc
      n / p ≤ B ^ 3 := hq
      _ ≤ (B ^ 2) ^ 2 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right hB (by decide)
      _ < (B ^ 2 + 1) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  apply projection_eq hp hpq hqL
  intro S hS _ hd
  exact split_below_cube hB (fun _ hr => (mem_filter.mp (hS hr)).2)
    ((Nat.le_of_dvd (by omega : 0 < n / p) hd).trans hq)

/-- Total signed contraction over slices. -/
noncomputable def tensorCount (n h : ℕ) : ℤ :=
  ∑ p ∈ (n - 1).sqrt.primesLE, tensorProjection p (n - 1).sqrt (quotientTensor n h p)

/-- The contraction counts precisely the primes contributing to the strict overshoot. -/
theorem tensorCount_eq (n h : ℕ) :
    tensorCount n h = (((n - 1).sqrt.primesLE.filter fun p =>
      0 < n % p ∧ h + n % p < p ∧ p ≤ (n / p).minFac).card : ℤ) := by
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
  rw [tensorProjection_full hprime.two_le hle]
  simp

theorem gain_iff_tensorCount_pos {n h : ℕ} :
    n + h < F n ↔ 0 < tensorCount n h := by
  rw [tensorCount_eq, Int.natCast_pos, card_pos, gain_iff_quotient]
  constructor
  · rintro ⟨p, hI, hp, hv⟩
    exact ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hI).2, hp⟩, hv⟩⟩
  · rintro ⟨p, hmem⟩
    have ⟨hp, hv⟩ := mem_filter.mp hmem
    have ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact ⟨p, mem_Icc.mpr ⟨hprime.two_le, hle⟩, hprime, hv⟩

end LegendreConjecture.Erdos385
