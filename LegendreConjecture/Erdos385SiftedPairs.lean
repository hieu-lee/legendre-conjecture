module

public import LegendreConjecture.Erdos385Cofactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Centered prime labels on pairs without small prime factors

The count keeps the sign of the extra cofactor. For the positive sign,
the first possible nonunit cofactor is at least the square of the first
allowed integer. At that boundary the two large factors must themselves
account for the entire product.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Transfer

open Finset ArithmeticFunction Vaughan
open Filter

def clearBelow (Z n : ℕ) : Prop := ¬hit Z.primesLE n

instance (Z n : ℕ) : Decidable (clearBelow Z n) := by
  unfold clearBelow
  infer_instance

def siftedPairs (X a Z : ℕ) (P Q : Finset ℕ) (σ : ℤ) : Finset ℕ :=
  (chosen X a P Q σ).filter fun m => clearBelow Z m ∧ clearBelow Z (partner X a m)

theorem clearBelow_mul (Z m n : ℕ) :
    clearBelow Z (m * n) ↔ clearBelow Z m ∧ clearBelow Z n := by
  constructor
  · intro h
    exact ⟨fun ⟨p, hp, hd⟩ => h ⟨p, hp, dvd_mul_of_dvd_left hd _⟩,
      fun ⟨p, hp, hd⟩ => h ⟨p, hp, dvd_mul_of_dvd_right hd _⟩⟩
  · rintro ⟨hm, hn⟩ ⟨p, hp, hd⟩
    exact ((Nat.mem_primesLE.mp hp).2.dvd_mul.mp hd).elim
      (fun h => hm ⟨p, hp, h⟩) (fun h => hn ⟨p, hp, h⟩)

theorem unit_or_square {Z k : ℕ} (hr : clearBelow Z k) (hs : liouville k = 1) :
    k = 1 ∨ (Z + 1) ^ 2 ≤ k := by
  by_cases h : k = 1
  · exact Or.inl h
  have h₀ : k ≠ 0 := fun e => by rw [e, ArithmeticFunction.map_zero] at hs; omega
  have hp : ¬k.Prime := fun hp => by rw [liouville_prime hp] at hs; norm_num at hs
  have hZ : Z < k.minFac := by
    by_contra! hle
    exact hr ⟨_, Nat.mem_primesLE.mpr ⟨hle, Nat.minFac_prime h⟩, Nat.minFac_dvd k⟩
  exact Or.inr ((Nat.pow_le_pow_left hZ 2).trans (Nat.minFac_sq_le_self (by omega) hp))

theorem sifted_split {X a m Z : ℕ} {P Q : Finset ℕ}
    (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hm : m ∈ siftedPairs X a Z P Q 1) :
    (m.Prime ∧ (partner X a m).Prime) ∨
      ∃ p ∈ P, ∃ q ∈ Q, ∃ k : ℕ, clearBelow Z k ∧ liouville k = 1 ∧ (Z + 1) ^ 2 ≤ k ∧
        m * partner X a m = p * q * k ∧ p * q * k < a + gridStep X := by
  obtain ⟨hm, hr⟩ := mem_filter.mp hm
  obtain ⟨p, hp, q, hq, u, v, hu, hv, hs, _, hh⟩ :=
    factors_of_chosen ha hN hP hQ hm
  have hprod : m * partner X a m = p * q * (u * v) := by
    rw [mul_mul_mul_comm p q u v, ← hu, ← hv]
  have hk : clearBelow Z (u * v) := by
    have hh' := (clearBelow_mul _ _ _).mpr hr
    rw [hprod] at hh'
    exact ((clearBelow_mul _ _ _).mp hh').2
  rcases unit_or_square hk hs with h | h
  · have hu₁ := Nat.dvd_one.mp (show u ∣ 1 from h ▸ dvd_mul_right u v)
    have hv₁ := Nat.dvd_one.mp (show v ∣ 1 from h ▸ dvd_mul_left v u)
    rw [hu₁, mul_one] at hu
    rw [hv₁, mul_one] at hv
    exact Or.inl ⟨hu.symm ▸ hP p hp, hv.symm ▸ hQ q hq⟩
  · exact Or.inr ⟨p, hp, q, hq, u * v, hk, hs, h, hprod, hh⟩

theorem gain_of_sifted {X a n Z : ℕ} {P Q : Finset ℕ}
    (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (h₁ : a + gridStep X ≤ n) (h₂ : n < a + 2 * gridStep X)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (ht : ∀ p ∈ P, ∀ q ∈ Q, a + gridStep X ≤ p * q * (Z + 1) ^ 2)
    (hm : (siftedPairs X a Z P Q 1).Nonempty) :
    n + 2 * X.sqrt / 5 < F n := by
  obtain ⟨m, hm⟩ := hm
  rcases sifted_split ha hN hP hQ hm with hp | ⟨p, hp, q, hq, k, _, _, hk, _, hh⟩
  · have h := (positive_iff 1 1 X a).mpr
      ⟨m, (mem_filter.mp (mem_filter.mp hm).1).1, hp⟩
    exact gain_of_positive ha hN h h₁ h₂
  · exact False.elim (hh.not_ge ((ht p hp q hq).trans (Nat.mul_le_mul_left _ hk)))

def rough (Z m : ℕ) : ℝ := if clearBelow Z m then 1 else 0

def selected (Z : ℕ) (P : Finset ℕ) (m : ℕ) : ℝ :=
  if clearBelow Z m ∧ hit P m then 1 else 0

def centered (Z : ℕ) (P : Finset ℕ) (d : ℝ) (m : ℕ) : ℝ :=
  selected Z P m - d * rough Z m

def signedSelected (Z : ℕ) (P : Finset ℕ) (m : ℕ) : ℝ :=
  selected Z P m * liouville m

theorem centered_dilate {Z r : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hr : clearBelow Z r) (hf : ∀ p ∈ P, ¬p ∣ r) (d : ℝ) (n : ℕ) :
    centered Z P d (r * n) = centered Z P d n := by
  simp only [centered, selected, clearBelow_mul, rough, hr, true_and, hit_mul hP hf]

theorem even_indicator {Z m n : ℕ} {P Q : Finset ℕ} (hm : 0 < m) (hn : 0 < n) :
    (if (hit P m ∧ hit Q n ∧ liouville m * liouville n = 1) ∧
        clearBelow Z m ∧ clearBelow Z n then (2 : ℝ) else 0) =
      selected Z P m * selected Z Q n + signedSelected Z P m * signedSelected Z Q n := by
  have he : liouville m * liouville n = 1 ∨ liouville m * liouville n = -1 := by
    rw [← liouville_apply_mul, liouville_apply (Nat.mul_pos hm hn).ne']
    exact neg_one_pow_eq_or ℤ _
  by_cases hp : clearBelow Z m ∧ hit P m
  · by_cases hq : clearBelow Z n ∧ hit Q n
    · rw [signedSelected, signedSelected, selected, selected, ite_eq_left hp, ite_eq_left hq,
        one_mul, one_mul, one_mul, ← Int.cast_mul]
      rcases he with he | he <;> norm_num [hp.1, hp.2, hq.1, hq.2, he]
    · have h : ¬((hit P m ∧ hit Q n ∧ liouville m * liouville n = 1) ∧
          clearBelow Z m ∧ clearBelow Z n) := fun h => hq ⟨h.2.2, h.1.2.1⟩
      simp [h, signedSelected, selected, hq]
  · have h : ¬((hit P m ∧ hit Q n ∧ liouville m * liouville n = 1) ∧
        clearBelow Z m ∧ clearBelow Z n) := fun h => hp ⟨h.2.1, h.1.1⟩
    simp [h, signedSelected, selected, hp]

def excess (X a Z : ℕ) (P Q : Finset ℕ) (d e : ℝ) : ℝ :=
  pairing X a (centered Z P d) (selected Z Q) +
    d * pairing X a (rough Z) (centered Z Q e) +
    pairing X a (signedSelected Z P) (signedSelected Z Q)

theorem centered_count {X a : ℕ} (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (Z : ℕ) (P Q : Finset ℕ) (d e : ℝ) :
    2 * ((siftedPairs X a Z P Q 1).card : ℝ) =
      d * e * pairing X a (rough Z) (rough Z) + excess X a Z P Q d e := by
  have he : 2 * ((siftedPairs X a Z P Q 1).card : ℝ) =
      ∑ _m ∈ siftedPairs X a Z P Q 1, (2 : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [he, siftedPairs, chosen, filter_filter, sum_filter]
  unfold excess pairing
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hm' := (mem_Icc.mp (mem_filter.mp hm).1).1
  have hn' := hm'.trans (strip_bounds ha hN hm).2.2.1
  rw [even_indicator hm' hn']
  unfold centered
  ring

theorem gain_of_centered {X a n Z : ℕ} {P Q : Finset ℕ} {d e : ℝ}
    (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (h₁ : a + gridStep X ≤ n) (h₂ : n < a + 2 * gridStep X)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (ht : ∀ p ∈ P, ∀ q ∈ Q, a + gridStep X ≤ p * q * (Z + 1) ^ 2)
    (hb : -(d * e * pairing X a (rough Z) (rough Z)) < excess X a Z P Q d e) :
    n + 2 * X.sqrt / 5 < F n := by
  apply gain_of_sifted ha hN h₁ h₂ hP hQ ht
  rw [← Finset.card_pos]
  by_contra! h
  have hh := centered_count ha hN Z P Q d e
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hh
  linarith only [hh, hb]

/-- The finite extraction step for an arbitrary strip, including strips
shorter than the grid spacing. Disjoint sub-bands ensure distinct primes.
The signed estimates are explicit premises. -/
theorem product_of_centered_estimates
    {S : Finset (ℕ × ℕ)} {P Q : Finset ℕ} {A B Z K : ℕ} {σ : ℤ} {d e : ℝ}
    (hs : ∀ z ∈ S, 0 < z.1 ∧ 0 < z.2 ∧ A < z.1 * z.2 ∧ z.1 * z.2 < B)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ Q, q.Prime) (hd : Disjoint P Q)
    (hk : ∀ p ∈ P, ∀ q ∈ Q, B ≤ p * q * K)
    (hσ : σ ^ 2 = 1)
    (herror :
      |∑ z ∈ S, centered Z P d z.1 * selected Z Q z.2| +
      |d * ∑ z ∈ S, rough Z z.1 * centered Z Q e z.2| +
      |∑ z ∈ S, signedSelected Z P z.1 * signedSelected Z Q z.2| <
      d * e * ∑ z ∈ S, rough Z z.1 * rough Z z.2) :
    ∃ p ∈ P, ∃ q ∈ Q, ∃ k : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ k < K ∧
      clearBelow Z k ∧ liouville k = σ ∧ A < p * q * k ∧ p * q * k < B := by
  let L (z : ℕ × ℕ) := signedSelected Z P z.1 * signedSelected Z Q z.2
  have hbound : 0 < ∑ z ∈ S, (selected Z P z.1 * selected Z Q z.2 + (σ : ℝ) * L z) := by
    have hsum : (∑ z ∈ S, selected Z P z.1 * selected Z Q z.2) =
        d * e * (∑ z ∈ S, rough Z z.1 * rough Z z.2) +
        (∑ z ∈ S, centered Z P d z.1 * selected Z Q z.2) +
        d * ∑ z ∈ S, rough Z z.1 * centered Z Q e z.2 := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun _ _ => ?_
      unfold centered
      ring
    have hsig : σ = 1 ∨ σ = -1 := by
      have : (σ - 1) * (σ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> omega
    have ha := neg_abs_le (∑ z ∈ S, centered Z P d z.1 * selected Z Q z.2)
    have hb := neg_abs_le (d * ∑ z ∈ S, rough Z z.1 * centered Z Q e z.2)
    have hc : -|∑ z ∈ S, L z| ≤ (σ : ℝ) * ∑ z ∈ S, L z := by
      rcases hsig with rfl | rfl
      · simpa only [Int.cast_one, one_mul] using neg_abs_le (∑ z ∈ S, L z)
      · simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] using
          neg_le_neg (le_abs_self (∑ z ∈ S, L z))
    rw [sum_add_distrib, ← mul_sum, hsum]
    unfold L at *
    linarith only [herror, ha, hb, hc]
  have hsome : ∃ z ∈ S, 0 < selected Z P z.1 * selected Z Q z.2 + (σ : ℝ) * L z := by
    by_contra! h
    exact hbound.not_ge (sum_nonpos h)
  obtain ⟨z, hz, hpos⟩ := hsome
  obtain ⟨hm, hn, lo, hi⟩ := hs z hz
  have hhit : (clearBelow Z z.1 ∧ hit P z.1) ∧ (clearBelow Z z.2 ∧ hit Q z.2) := by
    constructor
    · by_contra h
      simp [L, signedSelected, selected, h] at hpos
    · by_contra h
      simp [L, signedSelected, selected, h] at hpos
  obtain ⟨⟨hr, p, hp', u, hu⟩, ⟨ht, q, hq', v, hv⟩⟩ := hhit
  have hep : selected Z P z.1 = 1 := ite_eq_left ⟨hr, p, hp', u, hu⟩
  have heq : selected Z Q z.2 = 1 := ite_eq_left ⟨ht, q, hq', v, hv⟩
  have hprod : z.1 * z.2 = p * q * (u * v) := by rw [hu, hv, mul_mul_mul_comm]
  have hr' := (clearBelow_mul _ _ _).mpr ⟨hr, ht⟩
  rw [hprod] at hr' lo hi
  have hpar : liouville z.1 * liouville z.2 = σ := by
    simp only [L, signedSelected, hep, heq, one_mul, ← Int.cast_mul] at hpos
    have hh : (liouville z.1 * liouville z.2) ^ 2 = 1 := by
      rw [← liouville_apply_mul, liouville_apply (Nat.mul_pos hm hn).ne', ← pow_mul,
        mul_comm, pow_mul]
      norm_num
    have ht' : σ * (liouville z.1 * liouville z.2) ≠ -1 := by
      intro he
      rw [he, Int.cast_neg, Int.cast_one] at hpos
      linarith
    by_contra h
    apply mul_ne_zero (sub_ne_zero.mpr ht') (sub_ne_zero.mpr h)
    linear_combination σ * hh - (liouville z.1 * liouville z.2) * hσ
  refine ⟨p, hp', q, hq', u * v, hp _ hp', hq _ hq', fun he =>
    disjoint_left.mp hd hp' (he.symm ▸ hq'), ?_, ((clearBelow_mul _ _ _).mp hr').2, ?_, lo, hi⟩
  · exact Nat.lt_of_mul_lt_mul_left (hi.trans_le (hk p hp' q hq'))
  · rw [hu, hv, liouville_cofactor (hp _ hp') (hq _ hq')] at hpar
    exact hpar

def fullBand (X Z : ℕ) : Finset ℕ :=
  (4 * X.sqrt).primesLE.filter fun p => 2 * X.sqrt ≤ p * (Z + 1)

def fullDensity (X Z : ℕ) : ℝ := ∑ p ∈ fullBand X Z, (p : ℝ)⁻¹

/-- A one-sided estimate on the full prime bands. The absolute error
in the current paper estimate does not prove this at the required scale. -/
def CenteredLower : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ a ∈ innerStarts X, ∃ Z : ℕ,
    -(fullDensity X Z ^ 2 * pairing X a (rough Z) (rough Z)) <
      excess X a Z (fullBand X Z) (fullBand X Z) (fullDensity X Z) (fullDensity X Z)

theorem fullBand_cutoff {X a Z p q : ℕ} (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (hp : p ∈ fullBand X Z) (hq : q ∈ fullBand X Z) :
    a + gridStep X ≤ p * q * (Z + 1) ^ 2 := by
  refine (mem_filter.mp ha).2.trans ?_
  rw [sq, mul_mul_mul_comm]
  refine le_trans ?_ (Nat.mul_le_mul (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  have hx := Nat.lt_succ_sqrt' X
  nlinarith only [hx, hN, Nat.mul_le_mul_right X.sqrt hN]

theorem gain_of_centeredLower (h : CenteredLower) :
    ∀ᶠ n : ℕ in atTop, n + 2 * (n.sqrt - 1) / 5 < F n := by
  apply eventually_gain_of_inner_cells (fun t => 2 * t / 5) (fun _ _ h => by dsimp; omega)
  filter_upwards [h, eventually_ge_atTop (100 ^ 2 : ℕ)] with X hX hN a ha n hn hn'
  obtain ⟨Z, hb⟩ := hX a ha
  have hp (p) (hp : p ∈ fullBand X Z) := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hs := Nat.le_sqrt'.mpr hN
  rw [sq] at hb
  exact gain_of_centered ha hs hn hn' hp hp (fun _ h₁ _ h₂ => fullBand_cutoff ha hs h₁ h₂) hb

theorem erdos385_of_centeredLower (h : CenteredLower) :
    EventuallyPositive ∧ OvershootDiverges := by
  suffices hv : OvershootDiverges from ⟨eventuallyPositive_of_overshootDiverges hv, hv⟩
  rw [overshootDiverges_iff]
  intro k
  filter_upwards [gain_of_centeredLower h, eventually_ge_atTop ((5 * k + 1) ^ 2)] with n hn hk
  have := Nat.le_sqrt'.mpr hk
  omega

end LegendreConjecture.Erdos385.Transfer
