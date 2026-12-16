module

public import LegendreConjecture.Erdos385Transfer
public import LegendreConjecture.Erdos385TypeII
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extracting the even and odd cofactors in a strip

Two large primes account for even parity on their own. The remaining
Liouville sign is exactly the sign of the cofactor. The test below
distinguishes the even sign from the stronger condition of a unit cofactor.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Transfer

open Finset ArithmeticFunction Vaughan

theorem liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

theorem liouville_cofactor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (u v : ℕ) :
    liouville (p * u) * liouville (q * v) = liouville (u * v) := by
  rw [liouville_apply_mul, liouville_apply_mul, liouville_prime hp, liouville_prime hq,
    liouville_apply_mul]
  ring

private theorem liouville_sq {n : ℕ} (hn : 0 < n) : liouville n ^ 2 = 1 := by
  rw [liouville_apply hn.ne', ← pow_mul, mul_comm, pow_mul]
  norm_num

def hit (P : Finset ℕ) (n : ℕ) : Prop := ∃ p ∈ P, p ∣ n

instance (P : Finset ℕ) (n : ℕ) : Decidable (hit P n) := by
  unfold hit
  infer_instance

def mark (P : Finset ℕ) (n : ℕ) : ℝ := if hit P n then -1 else 1

def marked (P : Finset ℕ) (n : ℕ) : ℝ := (liouville n : ℝ) * mark P n

theorem hit_mul {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {r : ℕ}
    (hr : ∀ p ∈ P, ¬p ∣ r) (n : ℕ) : hit P (r * n) ↔ hit P n := by
  constructor
  · rintro ⟨p, hp, hd⟩
    exact ⟨p, hp, ((hP p hp).dvd_mul.mp hd).resolve_left (hr p hp)⟩
  · rintro ⟨p, hp, hd⟩
    exact ⟨p, hp, dvd_mul_of_dvd_right hd _⟩

theorem invariant_marked {P Q S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hQ : ∀ q ∈ Q, q.Prime) (hs : ∀ r ∈ S, ∀ p ∈ P ∪ Q, r < p) :
    Invariant S (fun m n => marked P m * marked Q n) := by
  intro r hr m n
  by_cases h₀ : r = 0
  · subst r
    simp [marked]
  have hp (p) (h : p ∈ P) : ¬p ∣ r := by
    have h₁ := hs r hr p (mem_union_left _ h)
    exact fun hd => h₁.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd)
  have hq (q) (h : q ∈ Q) : ¬q ∣ r := by
    have h₁ := hs r hr q (mem_union_right _ h)
    exact fun hd => h₁.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd)
  simp only [marked, mark, liouville_apply_mul, hit_mul hP hp, hit_mul hQ hq, Int.cast_mul]
  ring

def chosen (X a : ℕ) (P Q : Finset ℕ) (σ : ℤ) : Finset ℕ :=
  (strip X a).filter fun m => hit P m ∧ hit Q (partner X a m) ∧
    liouville m * liouville (partner X a m) = σ

private theorem sign_identity (s t : ℤ) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
    (if s = t then (8 : ℝ) else 0) = 4 * (1 + (t : ℝ) * (s : ℝ)) := by
  by_cases h : s = t
  · rw [ite_eq_left h, h, ← sq, ← Int.cast_pow, ht]
    norm_num
  · have he : s + t = 0 :=
      (mul_eq_zero.mp (show (s - t) * (s + t) = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr h)
    rw [ite_eq_right h, eq_neg_of_add_eq_zero_left he, Int.cast_neg, mul_neg, ← sq,
      ← Int.cast_pow, ht]
    norm_num

def sign (n : ℕ) : ℝ := liouville n

theorem count_identity {X a : ℕ} (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (P Q : Finset ℕ) {σ : ℤ} (hσ : σ ^ 2 = 1) :
    8 * ((chosen X a P Q σ).card : ℝ) =
      pairing X a 1 1 - pairing X a (mark P) 1 - pairing X a 1 (mark Q) +
      pairing X a (mark P) (mark Q) +
      σ * (pairing X a sign sign - pairing X a (marked P) sign -
        pairing X a sign (marked Q) + pairing X a (marked P) (marked Q)) := by
  classical
  have h₈ : 8 * ((chosen X a P Q σ).card : ℝ) =
      ∑ _m ∈ chosen X a P Q σ, (8 : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [h₈, chosen, sum_filter]
  unfold pairing
  simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum, Pi.one_apply]
  refine sum_congr rfl fun m hm => ?_
  have h₁ := (mem_Icc.mp (mem_filter.mp hm).1).1
  have h₂ := (strip_bounds ha hN hm).2.2.1
  have hs : (liouville m * liouville (partner X a m)) ^ 2 = 1 := by
    rw [mul_pow, liouville_sq h₁, liouville_sq (h₁.trans h₂), one_mul]
  have he := sign_identity _ _ hs hσ
  by_cases hp : hit P m <;> by_cases hq : hit Q (partner X a m)
  · simp only [hp, hq, true_and, he, mark, marked, sign, ite_true, Int.cast_mul]
    ring
  all_goals
    simp only [mark, marked, sign, hp, hq, and_false, false_and, ite_false, ite_true]
    ring

theorem factors_of_chosen {X a m : ℕ} {P Q : Finset ℕ} {σ : ℤ}
    (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hm : m ∈ chosen X a P Q σ) :
    ∃ p ∈ P, ∃ q ∈ Q, ∃ u v : ℕ, m = p * u ∧ partner X a m = q * v ∧
      liouville (u * v) = σ ∧ a ≤ p * q * (u * v) ∧ p * q * (u * v) < a + gridStep X := by
  obtain ⟨hm, ⟨p, hp, u, hu⟩, ⟨q, hq, v, hv⟩, hsign⟩ := mem_filter.mp hm
  obtain ⟨_, _, _, hl, hh⟩ := strip_bounds ha hN hm
  have he : p * q * (u * v) = m * partner X a m := by
    rw [mul_mul_mul_comm, ← hu, ← hv]
  exact ⟨p, hp, q, hq, u, v, hu, hv, by
    rw [← liouville_cofactor (hP _ hp) (hQ _ hq), ← hu, ← hv]
    exact hsign, he.symm ▸ hl, he.symm ▸ hh⟩

theorem failure_forces_composite_cofactor {X a n m : ℕ} {P Q : Finset ℕ}
    (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (h₁ : a + gridStep X ≤ n) (h₂ : n < a + 2 * gridStep X)
    (hf : F n ≤ n + 2 * X.sqrt / 5)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hm : m ∈ chosen X a P Q 1) :
    ∃ p ∈ P, ∃ q ∈ Q, ∃ k : ℕ, 1 < k ∧ ¬k.Prime ∧ liouville k = 1 ∧
      a ≤ p * q * k ∧ p * q * k < a + gridStep X := by
  obtain ⟨p, hp, q, hq, u, v, hu, hv, hs, hl, hh⟩ :=
    factors_of_chosen ha hN hP hQ hm
  refine ⟨p, hp, q, hq, u * v, ?_, ?_, hs, hl, hh⟩
  · by_contra! h
    have hk : u * v ≠ 0 := by
      intro he
      rw [he, ArithmeticFunction.map_zero] at hs
      exact zero_ne_one hs
    have he : u * v = 1 := by omega
    have hu₁ := Nat.dvd_one.mp (show u ∣ 1 from he ▸ dvd_mul_right u v)
    have hv₁ := Nat.dvd_one.mp (show v ∣ 1 from he ▸ dvd_mul_left v u)
    rw [hu₁, mul_one] at hu
    rw [hv₁, mul_one] at hv
    have ht := (positive_iff 1 1 X a).mpr
      ⟨m, (mem_filter.mp hm).1, hu.symm ▸ hP p hp, hv.symm ▸ hQ q hq⟩
    exact hf.not_gt (gain_of_positive ha hN ht h₁ h₂)
  · intro h
    rw [liouville_prime h] at hs
    norm_num at hs

end LegendreConjecture.Erdos385.Transfer
