module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.Ring

/-! # Redistributing primes of multiplicity one across a product

Every assignment of the selected primes to the two factors occurs once
for every factorization of the remaining core. This identity allows a
weight that depends on both factors, provided that moving a selected
prime across the pair does not change the weight.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Transfer

open Finset ArithmeticFunction

private theorem split_prime {p R : ℕ} (hp : p.Prime) (hr : ¬p ∣ R) (F : ℕ → ℕ → ℝ) :
    (∑ z ∈ (p * R).divisorsAntidiagonal, F z.1 z.2) =
      (∑ z ∈ R.divisorsAntidiagonal, F z.1 (p * z.2)) +
      ∑ z ∈ R.divisorsAntidiagonal, F (p * z.1) z.2 := by
  let L (z : ℕ × ℕ) := (z.1, p * z.2)
  let U (z : ℕ × ℕ) := (p * z.1, z.2)
  have hR : R ≠ 0 := by rintro rfl; exact hr (dvd_zero _)
  have hpr : p * R ≠ 0 := mul_ne_zero hp.ne_zero hR
  have he : (p * R).divisorsAntidiagonal =
      R.divisorsAntidiagonal.image L ∪ R.divisorsAntidiagonal.image U := by
    ext ⟨a, b⟩
    rw [mem_union, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨hab, _⟩
      have hd : p ∣ a * b := hab.symm ▸ dvd_mul_right _ _
      rcases hp.dvd_mul.mp hd with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · right
        refine mem_image.mpr ⟨(x, b), Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hR⟩, rfl⟩
        exact mul_left_cancel₀ hp.ne_zero ((mul_assoc p x b).symm.trans hab)
      · left
        refine mem_image.mpr ⟨(a, y), Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hR⟩, rfl⟩
        exact mul_left_cancel₀ hp.ne_zero ((mul_left_comm p a y).trans hab)
    · rintro (h | h)
      · obtain ⟨z, hz, heq⟩ := mem_image.mp h
        rw [← heq]
        exact ⟨(mul_left_comm z.1 p z.2).trans
          (congrArg (p * ·) (Nat.mem_divisorsAntidiagonal.mp hz).1), hpr⟩
      · obtain ⟨z, hz, heq⟩ := mem_image.mp h
        rw [← heq]
        exact ⟨(mul_assoc p z.1 z.2).trans
          (congrArg (p * ·) (Nat.mem_divisorsAntidiagonal.mp hz).1), hpr⟩
  have hd : Disjoint (R.divisorsAntidiagonal.image L) (R.divisorsAntidiagonal.image U) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, _, hy⟩ := mem_image.mp hz'
    have h₁ : p * y.1 = x.1 := congrArg Prod.fst hy
    apply hr
    rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, ← h₁]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hl : Function.Injective L := fun _ _ h =>
    Prod.ext ((Prod.mk.inj h).1) (mul_left_cancel₀ hp.ne_zero (congrArg Prod.snd h))
  have hu : Function.Injective U := fun _ _ h =>
    Prod.ext (mul_left_cancel₀ hp.ne_zero (congrArg Prod.fst h)) ((Prod.mk.inj h).2)
  rw [he, sum_union hd, sum_image hl.injOn, sum_image hu.injOn]

def Invariant (S : Finset ℕ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ p ∈ S, ∀ m n, F (p * m) n = F m (p * n)

theorem assignments {S : Finset ℕ} {R : ℕ} {F : ℕ → ℕ → ℝ} (W : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p ∣ R) (hf : Invariant S F) :
    (∑ z ∈ ((∏ p ∈ S, p) * R).divisorsAntidiagonal, F z.1 z.2 * W z.1) =
      ∑ z ∈ R.divisorsAntidiagonal, F z.1 ((∏ p ∈ S, p) * z.2) *
        ∑ A ∈ S.powerset, W ((∏ p ∈ A, p) * z.1) := by
  induction S using Finset.induction_on generalizing F W with
  | empty => simp
  | @insert p S hp ih =>
    obtain ⟨hp₁, hp₂⟩ := hS p (mem_insert_self _ _)
    have hS' (q) (hq : q ∈ S) := hS q (mem_insert_of_mem hq)
    have hnd : ¬p ∣ (∏ q ∈ S, q) * R := by
      intro hd
      obtain ⟨q, hq, hd⟩ := (hp₁.prime.dvd_finsetProd_iff id).mp
        ((hp₁.dvd_mul.mp hd).resolve_right hp₂)
      exact hp (((Nat.prime_dvd_prime_iff_eq hp₁ (hS' _ hq).1).mp hd).symm ▸ hq)
    let G (m n : ℕ) := F m (p * n)
    have hG : Invariant S G := by
      intro q hq m n
      unfold G
      rw [hf q (mem_insert_of_mem hq), mul_left_comm q p]
    rw [prod_insert hp, mul_assoc p _ R, split_prime hp₁ hnd (fun m n => F m n * W m)]
    simp only [hf p (mem_insert_self _ _), ← sum_add_distrib, ← mul_add]
    rw [ih (F := G) (fun m => W m + W (p * m)) hS' hG]
    refine sum_congr rfl fun z _ => ?_
    unfold G
    rw [mul_assoc p _ z.2, sum_powerset_insert hp, sum_add_distrib]
    congr 2
    exact sum_congr rfl fun A hA => by
      rw [prod_insert (notMem_mono (mem_powerset.mp hA) hp), mul_assoc]

theorem invariant_product (S : Finset ℕ) (f : ℕ → ℝ) :
    Invariant S (fun x y => f (x * y)) := by
  intro p _ m n
  dsimp
  rw [mul_assoc, mul_left_comm]

theorem parity_preserved (p m n : ℕ) :
    liouville (p * m) * liouville n = liouville m * liouville (p * n) := by
  rw [← liouville_apply_mul, ← liouville_apply_mul, mul_assoc, mul_left_comm]

end LegendreConjecture.Erdos385.Transfer
