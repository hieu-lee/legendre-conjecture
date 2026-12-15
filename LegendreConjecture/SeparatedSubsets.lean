module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quantitative collision principle for arbitrary finite descriptions of subsets. -/

public section
namespace LegendreConjecture.Euler

open Finset

/-- An encoding using fewer than one bit per sixteen elements identifies two subsets
that disagree in one direction on more than an eighth of the ground set. -/
theorem separated_collision {α β : Type} [DecidableEq α] [Fintype β]
    (S : Finset α) (f : Finset α → β) {d : ℕ}
    (hd : 16 * d < S.card) (hf : Fintype.card β ≤ 2 ^ d) :
    ∃ u ⊆ S, ∃ v ⊆ S, S.card < 8 * (u \ v).card ∧ f u = f v := by
  classical
  by_contra! h
  let n := S.card
  let L := n - 2 * (n / 8)
  have small (u v : Finset α) (hu : u ⊆ S) (hv : v ⊆ S) (he : f u = f v) :
      (u \ v).card ≤ n / 8 := by
    have hh := h u hu v hv
    unfold n
    by_contra! h'
    exact hh (by omega) he
  have fibre (b : β) : #{v ∈ S.powerset | f v = b} * 2 ^ L ≤ 3 ^ n := by
    let T := {v ∈ S.powerset | f v = b}
    rcases T.eq_empty_or_nonempty with hT | ⟨u, hu⟩
    · change T.card * _ ≤ _
      simp [hT]
    let a := fun v ↦ S \ ((u \ v) ∪ (v \ u))
    have sub (w) (hw : w ∈ T) := mem_powerset.mp (mem_filter.mp hw).1
    have large (v) (hv : v ∈ T) : L ≤ (a v).card := by
      have e := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      have hm := (card_union_le (u \ v) (v \ u)).trans
        (Nat.add_le_add (small u v (sub _ hu) (sub _ hv) e)
          (small v u (sub _ hv) (sub _ hu) e.symm))
      have hl : S.card ≤ (a v).card + ((u \ v) ∪ (v \ u)).card := card_le_card_sdiff_add_card
      unfold L n at *
      omega
    have hinj : Set.InjOn a (↑T : Set (Finset α)) := by
      intro v hv w hw he
      have h1 := sub v hv
      have h2 := sub w hw
      unfold a at he
      ext x
      have hx := Finset.ext_iff.mp he x
      simp only [mem_sdiff, mem_union] at hx
      have hvx : x ∈ v → x ∈ S := fun h ↦ h1 h
      have hwx : x ∈ w → x ∈ S := fun h ↦ h2 h
      tauto
    calc
      T.card * 2 ^ L = ∑ _v ∈ T, 2 ^ L := by simp
      _ ≤ ∑ v ∈ T, 2 ^ (a v).card :=
        sum_le_sum fun v hv ↦ Nat.pow_le_pow_right (by decide) (large v hv)
      _ = ∑ A ∈ T.image a, 2 ^ A.card := by rw [sum_image hinj]
      _ ≤ ∑ A ∈ S.powerset, 2 ^ A.card := by
        apply sum_le_sum_of_subset
        exact image_subset_iff.mpr fun _ _ ↦ mem_powerset.mpr sdiff_subset
      _ = 3 ^ n := by simpa [n] using (prod_one_add (f := fun _ ↦ (2 : ℕ)) S).symm
  have hc : 2 ^ n * 2 ^ L ≤ 2 ^ d * 3 ^ n := by
    have hsum := sum_le_sum (s := univ) (fun b _ ↦ fibre b)
    rw [← sum_mul, ← card_eq_sum_card_fiberwise (fun v (_ : v ∈ S.powerset) ↦ mem_univ (f v)),
      card_powerset, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ hf)
  have he : 3 * d + 5 * n < (n + L) * 3 := by unfold L n; omega
  have hpow := Nat.pow_le_pow_left hc 3
  rw [← pow_add, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 3, pow_mul 3] at hpow
  have ht := hpow.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (show 3 ^ 3 ≤ 2 ^ 5 by decide) n))
  rw [← pow_mul, ← pow_add] at ht
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (by omega : d * 3 + 5 * n < (n + L) * 3)).not_ge ht

end LegendreConjecture.Euler
