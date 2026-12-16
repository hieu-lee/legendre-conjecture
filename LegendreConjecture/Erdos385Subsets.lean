module

public import LegendreConjecture.Erdos385Price
import Mathlib.Data.Nat.Choose.Sum

/-! # Simultaneous subset tests on a third tensor site -/

@[expose] public section
noncomputable section

namespace LegendreConjecture.Erdos385

open Finset OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] {α : Type} [DecidableEq α] {U : Finset α}

private theorem subset_inversion (X Y : ↥U.powerset) :
    (∑ D : ↥U.powerset, if X.val ∪ D.val ⊆ Y.val ∧ Disjoint D.val X.val then
      (-1 : K) ^ D.val.card else 0) = if Y = X then 1 else 0 := by
  by_cases hs : X.val ⊆ Y.val
  · have he : U.powerset.filter (fun D => X.val ∪ D ⊆ Y.val ∧ Disjoint D X.val) =
        (Y.val \ X.val).powerset := by
      ext D
      simp only [mem_filter, mem_powerset, union_subset_iff, hs, true_and, subset_sdiff]
      exact ⟨fun h => h.2, fun h => ⟨h.1.trans (mem_powerset.mp Y.2), h⟩⟩
    have hz : Y.val \ X.val = ∅ ↔ Y = X := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Subtype.ext (Subset.antisymm h hs), fun h => h.symm ▸ Subset.rfl⟩
    let g := fun D : Finset α =>
      if X.val ∪ D ⊆ Y.val ∧ Disjoint D X.val then (-1 : K) ^ D.card else 0
    rw [← sum_subtype U.powerset (fun _ => Iff.rfl) g]
    unfold g
    rw [← sum_filter, he]
    have h := congrArg (fun u : ℤ => (u : K))
      (sum_powerset_neg_one_pow_card (x := Y.val \ X.val))
    simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, apply_ite,
      Int.cast_zero, hz] using h
  · have hne : Y ≠ X := fun h => hs (h ▸ Subset.rfl)
    simp [union_subset_iff, hs, hne]

/-- Recording every subset of the prime mask simultaneously is equivalent
to recording the mask once. The inverse uses inclusion-exclusion at the third
site alone, so it is integral for every valuation and works in any characteristic. -/
theorem allSubsets_price {I : Type} [Finite I] [DecidableEq I] {v : AbsoluteValue K ℝ}
    (P : FlexPrice Plane v) (a b c : Plane) (f : I → ↥U.powerset) (w : I → K) :
    P.val ((Layout.wire a b I).prod (Layout.atom c ↥U.powerset))
        (fun z => if z.1.1 = z.1.2 ∧ z.2.val ⊆ (f z.1.1).val then w z.1.1 else 0) =
      P.val ((Layout.wire a b I).prod (Layout.atom c ↥U.powerset))
        (fun z => if z.1.1 = z.1.2 ∧ f z.1.1 = z.2 then w z.1.1 else 0) := by
  classical
  apply le_antisymm
  · refine P.val_le_of_pull_contract (Layout.atom c ↥U.powerset)
      (fun z => (z.1.1, z.2))
      (fun z => if z.1.2.val ⊆ z.2.val then 1 else 0) ?_
      (Layout.At.pure (s := c) ?_) ?_ ?_
    · intro s x y h
      exact ⟨h.1.1, h.2⟩
    · intro x y h
      simp only [h.1.2 rfl, h.2 rfl]
    · intro z
      split <;> simp
    · rintro ⟨⟨i, k⟩, X⟩
      by_cases hik : i = k
      · subst k
        rw [Fintype.sum_eq_single (f i)]
        · simp
        · intro j hj
          simp [Ne.symm hj]
      · simp [hik]
  · let join (X D : ↥U.powerset) : ↥U.powerset :=
      ⟨X.val ∪ D.val, mem_powerset.mpr
        (union_subset (mem_powerset.mp X.2) (mem_powerset.mp D.2))⟩
    refine P.val_le_of_pull_contract (Layout.atom c ↥U.powerset)
      (fun z => (z.1.1, join z.1.2 z.2))
      (fun z => if Disjoint z.2.val z.1.2.val then (-1 : K) ^ z.2.val.card else 0)
      ?_ (Layout.At.pure (s := c) ?_) ?_ ?_
    · intro s x y h
      exact ⟨h.1.1, fun e => congrArg₂ join (h.1.2 e) (h.2 e)⟩
    · intro x y h
      simp only [h.1.2 rfl, h.2 rfl]
    · intro z
      split <;> simp
    · rintro ⟨⟨i, k⟩, X⟩
      by_cases hik : i = k
      · subst k
        have h := congrArg (fun u : K => w i * u) (subset_inversion (K := K) X (f i))
        simp only [mul_sum, mul_ite, mul_one, mul_zero] at h
        simp only [true_and]
        refine h.symm.trans (sum_congr rfl fun D _ => ?_)
        by_cases hs : X.val ∪ D.val ⊆ (f i).val <;>
          by_cases hd : Disjoint D.val X.val <;> simp only [join, hs, hd, and_self, true_and,
            false_and, ite_true, ite_false, mul_zero, zero_mul]
      · simp [hik]

open scoped Classical in
/-- The set of all records at a given row of the obstruction matrix. -/
def obstructionMask (n h : ℕ) (i : WindowLabel n) :
    ↥(univ : Finset (WindowLabel n)).powerset :=
  ⟨univ.filter (obstructionRecord n h i), mem_powerset.mpr (subset_univ _)⟩

/-- With all subset tests on the independent site the local price is still
exactly the geometric one, even when many different divisors block a row. -/
theorem obstructionSubsets_no_loss {v : AbsoluteValue K ℝ} (P : PlanePrice v)
    (G : ColdPrice K) (a b c : Plane) (n h : ℕ) :
    let L := (Layout.wire a b (WindowLabel n)).prod
      (Layout.atom c ↥(univ : Finset (WindowLabel n)).powerset)
    let T := fun z : (WindowLabel n × WindowLabel n) ×
        ↥(univ : Finset (WindowLabel n)).powerset =>
      if z.1.1 = z.1.2 ∧ z.2.val ⊆ (obstructionMask n h z.1.1).val then
        (if (obstructionMask n h z.1.1).val.Nonempty then (1 : K) else 0) else 0
    P.val L T = G.val L T := by
  let f := obstructionMask n h
  let w := fun i => if (f i).val.Nonempty then (1 : K) else 0
  dsimp only
  rw [allSubsets_price P.toFlexPrice a b c f w, allSubsets_price G.toFlexPrice a b c f w,
    thirdSite_price P a b c f w, thirdSite_price G.toPrice a b c f w]
  have he (i) : v (w i) = trivAV K (w i) := by
    unfold w
    split <;> simp
  simp_rw [he]

end LegendreConjecture.Erdos385
