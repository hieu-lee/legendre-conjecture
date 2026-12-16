module

public import LegendreConjecture.Erdos385Diagonal

/-! A full-window example for the diagonal and joint tests. -/

open LegendreConjecture.Erdos385 Finset

private def forward (p j : ℕ) : ℕ :=
  if j ≤ 6 then j + 2 else if p = 3 then 9 - j else j - 6

private def backward (p j : ℕ) : ℕ :=
  if 2 < j then j - 2 else if p = 3 then 9 - j else j + 6

private theorem order_match (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j ∈ Icc 1 8) :
    blockingOrder 65 2 j p = blockingOrder 67 2 (forward p j) p := by
  by_cases h : p ≤ 10
  · have hmatch : ∀ q ∈ Icc 2 10, q.Prime → ∀ i ∈ Icc 1 8,
        blockingOrder 65 2 i q = blockingOrder 67 2 (forward q i) q := by decide +kernel
    exact hmatch p (mem_Icc.mpr ⟨hp.two_le, h⟩) hp j hj
  · rw [mem_Icc] at hj
    have hle : forward p j ≤ 8 := by unfold forward; split_ifs <;> omega
    simp only [blockingOrder, ite_eq_right (show ¬p ≤ j + 2 by omega),
      ite_eq_right (show ¬p ≤ forward p j + 2 by omega)]

public theorem example_diagonalLoss_eq (p : ℕ) (hp : p.Prime) (s : ℝ) :
    diagonalLoss 65 8 2 p s = diagonalLoss 67 8 2 p s := by
  unfold diagonalLoss
  congr 2
  apply sum_nbij' (forward p) (backward p)
  · intro j hj
    rw [mem_Icc] at hj ⊢
    unfold forward
    split_ifs <;> omega
  · intro j hj
    rw [mem_Icc] at hj ⊢
    unfold backward
    split_ifs <;> omega
  · intro j hj
    rw [mem_Icc] at hj
    unfold backward forward
    split_ifs <;> omega
  · intro j hj
    rw [mem_Icc] at hj
    unfold forward backward
    split_ifs <;> omega
  · intro j hj
    rw [order_match p hp j hj]

example : (65 - 1 : ℕ).sqrt = 8 ∧ (67 - 1 : ℕ).sqrt = 8 := by
  constructor <;> apply le_antisymm <;>
    first
    | exact Nat.le_sqrt'.mpr (by decide)
    | exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))

example : (compositeOffsets 65 8).card = 6 ∧ (compositeOffsets 67 8).card = 6 := by decide +kernel

example : F 65 = 66 ∧ F 67 = 70 := by decide +kernel

example : (∑ j ∈ compositeOffsets 65 8, jointWeight 65 8 2 j) < 1 ∧
    1 ≤ ∑ j ∈ compositeOffsets 67 8, jointWeight 67 8 2 j := by
  rw [← not_le, jointWeight_criterion, jointWeight_criterion]
  decide +kernel

-- At the first endpoint with a four-position square-root window this includes
-- the possible contribution from offset four.
example (n : ℕ) (hn : 17 ≤ n) :
    let H := (n - 1).sqrt
    (1 / 2 : ℝ)^H ≤ ∑ j ∈ compositeOffsets n H, jointWeight n H 0 j :=
  jointWeight_lower_zero (by omega) (Nat.le_sqrt'.mpr (by omega))
