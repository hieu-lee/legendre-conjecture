module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Repeated indices in a mixed fourth moment

We keep ordered tuples throughout. Removing the six pair equalities requires
correction terms for triples, two pairs, and the all-equal tuple.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Finset

variable {ι : Type*} [DecidableEq ι] (s : Finset ι)

/-- The ordered part of the mixed fourth moment with all four labels distinct. -/
def distinctFour (x y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ k ∈ (s.erase i).erase j,
    ∑ l ∈ ((s.erase i).erase j).erase k, x i * x j * y k * y l

private def triple (x y z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ k ∈ (s.erase i).erase j, x i * y j * z k

private theorem pair_eq (x y : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, x i * y j) =
      (∑ i ∈ s, x i) * (∑ j ∈ s, y j) - ∑ i ∈ s, x i * y i := by
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum, sum_erase_eq_sub hi, mul_sub]

private theorem triple_eq (x y z : ι → ℝ) :
    triple s x y z =
      (∑ i ∈ s, x i) * (∑ j ∈ s, y j) * (∑ k ∈ s, z k) -
        (∑ i ∈ s, x i * y i) * (∑ k ∈ s, z k) -
        (∑ i ∈ s, x i * z i) * (∑ j ∈ s, y j) -
        (∑ i ∈ s, x i) * (∑ j ∈ s, y j * z j) +
        2 * ∑ i ∈ s, x i * y i * z i := by
  have h : triple s x y z =
      (∑ i ∈ s, ∑ j ∈ s.erase i, x i * y j) * (∑ k ∈ s, z k) -
      (∑ i ∈ s, ∑ j ∈ s.erase i, x i * z i * y j) -
      (∑ i ∈ s, ∑ j ∈ s.erase i, x i * (y j * z j)) := by
    simp only [triple, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [← mul_sum, sum_erase_eq_sub hj, sum_erase_eq_sub hi]
    ring
  rw [h, pair_eq, pair_eq s (fun i => x i * z i) y, pair_eq s x (fun i => y i * z i)]
  simp only [show (fun i => x i * z i * y i) = (fun i => x i * y i * z i)
    from funext fun i => by ring, ← mul_assoc]
  ring

private theorem distinctFour_rec (x y : ι → ℝ) :
    distinctFour s x y =
      triple s x x y * (∑ k ∈ s, y k) -
      triple s (fun i => x i * y i) x y -
      triple s x (fun i => x i * y i) y -
      triple s x x (fun i => y i ^ 2) := by
  simp only [distinctFour, triple, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    sum_congr rfl fun k hk => ?_
  rw [← mul_sum, sum_erase_eq_sub hk, sum_erase_eq_sub hj, sum_erase_eq_sub hi]
  ring

theorem distinctFour_eq (x y : ι → ℝ) :
    distinctFour s x y =
      (∑ i ∈ s, x i)^2 * (∑ i ∈ s, y i)^2 -
      (∑ i ∈ s, x i^2) * (∑ i ∈ s, y i)^2 -
      (∑ i ∈ s, y i^2) * (∑ i ∈ s, x i)^2 -
      4 * (∑ i ∈ s, x i * y i) * (∑ i ∈ s, x i) * (∑ i ∈ s, y i) +
      (∑ i ∈ s, x i^2) * (∑ i ∈ s, y i^2) +
      2 * (∑ i ∈ s, x i * y i)^2 +
      4 * (∑ i ∈ s, x i^2 * y i) * (∑ i ∈ s, y i) +
      4 * (∑ i ∈ s, y i^2 * x i) * (∑ i ∈ s, x i) -
      6 * ∑ i ∈ s, x i^2 * y i^2 := by
  rw [distinctFour_rec]
  simp only [triple_eq, pow_two, mul_assoc, mul_left_comm, mul_comm]
  ring


omit [DecidableEq ι] in
private theorem mixed_three_le (x y : ι → ℝ) {b : ℝ}
    (hx : (∑ i ∈ s, x i ^ 2) ≤ b) (hy : (∑ i ∈ s, y i ^ 2) ≤ b) (z : ℝ) :
    2 * |(∑ i ∈ s, x i ^ 2 * y i) * z| ≤ b * (b + z^2) := by
  have hb : 0 ≤ b := (sum_nonneg fun _ _ => sq_nonneg _).trans hy
  rw [sum_mul]
  calc
    _ ≤ 2 * ∑ i ∈ s, |x i ^ 2 * y i * z| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (∑ i ∈ s, x i ^ 2) * (b + z^2) := by
      rw [mul_sum, sum_mul]
      apply sum_le_sum
      intro i hi
      have hi' := (single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _) hi).trans hy
      rw [mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [abs_mul]
      nlinarith [sq_nonneg (|y i| - |z|), sq_abs (y i), sq_abs z]
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (add_nonneg hb (sq_nonneg _))

omit [DecidableEq ι] in
private theorem mixed_four_le (x y : ι → ℝ) {b : ℝ}
    (hx : (∑ i ∈ s, x i ^ 2) ≤ b) (hy : (∑ i ∈ s, y i ^ 2) ≤ b) :
    (∑ i ∈ s, x i ^ 2 * y i ^ 2) ≤ b^2 := by
  have hb : 0 ≤ b := (sum_nonneg fun _ _ => sq_nonneg _).trans hy
  rw [pow_two]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx hb)
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    ((single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _) hi).trans hy)
    (sq_nonneg _)

/-- Absolute cost of removing all the repeated labels, with cancellation
retained in the two complete linear sums. -/
theorem distinctFour_error (x y : ι → ℝ) {b : ℝ}
    (hx : (∑ i ∈ s, x i ^ 2) ≤ b) (hy : (∑ i ∈ s, y i ^ 2) ≤ b) :
    |(∑ i ∈ s, x i)^2 * (∑ i ∈ s, y i)^2 - distinctFour s x y| ≤
      5 * b * ((∑ i ∈ s, x i)^2 + (∑ i ∈ s, y i)^2) + 13 * b^2 := by
  have hx₀ : 0 ≤ ∑ i ∈ s, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hy₀ : 0 ≤ ∑ i ∈ s, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb := hx₀.trans hx
  have hp : (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, y i ^ 2) ≤ b^2 := by
    rw [pow_two]
    exact mul_le_mul hx hy hy₀ hb
  have hc := (sum_mul_sq_le_sq_mul_sq s x y).trans hp
  have hcm : |∑ i ∈ s, x i * y i| ≤ b := abs_le.mpr (abs_le_of_sq_le_sq' hc hb)
  have hm : 2 * |(∑ i ∈ s, x i * y i) * ((∑ i ∈ s, x i) * (∑ i ∈ s, y i))| ≤
      b * ((∑ i ∈ s, x i)^2 + (∑ i ∈ s, y i)^2) := by
    rw [abs_mul, mul_left_comm]
    refine mul_le_mul hcm ?_ (by positivity) hb
    rw [abs_mul]
    nlinarith [sq_nonneg (|∑ i ∈ s, x i| - |∑ i ∈ s, y i|),
      sq_abs (∑ i ∈ s, x i), sq_abs (∑ i ∈ s, y i)]
  have ht := mixed_three_le s x y hx hy (∑ i ∈ s, y i)
  have hu := mixed_three_le s y x hy hx (∑ i ∈ s, x i)
  have hf := mixed_four_le s x y hx hy
  have hf₀ : 0 ≤ ∑ i ∈ s, x i ^ 2 * y i ^ 2 :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm' := abs_le.mp (show |(∑ i ∈ s, x i * y i) *
      ((∑ i ∈ s, x i) * (∑ i ∈ s, y i))| ≤
      b * ((∑ i ∈ s, x i)^2 + (∑ i ∈ s, y i)^2) / 2 by linarith)
  have ht' := abs_le.mp (show |(∑ i ∈ s, x i ^ 2 * y i) * (∑ i ∈ s, y i)| ≤
      b * (b + (∑ i ∈ s, y i)^2) / 2 by linarith)
  have hu' := abs_le.mp (show |(∑ i ∈ s, y i ^ 2 * x i) * (∑ i ∈ s, x i)| ≤
      b * (b + (∑ i ∈ s, x i)^2) / 2 by linarith)
  have hx' := mul_le_mul_of_nonneg_right hx (sq_nonneg (∑ i ∈ s, y i))
  have hy' := mul_le_mul_of_nonneg_right hy (sq_nonneg (∑ i ∈ s, x i))
  rw [distinctFour_eq, abs_le]
  constructor
  · linarith only [ht'.2, hu'.2, hm'.1, hf₀, hp, hc,
      mul_nonneg hx₀ (sq_nonneg (∑ i ∈ s, y i)), mul_nonneg hy₀ (sq_nonneg (∑ i ∈ s, x i)),
      mul_nonneg hb (sq_nonneg (∑ i ∈ s, x i)), mul_nonneg hb (sq_nonneg (∑ i ∈ s, y i)),
      sq_nonneg b]
  · linarith only [ht'.1, hu'.1, hm'.2, hf, hx', hy', mul_nonneg hx₀ hy₀,
      sq_nonneg (∑ i ∈ s, x i * y i), sq_nonneg b]

end LegendreConjecture.Erdos385
