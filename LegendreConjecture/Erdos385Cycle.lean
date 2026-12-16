module

public import LegendreConjecture.Erdos385Subsets
public import Mathlib.LinearAlgebra.Matrix.Notation
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import Mathlib.Tactic.Linarith

/-! # A three-cycle that converts obstruction counts into a local price gap

All rows compete at one site. At each recorded obstruction a token can
stay or advance by one step on a cycle. The stacked path matrices have
constant geometric price and two possible prices at a place above two.
-/

@[expose] public section
noncomputable section

namespace LegendreConjecture.Erdos385

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
  {I J M : Type} [Fintype I] [Fintype J] [Fintype M]

/-- Place the rows and columns at the two indicated sites. -/
def integerPrice (P : PlanePrice v) (a b : Plane) (A : Matrix I J ℤ) : WithBot ℝ :=
  P.val ((Layout.atom a I).prod (Layout.atom b J)) (fun z => (A z.1 z.2 : K))

private theorem left_le (P : PlanePrice v) (a b : Plane) (L : Matrix M I ℤ)
    (A : Matrix I J ℤ) : integerPrice P a b (L * A) ≤ integerPrice P a b A := by
  refine P.val_le_of_pull_contract (Layout.atom a I)
    (fun z => (z.2, z.1.2)) (fun z => (L z.1.1 z.2 : K)) ?_
    (Layout.At.pure (s := a) ?_) ?_ ?_
  · intro s x y h
    exact ⟨h.2, h.1.2⟩
  · intro x y h
    simp only [h.1.1 rfl, h.2 rfl]
  · exact fun _ => P.ultra.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
  · intro y
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem right_le (P : PlanePrice v) (a b : Plane) (A : Matrix I J ℤ)
    (R : Matrix J M ℤ) : integerPrice P a b (A * R) ≤ integerPrice P a b A := by
  refine P.val_le_of_pull_contract (Layout.atom b J)
    (fun z => (z.1.1, z.2)) (fun z => (R z.2 z.1.2 : K)) ?_
    (Layout.At.pure (s := b) ?_) ?_ ?_
  · intro s x y h
    exact ⟨h.1.1, h.2⟩
  · intro x y h
    simp only [h.1.2 rfl, h.2 rfl]
  · exact fun _ => P.ultra.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
  · intro y
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

/-- Vertical stack of powers of one integral transition matrix. -/
def pathStack [DecidableEq J] (A : Matrix J J ℤ) (k : I → ℕ) : Matrix (I × J) J ℤ :=
  Matrix.of fun ij r => (A ^ k ij.1) ij.2 r

/-- The block with the fewest steps generates the whole stack by integral row
operations. This holds for every nonarchimedean tensor price. -/
theorem pathStack_price [DecidableEq J] (P : PlanePrice v) (a b : Plane)
    (A : Matrix J J ℤ) (k : I → ℕ) (i : I) (hi : ∀ j, k i ≤ k j) :
    integerPrice P a b (pathStack A k) = integerPrice P a b (A ^ k i) := by
  apply le_antisymm
  · let L : Matrix (I × J) J ℤ := Matrix.of fun jr l => (A ^ (k jr.1 - k i)) jr.2 l
    have he : pathStack A k = L * A ^ k i := by
      ext ⟨j, r⟩ t
      change (A ^ k j) r t = (A ^ (k j - k i) * A ^ k i) r t
      rw [← pow_add, Nat.sub_add_cancel (hi j)]
    rw [he]
    exact left_le P a b _ _
  · refine P.val_le_of_pull (f := fun z => ((i, z.1), z.2)) ?_ (fun _ => rfl)
    intro s x y h
    exact ⟨fun e => congrArg (Prod.mk i) (h.1 e), h.2⟩

/-- One step of the stay-or-advance walk. -/
def cycleStep : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 0; 0, 1, 1; 1, 0, 1]

private theorem cycleStep_diagonal (P : PlanePrice v) (a b : Plane) :
    integerPrice P a b cycleStep =
      integerPrice P a b (Matrix.diagonal (![1, 1, 2] : Fin 3 → ℤ)) := by
  let D := Matrix.diagonal (![1, 1, 2] : Fin 3 → ℤ)
  let L : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; -1, 1, 1]
  let R : Matrix (Fin 3) (Fin 3) ℤ := !![1, -1, 1; 0, 1, -1; 0, 0, 1]
  let L' : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 1, -1, 1]
  let R' : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 0; 0, 1, 1; 0, 0, 1]
  have hd : D = L * cycleStep * R := by
    decide +kernel
  have he : cycleStep = L' * D * R' := by
    decide +kernel
  change integerPrice P a b cycleStep = integerPrice P a b D
  apply le_antisymm
  · rw [he]
    exact (right_le P a b _ _).trans (left_le P a b _ _)
  · rw [hd]
    exact (right_le P a b _ _).trans (left_le P a b _ _)

theorem integerPrice_diagonal_exp [DecidableEq J] (P : PlanePrice v) {a b : Plane}
    (hab : dist a b = 1) (w : J → ℤ) :
    expBot (integerPrice P a b (Matrix.diagonal w)) = ∑ j, v (w j : K) := by
  have hd : (fun z : J × J => ((Matrix.diagonal w) z.1 z.2 : K)) =
      ∑ i : J, (w i : K) • (fun z => if z = (i, i) then (1 : K) else 0) := by
    funext ⟨i, j⟩
    rw [Finset.sum_apply, Fintype.sum_eq_single i]
    · by_cases he : i = j
      · subst j
        simp
      · simp [he, Ne.symm he]
    · intro t ht
      simp [Ne.symm ht]
  rw [integerPrice, hd, P.direct (s := {a, b}) (by simp) (by
    exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp)) ((Layout.supp_atom _ _).trans (by simp))))]
  · simp only [P.val_smul, P.val_delta, add_zero, Flat.Cap.width_pair, hab]
    have h := expBot_soft (one_ne_zero : (1 : ℝ) ≠ 0) (fun j => logBot (v (w j : K)))
    simp only [inv_one, scaleBot_one] at h
    rw [h]
    exact Finset.sum_congr rfl fun _ _ => expBot_logBot (v.nonneg _)
  · intro d hd i j x y hr hx hy
    have ex : x = (i, i) := by by_contra hn; simp [hn] at hx
    have ey : y = (j, j) := by by_contra hn; simp [hn] at hy
    subst x y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    exact hd.elim hr.1 hr.2

/-- At unit separation, two invariant factors are units and the last is two. -/
theorem cycleStep_exp (P : PlanePrice v) {a b : Plane} (hab : dist a b = 1) :
    expBot (integerPrice P a b cycleStep) = 2 + v 2 := by
  rw [cycleStep_diagonal, integerPrice_diagonal_exp P hab, Fin.sum_univ_three]
  norm_num

/-- The number of steps in the block at label `i`. Ineligible labels take one
step, which gives a fixed reference block even for an empty search. -/
def cycleSteps (n h : ℕ) (i : WindowLabel n) : ℕ :=
  (obstructionMask n h i).val.card

theorem cycleSteps_zero_label (n h : ℕ) : cycleSteps n h 0 = 1 := by
  classical
  have he : (obstructionMask n h 0).val = {0} := by
    ext j
    simp [obstructionMask, obstructionRecord]
  rw [cycleSteps, he, Finset.card_singleton]

theorem gain_iff_zero_steps (n h : ℕ) :
    n + h < F n ↔ ∃ i : WindowLabel n, cycleSteps n h i = 0 := by
  have hz (i : WindowLabel n) : cycleSteps n h i = 0 ↔
      i.val.Prime ∧ 0 < n % i.val ∧ h + n % i.val < i.val ∧ i.val ≤ (n / i.val).minFac := by
    have he : 0 < cycleSteps n h i ↔ ∃ j, obstructionRecord n h i j := by
      simp [cycleSteps, obstructionMask, Finset.card_pos, Finset.Nonempty]
    rw [obstructionRecord_exists_iff] at he
    simpa only [not_lt, Nat.le_zero, not_not] using not_congr he
  rw [gain_iff_quotient]
  constructor
  · rintro ⟨p, hp, hv⟩
    exact ⟨⟨p, Nat.lt_succ_iff.mpr (Finset.mem_Icc.mp hp).2⟩, (hz _).mpr hv⟩
  · rintro ⟨i, hi⟩
    have h := (hz i).mp hi
    exact ⟨i.val, Finset.mem_Icc.mpr ⟨h.1.two_le, Nat.lt_succ_iff.mp i.isLt⟩, h⟩

/-- The price of the stacked walk with unit separation, in exponential coordinates. -/
theorem cycle_exp (P : PlanePrice v) {a b : Plane} (hab : dist a b = 1) (n h : ℕ) :
    expBot (integerPrice P a b (pathStack cycleStep (cycleSteps n h))) =
      if n + h < F n then 3 else 2 + v 2 := by
  by_cases hg : n + h < F n
  · obtain ⟨i, hi⟩ := (gain_iff_zero_steps n h).mp hg
    rw [ite_eq_left hg, pathStack_price P a b _ _ i (fun _ => by rw [hi]; exact Nat.zero_le _),
      hi, pow_zero, ← Matrix.diagonal_one, integerPrice_diagonal_exp P hab]
    simp
  · have hmin : ∀ j, cycleSteps n h 0 ≤ cycleSteps n h j := by
      intro j
      rw [cycleSteps_zero_label]
      exact Nat.one_le_iff_ne_zero.mpr fun hj => hg ((gain_iff_zero_steps n h).mpr ⟨j, hj⟩)
    rw [ite_eq_right hg, pathStack_price P a b _ _ 0 hmin, cycleSteps_zero_label,
      pow_one, cycleStep_exp P hab]

/-- A place over two detects every exception by a fixed positive gap.
The geometric value is independent of the endpoint. -/
theorem cycle_price_gap [CharZero K] (G : ColdPrice K) (P : PlanePrice v)
    (hv : v 2 < 1) {a b : Plane} (hab : dist a b = 1) (n h : ℕ) :
    let T := pathStack cycleStep (cycleSteps n h)
    expBot (integerPrice G.toPrice a b T) = 3 ∧
      (integerPrice P a b T < integerPrice G.toPrice a b T ↔ F n ≤ n + h) := by
  dsimp only
  have hg := cycle_exp G.toPrice hab n h
  rw [trivAV_eq_one (by norm_num : (2 : K) ≠ 0)] at hg
  norm_num at hg
  rw [← expBot_lt_expBot, hg, cycle_exp P hab]
  refine ⟨rfl, ?_⟩
  split
  · simp [not_le.mpr (by assumption : n + h < F n)]
  · exact iff_of_true (by linarith) (by omega)

/-- Squared Euclidean norm of the integer coefficient array. -/
def cycleMass (n h : ℕ) : ℝ :=
  ∑ ij, ∑ r, ((pathStack cycleStep (cycleSteps n h) ij r : ℤ) : ℝ) ^ 2

theorem cycleMass_lower (n h : ℕ) : 6 ≤ cycleMass n h := by
  rw [cycleMass, Fintype.sum_prod_type]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : WindowLabel n =>
    ∑ j, ∑ r, ((pathStack cycleStep (cycleSteps n h) (i, j) r : ℤ) : ℝ) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_univ 0))
  simp only [pathStack, Matrix.of_apply, cycleSteps_zero_label, pow_one]
  norm_num [Fin.sum_univ_three, cycleStep]

/-- Varying the scale cannot make the loss at two exceed the available
archimedean height. The estimate on the left uses the three invariant factors,
and the one on the right uses just the block at label zero. -/
theorem cycle_loss_slack (P : PlanePrice v) {a b : Plane} (hab : dist a b = 1)
    {t : ℝ} (ht : 0 < t) (hv : v 2 = (2 : ℝ) ^ (-t)) (n h : ℕ) :
    let T := pathStack cycleStep (cycleSteps n h)
    Real.log 3 - Real.log (expBot (integerPrice P a b T)) ≤ t * Real.log 2 / 3 ∧
      t * Real.log 2 / 3 < t * (Real.log (cycleMass n h) / 2) := by
  dsimp only
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht2 := mul_pos ht h2
  constructor
  · rw [cycle_exp P hab]
    split
    · linarith
    have hx : 0 < v 2 := by rw [hv]; positivity
    have hcube : (3 : ℝ) ^ 3 * v 2 ≤ (2 + v 2) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (v 2 - 1)) (by linarith : 0 ≤ v 2 + 8)]
    have hl := Real.log_le_log (by positivity) hcube
    rw [Real.log_mul (by norm_num) hx.ne', Real.log_pow, Real.log_pow] at hl
    have he : Real.log (v 2) = -t * Real.log 2 := by
      rw [hv, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    rw [he] at hl
    push_cast at hl
    linarith
  · have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) < cycleMass n h from lt_of_lt_of_le (by norm_num) (cycleMass_lower n h))
    linarith [mul_lt_mul_of_pos_left hl ht]

end LegendreConjecture.Erdos385
