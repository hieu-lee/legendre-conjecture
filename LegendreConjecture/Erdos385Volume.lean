module

public import LegendreConjecture.Erdos385Common
public import LegendreConjecture.Erdos385Cycle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import Mathlib.Tactic.Ring

/-! # The integer volume of simultaneous failures

Each endpoint has three columns shared by all candidate primes. The
determinantal divisor of the resulting rectangular matrix is exactly
two to the number of endpoints missed by every candidate. Even a
projection mixing different endpoints must pay this divisibility.
-/

@[expose] public section
noncomputable section

namespace LegendreConjecture.Erdos385

open Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

/-- One step for unavailable labels, including zero. Otherwise use the actual
divisor records of the three-cycle construction at this endpoint. -/
def stepsAt (n h p : ℕ) : ℕ :=
  if hp : p ≤ (n - 1).sqrt then cycleSteps n h ⟨p, Nat.lt_succ_of_le hp⟩ else 1

theorem stepsAt_zero (n h : ℕ) : stepsAt n h 0 = 1 := by
  rw [stepsAt, dite_eq_left (Nat.zero_le _)]
  exact cycleSteps_zero_label n h

theorem stepsAt_eq_zero (n h p : ℕ) : stepsAt n h p = 0 ↔ primeHit n h p := by
  unfold stepsAt
  split
  · rename_i hp
    let i : WindowLabel n := ⟨p, Nat.lt_succ_of_le hp⟩
    have he : 0 < cycleSteps n h i ↔ ∃ j, obstructionRecord n h i j := by
      simp [cycleSteps, obstructionMask, card_pos, Finset.Nonempty]
    rw [obstructionRecord_exists_iff] at he
    have hs := Nat.le_sqrt.mp hp
    have ht : p.Prime → p * p < n := by
      intro hpr
      have := Nat.mul_le_mul hpr.two_le hpr.two_le
      omega
    change cycleSteps n h i = 0 ↔ _
    rw [← Nat.le_zero, ← not_lt, he, not_not]
    exact ⟨fun h => ⟨h.1, ht h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · rename_i hp
    exact iff_of_false (by decide) (fun h => hp (Nat.le_sqrt.mpr (Nat.le_pred_of_lt h.2.1)))

/-- Candidate zero supplies the fixed one-step reference at each endpoint. -/
abbrev Candidates (P : Finset ℕ) := ↥(insert 0 P : Finset ℕ)

abbrev CellRows (L : ℕ) (P : Finset ℕ) := (Candidates P × Fin 3) × ↥(range L)
abbrev CellCols (L : ℕ) := Fin 3 × ↥(range L)

/-- Every quotient in the block with label `i` is evaluated at the same
integer `a + i`. The matrix is a direct sum over the possible endpoints. -/
def cellMatrix (a L h : ℕ) (P : Finset ℕ) : Matrix (CellRows L P) (CellCols L) ℤ :=
  Matrix.blockDiagonal fun i : ↥(range L) =>
    pathStack cycleStep (fun p : Candidates P => stepsAt (a + i.val) h p.val)

private def missed (a h : ℕ) (P : Finset ℕ) (i : ℕ) : ℕ :=
  if ∀ p ∈ P, ¬primeHit (a + i) h p then 1 else 0

private theorem missed_le (a h : ℕ) (P : Finset ℕ) (i : ℕ) (p : Candidates P) :
    missed a h P i ≤ stepsAt (a + i) h p.val := by
  unfold missed
  split
  · rename_i he
    refine Nat.one_le_iff_ne_zero.mpr fun hz => ?_
    have hp := (stepsAt_eq_zero ..).mp hz
    rcases mem_insert.mp p.property with h0 | hP
    · exact hp.1.ne_zero h0
    · exact he p.val hP hp
  · exact Nat.zero_le _

private theorem attained (a h : ℕ) (P : Finset ℕ) (i : ℕ) :
    ∃ p : Candidates P, stepsAt (a + i) h p.val = missed a h P i := by
  unfold missed
  split
  · exact ⟨⟨0, mem_insert_self _ _⟩, stepsAt_zero ..⟩
  · rename_i he
    push Not at he
    obtain ⟨p, hp, hh⟩ := he
    exact ⟨⟨p, mem_insert_of_mem hp⟩, (stepsAt_eq_zero ..).mpr hh⟩

/-- At unit separation the block price in exponential coordinates is additive,
including rectangular blocks and the empty family. Both sites retain the index. -/
theorem integerPrice_blockDiagonal_exp {K I J D : Type} [Field K] [Fintype I] [Fintype J]
    [Fintype D] [DecidableEq D] {v : AbsoluteValue K ℝ} (B : PlanePrice v)
    {x y : Plane} (hxy : dist x y = 1) (M : D → Matrix I J ℤ) :
    expBot (integerPrice B x y (Matrix.blockDiagonal M)) =
      ∑ i, expBot (integerPrice B x y (M i)) := by
  let T (i : D) (z : (I × D) × J × D) : K :=
    if z.1.2 = i ∧ z.2.2 = i then (M i z.1.1 z.2.1 : K) else 0
  let L := (Layout.atom x (I × D)).prod (Layout.atom y (J × D))
  have hb (i : D) : B.val L (T i) = integerPrice B x y (M i) := by
    let f (z : (I × D) × J × D) : K := if z.1.2 = i then 1 else 0
    let g (z : (I × D) × J × D) : K := if z.2.2 = i then 1 else 0
    apply le_antisymm
    · refine B.val_le_of_pull_mul (f := fun z => (z.1.1, z.2.1)) (g := f * g) ?_
        (Layout.Pure.mul (Layout.At.pure (s := x) ?_) (Layout.At.pure (s := y) ?_)) ?_ ?_
      · intro _ a b h
        exact ⟨fun e => congrArg (@Prod.fst I D) (h.1 e),
          fun e => congrArg (@Prod.fst J D) (h.2 e)⟩
      · intro a b h
        simp only [f, h.1 rfl]
      · intro a b h
        simp only [g, h.2 rfl]
      · intro z
        by_cases h : z.1.2 = i <;> by_cases h' : z.2.2 = i <;> simp [f, g, h, h']
      · intro z
        by_cases h : z.1.2 = i <;> by_cases h' : z.2.2 = i <;> simp [T, f, g, h, h']
    · refine B.val_le_of_pull (f := fun z => ((z.1, i), (z.2, i))) ?_ (by simp [T])
      intro _ a b h
      exact ⟨fun e => Prod.ext (h.1 e) rfl, fun e => Prod.ext (h.2 e) rfl⟩
  have he : (fun z : (I × D) × J × D => ((Matrix.blockDiagonal M) z.1 z.2 : K)) =
      ∑ i, T i := by
    funext z
    rw [Finset.sum_apply, Fintype.sum_eq_single z.1.2]
    · obtain ⟨⟨j, i⟩, ⟨k, t⟩⟩ := z
      simp [T, Matrix.blockDiagonal_apply', eq_comm]
    · intro i hi
      simp [T, Ne.symm hi]
  rw [integerPrice, he, B.direct (s := {x, y}) (by simp) (by
    exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp)) ((Layout.supp_atom _ _).trans (by simp))))]
  · simp only [Flat.Cap.width_pair, hxy]
    have h := expBot_soft (one_ne_zero : (1 : ℝ) ≠ 0) (fun i => B.val L (T i))
    simp only [inv_one, scaleBot_one] at h
    exact h.trans (Finset.sum_congr rfl fun i _ => congrArg expBot (hb i))
  · intro d hd i j a b hr ha hb'
    have hi : a.1.2 = i ∧ a.2.2 = i := by by_contra hn; simp [T, hn] at ha
    have hj : b.1.2 = j ∧ b.2.2 = j := by by_contra hn; simp [T, hn] at hb'
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with h | h
    · exact hi.1.symm.trans ((congrArg Prod.snd (hr.1 h)).trans hj.1)
    · exact hi.2.symm.trans ((congrArg Prod.snd (hr.2 h)).trans hj.2)

private theorem sum_missed (a L h : ℕ) (P : Finset ℕ) :
    (∑ i : ↥(range L), missed a h P i.val) = (commonMisses a L h P).card := by
  rw [← sum_subtype (range L) (fun _ => Iff.rfl) (missed a h P)]
  simp only [missed, sum_boole, Nat.cast_id, commonMisses]

/-- The genuine two-site price sees an additive loss for each common miss.
Passing to maximal minors turns that same loss count into an exponent. -/
theorem cellMatrix_exp {K : Type} [Field K] {v : AbsoluteValue K ℝ} (B : PlanePrice v)
    {x y : Plane} (hxy : dist x y = 1) (a L h : ℕ) (P : Finset ℕ) :
    expBot (integerPrice B x y (cellMatrix a L h P)) =
      3 * L - (1 - v 2) * (commonMisses a L h P).card := by
  have hsum : (∑ i : ↥(range L), (missed a h P i.val : ℝ)) = (commonMisses a L h P).card := by
    rw [← Nat.cast_sum, sum_missed]
  rw [cellMatrix, integerPrice_blockDiagonal_exp B hxy, ← hsum, Finset.mul_sum]
  have hthree : 3 * (L : ℝ) = ∑ _i : ↥(range L), (3 : ℝ) := by simp [mul_comm]
  rw [hthree, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨p, hp⟩ := attained a h P i.val
  rw [pathStack_price B x y _ _ p (fun j => hp.trans_le (missed_le a h P i.val j)), hp]
  unfold missed
  split
  · rw [pow_one, cycleStep_exp B hxy]
    push_cast
    ring
  · rw [pow_zero, ← Matrix.diagonal_one, integerPrice_diagonal_exp B hxy]
    norm_num

private def cellBasis (a L h : ℕ) (P : Finset ℕ) : Matrix (CellCols L) (CellCols L) ℤ :=
  Matrix.blockDiagonal fun i : ↥(range L) => cycleStep ^ missed a h P i.val

private theorem cellBasis_det (a L h : ℕ) (P : Finset ℕ) :
    (cellBasis a L h P).det = 2 ^ (commonMisses a L h P).card := by
  have hdet : cycleStep.det = 2 := by rw [Matrix.det_fin_three]; decide +kernel
  simp only [cellBasis, Matrix.det_blockDiagonal, Matrix.det_pow, hdet, prod_pow_eq_pow_sum,
    sum_missed]

private theorem cellMatrix_factor (a L h : ℕ) (P : Finset ℕ) :
    ∃ Q : Matrix (CellRows L P) (CellCols L) ℤ,
      cellMatrix a L h P = Q * cellBasis a L h P := by
  let Q (i : ↥(range L)) := pathStack cycleStep (fun p : Candidates P =>
    stepsAt (a + i.val) h p.val - missed a h P i.val)
  refine ⟨Matrix.blockDiagonal Q, ?_⟩
  rw [cellBasis, ← Matrix.blockDiagonal_mul]
  unfold cellMatrix
  congr 1
  funext i
  ext ⟨p, j⟩ k
  change (cycleStep ^ stepsAt (a + i.val) h p.val) j k =
    (cycleStep ^ (stepsAt (a + i.val) h p.val - missed a h P i.val) *
      cycleStep ^ missed a h P i.val) j k
  rw [← pow_add, Nat.sub_add_cancel (missed_le ..)]

/-- Even arbitrary integral combinations of the rows, across prime labels
and endpoints, pay a factor of two for every common failure. -/
theorem common_power_dvd_det (a L h : ℕ) (P : Finset ℕ)
    (R : Matrix (CellCols L) (CellRows L P) ℤ) :
    (2 : ℤ) ^ (commonMisses a L h P).card ∣ (R * cellMatrix a L h P).det := by
  obtain ⟨Q, he⟩ := cellMatrix_factor a L h P
  rw [he, ← Matrix.mul_assoc, Matrix.det_mul, cellBasis_det]
  exact dvd_mul_left _ _

/-- Coordinates of the top exterior product of the columns, with ordered
row choices. Repeating a row simply contributes a zero coordinate. -/
def cellMinors (a L h : ℕ) (P : Finset ℕ) (ρ : CellCols L → CellRows L P) : ℤ :=
  ((cellMatrix a L h P).submatrix ρ id).det

theorem common_power_dvd_minor (a L h : ℕ) (P : Finset ℕ) (ρ : CellCols L → CellRows L P) :
    (2 : ℤ) ^ (commonMisses a L h P).card ∣ cellMinors a L h P ρ := by
  obtain ⟨Q, he⟩ := cellMatrix_factor a L h P
  rw [cellMinors, he]
  change _ ∣ (Q.submatrix ρ id * cellBasis a L h P).det
  rw [Matrix.det_mul, cellBasis_det]
  exact dvd_mul_left _ _

theorem exists_minimal_minor (a L h : ℕ) (P : Finset ℕ) :
    ∃ ρ, cellMinors a L h P ρ = (2 : ℤ) ^ (commonMisses a L h P).card := by
  choose f hf using attained a h P
  let ρ : CellCols L → CellRows L P := fun ji => ((f ji.2.val, ji.1), ji.2)
  have he : (cellMatrix a L h P).submatrix ρ id = cellBasis a L h P := by
    ext ⟨j, i⟩ ⟨k, t⟩
    simp only [Matrix.submatrix_apply, ρ, id_eq, cellMatrix, cellBasis,
      Matrix.blockDiagonal_apply', pathStack, Matrix.of_apply, hf]
  exact ⟨ρ, by rw [cellMinors, he, cellBasis_det]⟩

/-- In exponential coordinates the price of the exterior product is exactly
the local absolute value of two raised to the common failure count. -/
theorem cellMinors_price {K : Type} [Field K] {v : AbsoluteValue K ℝ} (B : PlanePrice v)
    (z : Plane) (a L h : ℕ) (P : Finset ℕ) :
    expBot (B.val (Layout.atom z (CellCols L → CellRows L P))
      (fun ρ => (cellMinors a L h P ρ : K))) = v 2 ^ (commonMisses a L h P).card := by
  obtain ⟨σ, hσ⟩ := exists_minimal_minor a L h P
  rw [B.val_atom _ _ σ, expBot_logBot (v.nonneg _), hσ, Int.cast_pow, Int.cast_ofNat, map_pow]
  intro ρ
  obtain ⟨u, hu⟩ := common_power_dvd_minor a L h P ρ
  rw [hu, hσ, Int.cast_mul, map_mul]
  apply mul_le_of_le_one_right (v.nonneg _)
  exact B.ultra.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)

/-- At the long-prime cutoff the price can be computed from the two edges
of the cell. The width left after taking both reaches is truncated at zero. -/
theorem cellMinors_price_edges {K : Type} [Field K] {v : AbsoluteValue K ℝ} (B : PlanePrice v)
    (z : Plane) (a L h : ℕ) (P : Finset ℕ) (hlong : ∀ p ∈ P, L + h ≤ p) :
    expBot (B.val (Layout.atom z (CellCols L → CellRows L P))
      (fun ρ => (cellMinors a L h P ρ : K))) =
      v 2 ^ (L - (P.sup (prefixReach a L h) + P.sup (suffixReach a L h))) := by
  rw [cellMinors_price, commonMisses_eq hlong, Nat.card_Ico, Nat.sub_sub, add_comm
    (P.sup (suffixReach a L h))]

/-- One putative failure at margin `h` forces `r+1` separate factors of two
at margin `h+r` when the cell contains its `r` predecessors. -/
theorem commonMisses_lower {a L h r n : ℕ} (hn : a + r ≤ n) (hi : n < a + L)
    (he : F n ≤ n + h) (P : Finset ℕ) :
    r + 1 ≤ (commonMisses a L (h + r) P).card := by
  have hs : Icc (n - a - r) (n - a) ⊆ commonMisses a L (h + r) P := by
    intro i hi'
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi'
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    intro p _ hhit
    have hfail := (monotone_F (by omega : a + i ≤ n)).trans he
    have := (gain_iff_primeHit ..).mpr ⟨p, hhit⟩
    omega
  have := card_le_card hs
  rw [Nat.card_Icc] at this
  omega

/-- A single nonzero integral contraction below the forced height certifies
every endpoint in the inner interval. -/
theorem gain_of_small_contraction {a L h r : ℕ} {P : Finset ℕ}
    (R : Matrix (CellCols L) (CellRows L P) ℤ)
    (hz : (R * cellMatrix a L (h + r) P).det ≠ 0)
    (hsmall : (R * cellMatrix a L (h + r) P).det.natAbs < 2 ^ (r + 1))
    {n : ℕ} (hn : a + r ≤ n) (hi : n < a + L) : n + h < F n := by
  by_contra! he
  have hd := common_power_dvd_det a L (h + r) P R
  have hpow := pow_dvd_pow (2 : ℤ) (commonMisses_lower hn hi he P)
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr (hpow.trans hd))
  rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl] at hh
  omega

end LegendreConjecture.Erdos385
