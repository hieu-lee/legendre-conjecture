module

public import LegendreConjecture.Erdos385SquareCover
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.ByContra

/-! # Many distinct unit minors

Only count selections using the three rows of one prime at each endpoint.
Changing any label changes the selected row set. Permuting the same rows
does not enter the count.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Finset

def selectBlocks {L : ℕ} {P : Finset ℕ} (f : ↥(range L) → Candidates P) :
    CellCols L → CellRows L P := fun ji => ((f ji.2, ji.1), ji.2)

def unitBlockCount (a L h : ℕ) (P : Finset ℕ) : ℕ :=
  (univ.filter fun f : ↥(range L) → Candidates P =>
    cellMinors a L h P (selectBlocks f) = 1).card

theorem selectBlocks_det {a L h : ℕ} {P : Finset ℕ} (f : ↥(range L) → Candidates P) :
    cellMinors a L h P (selectBlocks f) =
      (2 : ℤ) ^ ∑ i : ↥(range L), stepsAt (a + i.val) h (f i).val := by
  have hdet : cycleStep.det = 2 := by rw [Matrix.det_fin_three]; decide +kernel
  have he : (cellMatrix a L h P).submatrix (selectBlocks f) id =
      Matrix.blockDiagonal (fun i : ↥(range L) => cycleStep ^ stepsAt (a + i.val) h (f i).val) := by
    ext ⟨j, i⟩ ⟨k, t⟩
    simp only [Matrix.submatrix_apply, selectBlocks, id_eq, cellMatrix,
      Matrix.blockDiagonal_apply', pathStack, Matrix.of_apply]
  simp only [cellMinors, he, Matrix.det_blockDiagonal, Matrix.det_pow, hdet, prod_pow_eq_pow_sum]

/-- Exact multiplicity of the unit minors with canonical row order. -/
theorem unitBlockCount_eq (a L h : ℕ) (P : Finset ℕ) :
    unitBlockCount a L h P =
      ∏ i : ↥(range L), (P.filter (primeHit (a + i.val) h)).card := by
  let good (i : ↥(range L)) := univ.filter fun p : Candidates P => primeHit (a + i.val) h p.val
  have hcard (i) : (good i).card = (P.filter (primeHit (a + i.val) h)).card := by
    apply card_bij (fun p _ => p.val)
    · intro p hp
      have hh := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨(mem_insert.mp p.property).resolve_left hh.1.ne_zero, hh⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro p hp
      obtain ⟨hp, hh⟩ := mem_filter.mp hp
      exact ⟨⟨p, mem_insert_of_mem hp⟩, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩
  simp_rw [← hcard]
  rw [← Fintype.card_piFinset, unitBlockCount]
  congr 1
  ext f
  rw [mem_filter, and_iff_right (mem_univ _), selectBlocks_det, Fintype.mem_piFinset]
  have hz (k : ℕ) : (2 : ℤ) ^ k = 1 ↔ k = 0 := by
    exact ⟨fun he => by
      by_contra h
      have hh := dvd_pow_self (2 : ℤ) h
      rw [he] at hh
      exact absurd hh (by decide), by rintro rfl; rfl⟩
  rw [hz, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_univ, true_and, forall_true_left, good, mem_filter, stepsAt_eq_zero]

/-- There are at least m choices independently at every endpoint, hence
at least m to the power of the cell length distinct unit minors. -/
theorem SquareSupply.unitBlockCount_lower {t h m : ℕ} {κ : ℝ} (ht : SquareSupply t h κ)
    (hm : (m : ℝ) * (Real.log (4 * (t : ℝ))) ^ 2 ≤ κ * t) :
    m ^ (2 * t + 1) ≤ unitBlockCount (t ^ 2) (2 * t + 1) h t.primesLE := by
  rw [unitBlockCount_eq]
  have he : m ^ (2 * t + 1) = ∏ _i : ↥(range (2 * t + 1)), m := by simp
  rw [he]
  apply prod_le_prod
  intro i _
  have hn : t ^ 2 + i.val ∈ Ico (t ^ 2) ((t + 1) ^ 2) := by
    have hi := mem_range.mp i.property
    rw [mem_Ico, show (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 by ring]
    omega
  have hcard : m < (squarePairs t (t ^ 2 + i.val) h).card := by
    by_contra! hh
    exact (ht _ hn).not_ge ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh)
      (sq_nonneg _)).trans hm)
  refine hcard.le.trans (card_le_card ?_)
  intro p hp
  obtain ⟨hp, hq, hpq, hl, hu⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp, primeHit_iff_product.mpr ⟨_, (Nat.mem_primesLE.mp hp).2,
    hpq, by rwa [hq.minFac_eq], hl, hu⟩⟩

end LegendreConjecture.Erdos385
