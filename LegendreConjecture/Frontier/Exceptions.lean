module

public import LegendreConjecture.GapPacking
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Transfer from dyadic long-gap mass to the number of skipped square intervals. -/

@[expose] public section

namespace LegendreConjecture.GapPacking

open Finset Filter

noncomputable def squareRootGapStarts (x : ℝ) : Finset ℕ := by
  classical
  exact (range (⌊2 * x⌋₊ + 1)).filter fun p ↦
    x ≤ (p : ℝ) ∧ p.Prime ∧ Real.sqrt x ≤ (↑(following p - p) : ℝ)

/-- The gap mass in Järviniemi's Theorem 1.1 uses starts in `[x, 2x]`
and the fixed threshold `√x` over the entire block. -/
noncomputable def squareRootGapMass (x : ℝ) : ℝ :=
  ∑ p ∈ squareRootGapStarts x, (↑(following p - p) : ℝ)

/-- Järviniemi's bound, stated as an input proposition for real dyadic scales. -/
def JarviniemiLongGaps : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℝ in atTop, squareRootGapMass x ≤ C * x ^ (57 / 100 + ε)

private theorem sum_gap_union_le (s t : Finset ℕ) :
    (∑ p ∈ s ∪ t, (↑(following p - p) : ℝ)) ≤
      (∑ p ∈ s, (↑(following p - p) : ℝ)) + ∑ p ∈ t, (↑(following p - p) : ℝ) := by
  have hid := sum_union_inter (s₁ := s) (s₂ := t) (f := fun p ↦ (↑(following p - p) : ℝ))
  have hnonneg : 0 ≤ ∑ p ∈ s ∩ t, (↑(following p - p) : ℝ) :=
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith

/-- Three dyadic blocks suffice even when an enclosing gap starts before `N²`.
Every qualifying gap remains above the longest of the three square-root thresholds. -/
theorem missed_count_le_three_gap_masses {N : ℕ} (hN : 2 ≤ N) :
    ((emptyIndices N).card : ℝ) * (2 * N + 1) ≤
      squareRootGapMass ((N : ℝ) ^ 2 / 2) + squareRootGapMass ((N : ℝ) ^ 2) +
        squareRootGapMass (2 * (N : ℝ) ^ 2) := by
  classical
  let X : ℝ := (N : ℝ) ^ 2
  have hX : 0 ≤ X := sq_nonneg _
  let D₀ := squareRootGapStarts (X / 2)
  let D₁ := squareRootGapStarts X
  let D₂ := squareRootGapStarts (2 * X)
  have hcover : longGapStarts N ⊆ D₀ ∪ D₁ ∪ D₂ := by
    intro p hp
    obtain ⟨hpI, hpP, hpG⟩ := mem_longGapStarts.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hpI
    have hlowN : N ^ 2 < p * 2 := by omega
    have hlow : X / 2 ≤ (p : ℝ) := by
      have ht : (N : ℝ) ^ 2 < (p : ℝ) * 2 := by exact_mod_cast hlowN
      dsimp [X]
      linarith
    have hup : (p : ℝ) ≤ 4 * X := by
      have ht : (p : ℝ) < (2 * (N : ℝ)) ^ 2 := by exact_mod_cast hhi
      dsimp [X]
      nlinarith
    have ht : Real.sqrt (2 * X) ≤ (↑(following p - p) : ℝ) := by
      have hg : (2 * (N : ℝ) + 3) ≤ (↑(following p - p) : ℝ) := by exact_mod_cast hpG
      apply le_trans _ hg
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      dsimp [X]
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hmem {x : ℝ} (hl : x ≤ p) (hu : (p : ℝ) ≤ 2 * x) (hx : x ≤ 2 * X) :
        p ∈ squareRootGapStarts x := by
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hu)),
        hl, hpP, (Real.sqrt_le_sqrt hx).trans ht⟩
    by_cases h : (p : ℝ) ≤ X
    · exact mem_union_left _ (mem_union_left _ (hmem hlow (by linarith) (by linarith)))
    · by_cases h' : (p : ℝ) ≤ 2 * X
      · exact mem_union_left _ (mem_union_right _ (hmem (by linarith) h' (by linarith)))
      · exact mem_union_right _ (hmem (by linarith) (by linarith) le_rfl)
  calc
    _ ≤ (↑(∑ p ∈ longGapStarts N, (following p - p - 2)) : ℝ) := by
      exact_mod_cast missed_count_le_gap_mass hN
    _ ≤ ∑ p ∈ longGapStarts N, (↑(following p - p) : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun p _ ↦ by exact_mod_cast Nat.sub_le (following p - p) 2
    _ ≤ ∑ p ∈ D₀ ∪ D₁ ∪ D₂, (↑(following p - p) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ Nat.cast_nonneg _
    _ ≤ _ := (sum_gap_union_le (D₀ ∪ D₁) D₂).trans
      (add_le_add (sum_gap_union_le D₀ D₁) le_rfl)

/-- The square-root-scale estimate leaves at most `Oε(N^(7/50 + ε))`
empty square intervals in `[N,2N)`. -/
theorem eventually_missed_count_of_jarviniemi (h : JarviniemiLongGaps) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ((emptyIndices N).card : ℝ) ≤ C * (N : ℝ) ^ (7 / 50 + ε) := by
  let β : ℝ := 57 / 100 + ε / 2
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  obtain ⟨C, hC, hmass⟩ := h (ε / 2) (by positivity)
  change ∀ᶠ x : ℝ in atTop, squareRootGapMass x ≤ C * x ^ β at hmass
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine ⟨3 * C * (2 : ℝ) ^ β, by positivity, ?_⟩
  filter_upwards [(hlim.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually hmass,
    hlim.eventually hmass, (hlim.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually hmass,
    eventually_ge_atTop (2 : ℕ)] with N h₀ h₁ h₂ hN
  let X : ℝ := (N : ℝ) ^ 2
  have hX : 0 ≤ X := sq_nonneg _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change squareRootGapMass (X / 2) ≤ C * (X / 2) ^ β at h₀
  change squareRootGapMass X ≤ C * X ^ β at h₁
  change squareRootGapMass (2 * X) ≤ C * (2 * X) ^ β at h₂
  have h₀' := h₀.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity : 0 ≤ X / 2) (by linarith : X / 2 ≤ 2 * X) hβ) hC.le)
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hX (by linarith : X ≤ 2 * X) hβ) hC.le)
  have hbound := missed_count_le_three_gap_masses hN
  change _ ≤ squareRootGapMass (X / 2) + squareRootGapMass X + squareRootGapMass (2 * X)
    at hbound
  apply (le_of_mul_le_mul_right _ hN0)
  calc
    ((emptyIndices N).card : ℝ) * N ≤ ((emptyIndices N).card : ℝ) * (2 * N + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ 3 * C * (2 * X) ^ β := by linarith
    _ = (3 * C * (2 : ℝ) ^ β * (N : ℝ) ^ (7 / 50 + ε)) * N := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hX]
      dsimp [X]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      have he : ((2 : ℕ) : ℝ) * β = (7 / 50 + ε) + 1 := by dsimp [β]; ring
      rw [he, Real.rpow_add_one hN0.ne']
      ring

/-- With the long-gap estimate, the proportion of empty intervals in a dyadic block
eventually falls below every positive fraction. -/
theorem eventually_empty_count_lt_fraction_of_jarviniemi (h : JarviniemiLongGaps)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((emptyIndices N).card : ℝ) < δ * N := by
  obtain ⟨C, _, hC⟩ := eventually_missed_count_of_jarviniemi h
    (show (0 : ℝ) < 9 / 25 by norm_num)
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, ht.eventually (eventually_gt_atTop (C / δ)),
    eventually_ge_atTop (1 : ℕ)] with N hcount hroot hN
  change C / δ < (N : ℝ) ^ (1 / 2 : ℝ) at hroot
  rw [← Real.sqrt_eq_rpow] at hroot
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : C * Real.sqrt (N : ℝ) < (Real.sqrt N * δ) * Real.sqrt N :=
    mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).1 hroot) (Real.sqrt_pos_of_pos hN0)
  rw [mul_comm (Real.sqrt _) δ, mul_assoc, ← sq, Real.sq_sqrt hN0.le] at hlt
  apply lt_of_le_of_lt _ hlt
  simpa only [show (7 / 50 + 9 / 25 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] using hcount

end LegendreConjecture.GapPacking
