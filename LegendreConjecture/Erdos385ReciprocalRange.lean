module

public import LegendreConjecture.Erdos385DivisorBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous parameters for all the divisor blocks of a prime sum -/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Reciprocal

/-- Sufficient inequalities for the whole dyadic range N ≤ n < 2N.
Here W is the auxiliary cutoff in Vaughan's identity, H the number of
outer shifts, and J the number of inner shifts. -/
structure Parameters (N W H J : ℕ) (x : ℝ) : Prop where
  posH : 0 < H
  posJ : 0 < J
  shifts : 2 * H ≤ W
  short : W < N
  width : (W : ℝ) ^ 2 ≤ √(N : ℝ)
  inner : 32 * (J : ℝ) ^ 2 ≤ √(N : ℝ)
  least : 32 * N * √(N : ℝ) * (J : ℝ) ^ 2 ≤ x
  upperI : 512 * x * J * (W : ℝ) ^ 4 ≤ (N : ℝ) ^ 3
  upperII : 256 * x * H * J ≤ (N : ℝ) ^ 2 * √(N : ℝ)

namespace Parameters

variable {N W H J M K : ℕ} {x : ℝ} (h : Parameters N W H J x)
include h

theorem posN : 0 < N := Nat.zero_lt_of_lt h.short

theorem posW : 0 < W := by have := h.posH; have := h.shifts; omega

theorem posX : 0 < x := by
  have := h.posN
  have := h.posJ
  exact lt_of_lt_of_le (by positivity) h.least

private theorem common (h₁ : N < 4 * (M * K)) (h₂ : M * K < 2 * N)
    (hs : (K : ℝ) ≤ 2 * √(N : ℝ)) (h₃ : K ≤ M) :
    8 * (J : ℝ) ^ 2 ≤ M ∧ 8 * M * (K : ℝ) ^ 2 * (J : ℝ) ^ 2 ≤ x := by
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have h₁' : (N : ℝ) ≤ 4 * (M * (K : ℝ)) := by exact_mod_cast h₁.le
  have h₂' : (M : ℝ) * K ≤ 2 * N := by exact_mod_cast h₂.le
  constructor
  · have hkm : √(N : ℝ) ≤ 2 * M := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [hsq]
      nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₃) (Nat.cast_nonneg (α := ℝ) M)]
    linarith [h.inner]
  · refine le_trans ?_ h.least
    calc
      _ = 8 * ((M : ℝ) * K) * K * J^2 := by ring
      _ ≤ 8 * (2 * (N : ℝ)) * (2 * √(N : ℝ)) * J^2 := by gcongr
      _ = _ := by ring

theorem long_block (h₁ : N < 4 * (M * K)) (h₂ : M * K < 2 * N)
    (hK : K ≤ M) (hW : W < 2 * K) :
    H ≤ K ∧ 8 * (J : ℝ) ^ 2 ≤ M ∧ 8 * M * (K : ℝ) ^ 2 * (J : ℝ) ^ 2 ≤ x ∧
      8 * x * H * J ≤ (M : ℝ) ^ 3 * (K : ℝ) ^ 2 := by
  have hs : (K : ℝ) ≤ 2 * √(N : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hk : K ^ 2 ≤ 2 * N := (by rw [pow_two]; exact
      (Nat.mul_le_mul_right K hK).trans h₂.le)
    have hk' : (K : ℝ) ^ 2 ≤ 2 * N := by exact_mod_cast hk
    linarith
  have hc := h.common h₁ h₂ hs hK
  refine ⟨by have := h.shifts; omega, hc.1, hc.2, ?_⟩
  have h₁' : (N : ℝ) ≤ 4 * (M * (K : ℝ)) := by exact_mod_cast h₁.le
  have hr : √(N : ℝ) ≤ 2 * M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) (Nat.cast_nonneg (α := ℝ) M)]
  have hu := h.upperII.trans (show (N : ℝ) ^ 2 * √(N : ℝ) ≤
      (4 * (M * (K : ℝ))) ^ 2 * (2 * M) by gcongr)
  linarith

theorem short_block (h₁ : N < 4 * (M * K)) (h₂ : M * K < 2 * N)
    (hK : K ≤ W ^ 2) {k : ℕ} (hk : k ∈ block K) :
    8 * (J : ℝ) ^ 2 ≤ M ∧ 2 * M * (J : ℝ) ^ 2 ≤ x / k ∧
      8 * (x / k) * J ≤ (M : ℝ) ^ 3 := by
  have hs := (Nat.cast_le.mpr hK : (K : ℝ) ≤ ↑(W ^ 2)).trans
    (by push_cast; exact h.width)
  have h₁' : (N : ℝ) ≤ 4 * (M * (K : ℝ)) := by exact_mod_cast h₁.le
  have h₂' : (M : ℝ) * K ≤ 2 * N := by exact_mod_cast h₂.le
  have h₃ : √(N : ℝ) ≤ 4 * M := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.posN))
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) M)]
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
  have hkp : 0 < k := by omega
  have hku : (k : ℝ) ≤ 2 * K := by exact_mod_cast hu.le
  refine ⟨by linarith [h.inner], ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have hsN : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast h.posN)
    refine le_trans ?_ h.least
    calc
      _ ≤ 2 * (M : ℝ) * J^2 * (2 * K) := by gcongr
      _ = 4 * ((M : ℝ) * K) * J^2 := by ring
      _ ≤ 4 * (2 * (N : ℝ)) * J^2 := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsN (by positivity : 0 ≤ (N : ℝ) * J^2)]
  · rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hKp : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have ht : (K : ℝ) ^ 2 ≤ (W : ℝ) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK) _
    have hu' := (show 512 * x * J * (K : ℝ) ^ 2 ≤ 512 * x * J * (W : ℝ) ^ 4 by
      have := h.posX
      gcongr).trans (h.upperI.trans (pow_le_pow_left₀ (by positivity) h₁' 3))
    apply le_of_mul_le_mul_right _ (show 0 < (K : ℝ) ^ 2 by positivity)
    have hkl : (K : ℝ) ≤ k := by exact_mod_cast hl
    linarith only [hu', mul_le_mul_of_nonneg_left hkl (by positivity : 0 ≤ (M : ℝ) ^ 3 * K^2)]

end Parameters
end LegendreConjecture.Erdos385.Reciprocal
