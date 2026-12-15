module

public import LegendreConjecture.ZeroTail
public import LegendreConjecture.ZeroBands
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import all LegendreConjecture.CosineSummability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fourier decay and the weighted mass of nonreal zeta zeros for Erdős 385. -/

public section

namespace LegendreConjecture.Erdos385

open Finset LegendreConjecture.OneSidedZeros
open scoped ComplexConjugate FourierTransform SchwartzMap

/-- Fourier decay of order three, with a bound that also holds at frequency zero. -/
theorem exists_fourier_decay_three (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖𝓕 (f : ℝ → ℂ) t‖ ≤ C / (1 + |t|)^3 := by
  let g : 𝓢(ℝ, ℂ) := 𝓕 f
  let B := SchwartzMap.seminorm ℝ 0 0 g
  let D := SchwartzMap.seminorm ℝ 3 0 g
  have hB : 0 ≤ B := apply_nonneg _ _
  have hD : 0 ≤ D := apply_nonneg _ _
  refine ⟨8 * (B + D + 1), by linarith, ?_⟩
  intro t
  rw [← SchwartzMap.fourier_coe]
  apply (le_div_iff₀ (by positivity)).mpr
  have h₀ : ‖g t‖ ≤ B := SchwartzMap.norm_le_seminorm ℝ g t
  have h₃ : |t|^3 * ‖g t‖ ≤ D := by
    simpa only [Real.norm_eq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℝ g 3 t
  by_cases ht : |t| ≤ 1
  · calc
      _ ≤ B * 2^3 := mul_le_mul h₀ (pow_le_pow_left₀ (by positivity) (by linarith) 3)
        (by positivity) hB
      _ ≤ _ := by linarith
  · calc
      _ ≤ ‖g t‖ * (2 * |t|)^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) 3) (norm_nonneg _)
      _ = 8 * (|t|^3 * ‖g t‖) := by ring
      _ ≤ _ := by linarith

/-- The inverse-cube weight centered at any real ordinate has logarithmic mass
over all nonreal zeta zeros, with multiplicities. -/
theorem zeta_nonreal_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∀ S : Finset ℂ,
      (∀ z ∈ S, riemannZeta z = 0 ∧ z.im ≠ 0) →
      (∑ z ∈ S, zeroMass z / (1 + |z.im - t|)^3) ≤ C * Real.log (|t| + 10) := by
  classical
  obtain ⟨C, hC, htail⟩ := zeta_tail_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro t S hS
  let w (z : ℂ) := zeroMass z / (1 + |z.im - t|)^3
  let P := S.filter (fun z ↦ 0 < z.im)
  let Q := S.filter (fun z ↦ ¬ 0 < z.im)
  have hpos : (∑ z ∈ P, w z) ≤ C * Real.log (|t| + 10) := by
    refine (sum_le_sum (fun z hz ↦ ?_)).trans (htail |t| (abs_nonneg _) P ?_)
    · apply div_le_div_of_nonneg_left (zeroMass_nonneg _) (by positivity)
      apply pow_le_pow_left₀ (by positivity) (add_le_add_right ?_ 1) 3
      simpa only [abs_of_pos (mem_filter.mp hz).2] using abs_abs_sub_abs_le_abs_sub z.im t
    · intro z hz
      exact ⟨(hS z (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
  have hneg : (∑ z ∈ Q, w z) ≤ C * Real.log (|t| + 10) := by
    let reflect : ℂ → ℂ := conj
    let U := Q.image reflect
    have hU (z : ℂ) (hz : z ∈ U) : riemannZeta z = 0 ∧ 0 < z.im := by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      obtain ⟨haS, ha⟩ := mem_filter.mp ha
      obtain ⟨hzero, hne⟩ := hS a haS
      exact ⟨by simp [reflect, riemannZeta_conj, hzero], by
        simpa [reflect] using (show a.im < 0 from lt_of_le_of_ne (le_of_not_gt ha) hne)⟩
    let v (z : ℂ) := zeroMass z / (1 + |z.im - (|t|)|)^3
    calc
      _ ≤ ∑ z ∈ Q, v (reflect z) := by
        apply sum_le_sum
        intro z hz
        have hu := hU (reflect z) (mem_image_of_mem reflect hz)
        have hm := ExactCosineCriterion.zeta_order_conj hu.1 hu.2
        change zeroMass (conj (conj z)) = zeroMass (conj z) at hm
        simp only [Complex.conj_conj] at hm
        simp only [w, v, reflect, ← hm]
        apply div_le_div_of_nonneg_left (zeroMass_nonneg _) (by positivity)
        apply pow_le_pow_left₀ (by positivity) (add_le_add_right ?_ 1) 3
        have hz' : z.im < 0 := lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hz).2)
          (hS z (mem_filter.mp hz).1).2
        simpa only [Complex.conj_im, abs_of_neg hz'] using abs_abs_sub_abs_le_abs_sub z.im t
      _ = ∑ z ∈ U, v z := by
        symm
        apply sum_image
        intro a _ b _ hab
        simpa [reflect] using congrArg (conj : ℂ → ℂ) hab
      _ ≤ _ := htail |t| (abs_nonneg _) U hU
  change (∑ z ∈ S, w z) ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun z ↦ 0 < z.im) w]
  change (∑ z ∈ P, w z) + (∑ z ∈ Q, w z) ≤ _
  linarith

end LegendreConjecture.Erdos385
