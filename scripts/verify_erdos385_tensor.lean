module

public import LegendreConjecture.Erdos385CyclePrices
import LegendreConjecture.Erdos385Shift
import LegendreConjecture.Erdos385TensorCutoff
import Mathlib.Tactic.NormNum.Prime

open LegendreConjecture.Erdos385

-- The two endpoints with identical separate diagonal losses have different ranks.
public theorem example_tensorCount_pair : tensorCount 65 2 = 0 ∧ tensorCount 67 2 = 1 := by
  rw [tensorCount_eq, tensorCount_eq]
  decide +kernel

example (K : Type) [Field K] :
    (labelledIncidence K (obstructionRecord 65 2)).rank = 9 ∧
    (labelledIncidence K (obstructionRecord 67 2)).rank = 8 := by
  have h₁ := obstruction_rank_add_count K 65 2
  have h₂ := obstruction_rank_add_count K 67 2
  rw [example_tensorCount_pair.1] at h₁
  rw [example_tensorCount_pair.2] at h₂
  have h65 : (65 - 1 : ℕ).sqrt = 8 := by decide +kernel
  have h67 : (67 - 1 : ℕ).sqrt = 8 := by decide +kernel
  omega

-- Two successful primes at the same endpoint. The count is not a Boolean.
example : tensorCount 207 2 = 2 := by
  rw [tensorCount_eq]
  decide +kernel

-- The endpoint itself, a square just below it, and equality at the margin.
example : tensorProjection 5 (2 ^ 2) (quotientTensor 25 0 5) = 0 ∧
    tensorProjection 5 (2 ^ 2) (quotientTensor 26 3 5) = 1 ∧
    tensorProjection 5 (2 ^ 2) (quotientTensor 26 4 5) = 0 := by
  have h25 (h : ℕ) := tensorProjection_cube (h := h) (n := 25) (p := 5) (B := 2)
    (by decide) (by decide) (by decide) (by decide)
  have h26 (h : ℕ) := tensorProjection_cube (h := h) (n := 26) (p := 5) (B := 2)
    (by decide) (by decide) (by decide) (by decide)
  rw [h25 0, h26 3, h26 4]
  decide +kernel

-- A shifted prime can fail to settle the full window.
example : FirstMissingPrime (179 + 1) 7 ∧ (179 + 1 - 7).Prime ∧ 179 + 2 < F 179 := by
  refine ⟨⟨by decide, by decide, ?_⟩, by norm_num, ?_⟩
  · intro r hr
    exact (show ∀ i ∈ Finset.range 7, i.Prime → i ∣ 179 + 1 by decide +kernel)
      r (Finset.mem_range.mpr hr)
  · exact gain_of_semiprime (p := 13) (q := 13) (by norm_num) (by norm_num) le_rfl
      (by decide) (by decide)

example (x : ℕ) (hx : 16 ≤ x) :
    ∃ p r s t u : ℕ, p.Prime ∧
      (∀ a ≤ x ^ 2, ∀ b ≤ x ^ 2,
        cubeDifference r s t u (fun q => quotientTensor (p * q + 1) 0 p a b) = 0) ∧
      cubeDifference r s t u (fun q => if p ≤ q.minFac then 1 else 0) = 1 := by
  obtain ⟨p, r, s, t, u, hp, _, _, _, hT, hw⟩ := quotientTensor_cutoff_collision x hx
  exact ⟨p, r, s, t, u, hp, hT, hw⟩

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

-- One pair of prices separates the two windows even though their individual
-- prime losses match. Test the empty search at zero with the same prices.
example :
    ∃ (G : ColdPrice ℚ) (u : AbsoluteValue ℚ ℝ) (P : PlanePrice u) (a b : Plane),
      dist a b = 1 ∧ u 2 = 1 / 2 ∧
      expBot (integerPrice G.toPrice a b (pathStack cycleStep (cycleSteps 65 2))) = 3 ∧
      expBot (integerPrice G.toPrice a b (pathStack cycleStep (cycleSteps 67 2))) = 3 ∧
      expBot (integerPrice P a b (pathStack cycleStep (cycleSteps 65 2))) = 5 / 2 ∧
      expBot (integerPrice P a b (pathStack cycleStep (cycleSteps 67 2))) = 3 ∧
      expBot (integerPrice P a b (pathStack cycleStep (cycleSteps 0 0))) = 5 / 2 := by
  obtain ⟨G, u, P, a, b, hd, hu, he⟩ := exists_cycle_prices
  refine ⟨G, u, P, a, b, hd, hu, (he 65 2).1, (he 67 2).1, ?_⟩
  rw [(he 65 2).2, (he 67 2).2, (he 0 0).2]
  have h₁ : F 65 = 66 := by decide +kernel
  have h₂ : F 67 = 70 := by decide +kernel
  have h₀ : F 0 = 0 := by decide +kernel
  norm_num [h₁, h₂, h₀]
