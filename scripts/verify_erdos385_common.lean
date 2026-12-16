module

public import LegendreConjecture.Erdos385Grid
public import LegendreConjecture.Erdos385MinorCount
public import LegendreConjecture.Erdos385Tables
import Mathlib.Tactic.NormNum.Prime

open LegendreConjecture.Erdos385 Finset

-- Each candidate can fail. The two failures require different endpoints.
example : commonMisses 52 5 0 {5} = {0,1,2,3} ∧ commonMisses 52 5 0 {7} = {4} ∧
    commonMisses 52 5 0 {5,7} = ∅ := by decide +kernel

example : ∃ ρ, cellMinors 52 5 0 {5,7} ρ = 1 := by
  rw [← bridge_iff_unit_minor, bridge_iff_no_common_miss]
  decide +kernel

-- Raising the margin by one leaves the endpoint 55 uncovered.
example : commonMisses 52 5 1 {5,7} = {3} := by decide +kernel

example : ∀ ρ, (2 : ℤ) ∣ cellMinors 52 5 1 {5,7} ρ := by
  intro ρ
  have h := common_power_dvd_minor 52 5 1 {5,7} ρ
  rw [show (commonMisses 52 5 1 {5,7}).card = 1 by decide +kernel, pow_one] at h
  exact h

-- The length hypothesis is sharp. A shorter prime may strike only in the interior.
example : prefixReach 9 4 0 3 = 0 ∧ suffixReach 9 4 0 3 = 0 ∧
    commonMisses 9 4 0 {3} = {0,3} := by decide +kernel

example : commonMisses 32 0 0 {2,3,5} = ∅ ∧ commonMisses 26 4 0 ∅ = range 4 := by
  decide +kernel

/-- Connect the previously known last equality to the first full square cell
of the external checker. Some of these first quotients are composite. -/
public theorem after_last_known {n : ℕ} (hlo : 267681 ≤ n) (hhi : n < 518 ^ 2) :
    n < F n := by
  have hc : Bridge {2, 3, 13, 41, 53, 79, 331, 433} 0 (518 ^ 2) 267681 := by
    refine .step (p := 2) (q := 133840) (y := 267682) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try decide +kernel
    refine .pair (p := 3) (q := 89227) (y := 267684) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    refine .step (p := 13) (q := 20591) (y := 267696) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try decide +kernel
    refine .pair (p := 41) (q := 6529) (y := 267730) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    refine .pair (p := 53) (q := 5051) (y := 267756) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    refine .pair (p := 79) (q := 3389) (y := 267810) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    refine .pair (p := 331) (q := 809) (y := 268110) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
    refine .pair (p := 433) (q := 619) (y := 268460) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.done ?_)
    all_goals norm_num
  exact hc.gain (mem_Ico.mpr ⟨hlo, hhi⟩)

example : unitBlockCount 52 5 0 {5,7} = 1 := by
  rw [unitBlockCount_eq]
  decide +kernel

example : unitBlockCount 52 5 1 {5,7} = 0 := by
  rw [unitBlockCount_eq]
  decide +kernel

-- Within one endpoint the larger prime recovers the smaller one.
example : squarePairs 7 56 0 = {5} ∧ 56 / (56 / 5) = 5 := by decide +kernel

example : blockAnchor 10 3 1 = 104 ∧ blockAnchor 10 3 6 = 120 := by decide +kernel
