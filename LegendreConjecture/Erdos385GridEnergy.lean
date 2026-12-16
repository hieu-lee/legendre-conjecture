module

public import LegendreConjecture.Erdos385Grid
public import LegendreConjecture.Erdos385Bounds
import Mathlib.Tactic.ByContra

/-! # Many independent unit minors on almost every grid cell

A thin cell has at most N / (60000 log²(4N)) distinct small prime
labels with a nearby product, where N is the integer square root of X.
The Fourier bound limits the number of such cells. Elsewhere, even after
deleting that many labels, a single product covers the entire cell.
-/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Filter Finset

/-- The same product works at every endpoint of the cell with the doubled margin. -/
theorem bridge_of_nearPrime {X a p : ℕ} (hp : p ∈ nearPrimes X a) :
    p ∈ gridBand X ∧ Bridge {p} (2 * gridStep X) (a + 2 * gridStep X) a := by
  obtain ⟨hp, hq, hpq, hp₁, hp₂, hm, hu⟩ := mem_nearPrimes.mp hp
  refine ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, hp₁, hp₂⟩,
    bridge_of_hits ?_⟩
  intro n hn
  rw [mem_Ico] at hn
  unfold gridStep at *
  exact ⟨p, mem_singleton_self p, primeHit_iff_product.mpr
    ⟨a / p, hp, hpq, by rwa [hq.minFac_eq], by omega, by omega⟩⟩

/-- The whole prime band left after adversarial deletions still gives a unit minor. -/
theorem unit_minor_after_deletions {X a : ℕ} (ha : ¬thinAnchor X a)
    (S : Finset ℕ) (hs : (S.card : ℝ) * (Real.log (4 * (X.sqrt : ℝ))) ^ 2 ≤ (X.sqrt : ℝ) / 60000) :
    ∃ ρ, cellMinors a (2 * gridStep X) (2 * gridStep X) (gridBand X \ S) ρ = 1 := by
  have hsub : ¬nearPrimes X a ⊆ S := by
    intro h
    exact ha ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card h))
      (sq_nonneg _)).trans hs)
  obtain ⟨p, hp, hS⟩ := not_subset.mp hsub
  obtain ⟨hband, hprod⟩ := bridge_of_nearPrime hp
  rw [← bridge_iff_unit_minor]
  apply bridge_of_hits
  intro n hn
  obtain ⟨q, hq, hh⟩ := hprod.hit hn
  rw [mem_singleton] at hq
  subst q
  exact ⟨p, mem_sdiff.mpr ⟨hband, hS⟩, hh⟩

open Classical in
/-- Grid starts with too few independent products to certify deletion tolerance. -/
noncomputable def thinGrid (X : ℕ) : Finset ℕ :=
  (gridStarts X).filter (thinAnchor X)

/-- Grid starts whose full matrix has no unit minor. -/
def gridDefects (X : ℕ) : Finset ℕ :=
  (gridStarts X).filter fun a => edgeSum X a < 2 * gridStep X

theorem gridDefect_iff {X a : ℕ} (ha : a ∈ gridStarts X) :
    a ∈ gridDefects X ↔
      ¬∃ ρ, cellMinors a (2 * gridStep X) (2 * gridStep X) (gridBand X) ρ = 1 := by
  rw [gridDefects, mem_filter, and_iff_right ha, ← bridge_iff_unit_minor,
    bridge_iff_no_common_miss, ← card_eq_zero, gridMisses_eq]
  omega

theorem gridDefects_subset_thinGrid (X : ℕ) : gridDefects X ⊆ thinGrid X := by
  classical
  intro a ha
  have hg := (mem_filter.mp ha).1
  refine mem_filter.mpr ⟨hg, ?_⟩
  by_contra h
  have ht := unit_minor_after_deletions h ∅ (by
    rw [card_empty, Nat.cast_zero, zero_mul]
    positivity)
  rw [sdiff_empty] at ht
  exact (gridDefect_iff hg).mp ha ht

theorem thinGrid_bound_of_energy (he : gridProfile.PrimeProductEnergyBound 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((thinGrid X).card : ℝ) ≤ C * (1 + Real.log X)^3 := by
  classical
  obtain ⟨C, hC, hb⟩ := thinAnchorBudget_of_primeProductEnergy he
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (100 ^ 2 : ℕ)] with X hX hs
  have hN : 100 ≤ X.sqrt := Nat.le_sqrt'.mpr hs
  have hm {a} (ha : a ∈ thinGrid X) : a ∈ gridStarts X := (mem_filter.mp ha).1
  apply hX (thinGrid X) (fun _ ha => (mem_filter.mp (hm ha)).1)
    (fun _ ha => (mem_filter.mp ha).2)
  intro a ha b hb hab
  have ht := gridStarts_separated (hm ha) (hm hb) hab
  unfold gridStep at ht
  omega

theorem thinGrid_bound_of_rh (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((thinGrid X).card : ℝ) ≤ C * (1 + Real.log X)^3 :=
  thinGrid_bound_of_energy (gridProfile.energy_of_rh rh)

theorem gridDefects_bound_of_rh (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((gridDefects X).card : ℝ) ≤ C * (1 + Real.log X)^3 := by
  obtain ⟨C, hC, hb⟩ := thinGrid_bound_of_rh rh
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with X hX
  exact (Nat.cast_le.mpr (card_le_card (gridDefects_subset_thinGrid X))).trans hX

end LegendreConjecture.Erdos385
