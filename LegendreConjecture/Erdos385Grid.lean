module

public import LegendreConjecture.Erdos385Bridge

/-! # Coercive height test on a common grid

At scale X let r = floor(sqrt(X)/10). Each grid point controls the next
two blocks of length r. A failure in the second block forces every nonzero
projected determinant at the doubled margin to have magnitude at least
2^(r+1). The comparison uses only primes between 0.6 and 0.7 times sqrt(X).
-/

@[expose] public section

open Finset Filter

namespace LegendreConjecture.Erdos385

def gridStep (X : ℕ) : ℕ := X.sqrt / 10

def gridBand (X : ℕ) : Finset ℕ :=
  X.sqrt.primesLE.filter fun p => 3 * X.sqrt < 5 * p ∧ 10 * p < 7 * X.sqrt

def gridStarts (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter fun a => gridStep X ∣ a - X

def innerStarts (X : ℕ) : Finset ℕ :=
  (gridStarts X).filter fun a => a + gridStep X ≤ 2 * X

/-- The amount reached inwards from the two ends, counted with overlap. -/
def edgeSum (X a : ℕ) : ℕ :=
  let L := 2 * gridStep X
  (gridBand X).sup (prefixReach a L L) + (gridBand X).sup (suffixReach a L L)

private theorem band_long {X p : ℕ} (hp : p ∈ gridBand X) :
    2 * gridStep X + 2 * gridStep X ≤ p := by
  have := (mem_filter.mp hp).2.1
  unfold gridStep
  omega

theorem gridMisses_eq (X a : ℕ) :
    (commonMisses a (2 * gridStep X) (2 * gridStep X) (gridBand X)).card =
      2 * gridStep X - edgeSum X a := by
  rw [commonMisses_eq (fun _ hp => band_long hp), Nat.card_Ico, Nat.sub_sub]
  unfold edgeSum
  dsimp only
  omega

/-- A price test of the whole cell needs only the endpoint quotients. -/
theorem grid_minor_test (X a : ℕ) :
    (∃ ρ, (cellMinors a (2 * gridStep X) (2 * gridStep X) (gridBand X) ρ).natAbs ≠ 0 ∧
      (cellMinors a (2 * gridStep X) (2 * gridStep X) (gridBand X) ρ).natAbs ≤
        2 ^ gridStep X) ↔ gridStep X ≤ edgeSum X a := by
  let r := gridStep X
  constructor
  · rintro ⟨ρ, hz, hsmall⟩
    have hd := common_power_dvd_minor a (2*r) (2*r) (gridBand X) ρ
    have hh := (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Int.natAbs_dvd_natAbs.mpr hd)).trans hsmall
    unfold r at hh
    rw [gridMisses_eq, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl] at hh
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
    omega
  · intro h
    obtain ⟨ρ, hρ⟩ := exists_minimal_minor a (2 * gridStep X) (2 * gridStep X) (gridBand X)
    rw [gridMisses_eq] at hρ
    refine ⟨ρ, ?_⟩
    rw [hρ, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl]
    exact ⟨pow_ne_zero _ (by decide), Nat.pow_le_pow_right (by decide) (by omega)⟩

/-- Half a cell of coverage at the doubled margin excludes any actual
failure in the second half at the original margin. -/
theorem gain_of_grid {X a n : ℕ} (hedge : gridStep X ≤ edgeSum X a)
    (hn : a + gridStep X ≤ n) (hi : n < a + 2 * gridStep X) :
    n + gridStep X < F n := by
  by_contra! he
  have ht := commonMisses_lower hn hi he (gridBand X)
  rw [← two_mul, gridMisses_eq] at ht
  omega

theorem gridStarts_separated {X a b : ℕ} (ha : a ∈ gridStarts X) (hb : b ∈ gridStarts X)
    (hab : a < b) : a + gridStep X ≤ b := by
  obtain ⟨ha, hd⟩ := mem_filter.mp ha
  obtain ⟨hb, hd'⟩ := mem_filter.mp hb
  have h := Nat.le_of_dvd (show 0 < b - X - (a - X) by
    rw [mem_Icc] at ha hb
    omega) (Nat.dvd_sub hd' hd)
  rw [mem_Icc] at ha hb
  omega

theorem exists_gridStart {X n : ℕ} (hr : 0 < gridStep X) (hn : X + gridStep X ≤ n)
    (hn' : n ≤ 2 * X) :
    ∃ a ∈ gridStarts X, a + gridStep X ≤ n ∧ n < a + 2 * gridStep X := by
  let r := gridStep X
  let y := n - X - r
  have hq := Nat.div_add_mod y r
  have ht := Nat.mod_lt y (show 0 < r from hr)
  change X + r ≤ n at hn
  have hy : y + X + r = n := by unfold y; omega
  refine ⟨X + r * (y / r), mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
  · rw [Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  · change X + r * (y / r) + r ≤ n ∧ n < X + r * (y / r) + 2 * r
    omega

/-- Transfer any monotone inner-cell margin to individual endpoints. -/
theorem eventually_gain_of_inner_cells (f : ℕ → ℕ) (hf : Monotone f)
    (h : ∀ᶠ X : ℕ in atTop, ∀ a ∈ innerStarts X, ∀ n : ℕ,
      a + gridStep X ≤ n → n < a + 2 * gridStep X → n + f X.sqrt < F n) :
    ∀ᶠ n : ℕ in atTop, n + f (n.sqrt - 1) < F n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (max (2*N) (12^2))] with n hn
  let t := n.sqrt
  let X := n - t
  have ht : 12 ≤ t := Nat.le_sqrt'.mpr (by omega)
  have ht' : t * t ≤ n := Nat.sqrt_le n
  have h2 : 2 * t ≤ n := (Nat.mul_le_mul_right t (by omega : 2 ≤ t)).trans ht'
  have hl : t - 1 ≤ X.sqrt := by
    apply Nat.le_sqrt.mpr
    unfold X
    rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
    omega
  have hu : X.sqrt ≤ t := Nat.sqrt_le_sqrt (Nat.sub_le n t)
  have hX : N ≤ X := by unfold X; omega
  have hr : 0 < gridStep X := by unfold gridStep; omega
  have hg : X + gridStep X ≤ n := by
    unfold gridStep
    have : X + t = n := Nat.sub_add_cancel (by omega)
    omega
  obtain ⟨a, ha, h₁, h₂⟩ := exists_gridStart hr hg (by unfold X; omega)
  have haI : a ∈ innerStarts X := mem_filter.mpr ⟨ha, by unfold X at *; omega⟩
  exact (Nat.add_le_add_left (hf hl) n).trans_lt (hN X hX a haI n h₁ h₂)

/-- If the coarse cost threshold holds eventually, the gain has
square-root order uniformly in the endpoint. -/
theorem eventually_gain_of_grid
    (h : ∀ᶠ X : ℕ in atTop, ∀ a ∈ gridStarts X, gridStep X ≤ edgeSum X a) :
    ∀ᶠ n : ℕ in atTop, n + (n.sqrt - 1) / 10 < F n := by
  apply eventually_gain_of_inner_cells (fun t => t / 10) (fun _ _ h => by dsimp; omega)
  filter_upwards [h] with X hX a ha n hlo hhi
  exact gain_of_grid (hX a (mem_filter.mp ha).1) hlo hhi

theorem overshootDiverges_of_grid
    (h : ∀ᶠ X : ℕ in atTop, ∀ a ∈ gridStarts X, gridStep X ≤ edgeSum X a) :
    OvershootDiverges := by
  rw [overshootDiverges_iff]
  intro m
  filter_upwards [eventually_gain_of_grid h, eventually_ge_atTop ((10*m+1)^2)] with n hn hm
  have := Nat.le_sqrt'.mpr hm
  omega

end LegendreConjecture.Erdos385
