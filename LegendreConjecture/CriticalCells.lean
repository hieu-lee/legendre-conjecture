module

public import LegendreConjecture.CriticalSlope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact summability criterion in ordinary square intervals

The variation in a cell counts deletions and doublings without cancellation.
For a prescribed collection of cells the criterion is exact, even when the
placement of the compensating factors is left free.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Filter Finset
open scoped Topology

def variation (w : ℕ → ℕ) (n : ℕ) :=
  ∑ p ∈ primesBetweenSquares n, |sign w p| * (Real.log n / n)

def density (n : ℕ) := (primesBetweenSquares n).card * (Real.log n / n)

theorem density_nonneg (n : ℕ) : 0 ≤ density n :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))

theorem variation_nonneg (w : ℕ → ℕ) (n : ℕ) : 0 ≤ variation w n :=
  sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
    (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))

theorem cell_root {p n : ℕ} (hp : p ∈ primesBetweenSquares n) : p.sqrt = n :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (mem_primesBetweenSquares.mp hp).1.2))
    (Nat.le_sqrt'.mpr (mem_primesBetweenSquares.mp hp).1.1.le)

private theorem in_cell {w : ℕ → ℕ} (hs : ∀ p, w p ≠ 1 → p.Prime ∧ 16 ≤ p)
    {n p : ℕ}
    (hp : p ∈ primesBetweenSquares n) :
    |sign w p| * (Real.log n / n) ≤ slope w p ∧
    slope w p ≤ 4 * (|sign w p| * (Real.log n / n)) := by
  by_cases e : w p = 1
  · simp [e, sign, slope, fee]
  obtain ⟨⟨hl, hu⟩, hpr⟩ := mem_primesBetweenSquares.mp hp
  have hh := (hs _ e).2
  have hn : 2 ≤ n := by nlinarith
  have hnl : 0 < n := by omega
  have hp' : p ≤ (2 * n) ^ 2 := hu.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hsize := (size_anti (by positivity) hl.le).trans (exp_square n hnl).le
  have hsize' := (exp_square (2 * n) (by positivity)).symm.le.trans (size_anti hpr.pos hp')
  rw [Nat.cast_mul, Nat.cast_ofNat] at hsize'
  have lg := Real.log_le_log (show 0 < ((n ^ 2 : ℕ) : ℝ) by positivity)
    (Nat.cast_le.mpr hl.le)
  have lg' := Real.log_le_log (show 0 < (p : ℝ) by exact_mod_cast hpr.pos)
    (Nat.cast_le.mpr hp')
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at lg
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by positivity)] at lg'
  have hupp : Real.log p ≤ 4 * Real.log n := by
    linarith only [lg', Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ n by exact_mod_cast hn)]
  rw [slope, fee, mul_assoc, mul_left_comm 4]
  have hnon := Real.log_natCast_nonneg n
  constructor
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (le_of_eq (by ring : Real.log n / n = 1 / (2 * (n:ℝ)) * (2 * Real.log n))).trans
      (mul_le_mul hsize' lg (by positivity) (size_pos _).le)
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (mul_le_mul hsize hupp (Real.log_natCast_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))

private theorem sum_cells (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ S, ∑ p ∈ primesBetweenSquares n, f p =
      ∑ p ∈ S.biUnion primesBetweenSquares, f p := by
  symm
  apply sum_biUnion
  intro i _ j _ hij
  exact disjoint_left.mpr fun r hi hj ↦ hij ((cell_root hi).symm.trans (cell_root hj))

variable {w : ℕ → ℕ}

theorem cell_iff_of_support (hs : ∀ p, w p ≠ 1 → p.Prime ∧ 16 ≤ p) :
    Summable (slope w) ↔ Summable (variation w) := by
  constructor
  · intro h
    refine summable_of_sum_le (c := ∑' p, slope w p) (fun n ↦ variation_nonneg _ _) ?_
    intro S
    calc
      _ ≤ ∑ n ∈ S, ∑ p ∈ primesBetweenSquares n, slope w p :=
        sum_le_sum fun _ _ ↦ sum_le_sum fun _ hp ↦ (in_cell hs hp).1
      _ ≤ _ := by rw [sum_cells]; exact h.sum_le_tsum _ fun _ _ ↦ slope_nonneg _ _
  · intro h
    refine summable_of_sum_le (c := 4 * ∑' n, variation w n) (fun p ↦ slope_nonneg _ _) ?_
    intro S
    let T := S.image Nat.sqrt
    let U := S.filter (fun p ↦ w p ≠ 1)
    have eq : ∑ p ∈ U, slope w p = ∑ p ∈ S, slope w p :=
      sum_filter_of_ne fun p _ he he' ↦ he (by simp [slope, fee, sign, he'])
    have sub : U ⊆ T.biUnion primesBetweenSquares := by
      intro p hp
      obtain ⟨hmem, hn⟩ := mem_filter.mp hp
      have hpr := (hs p hn).1
      refine mem_biUnion.mpr ⟨p.sqrt, mem_image_of_mem _ hmem, mem_primesBetweenSquares.mpr
        ⟨⟨lt_of_le_of_ne (Nat.sqrt_le' _) ?_, Nat.lt_succ_sqrt' p⟩, hpr⟩⟩
      intro he
      exact Nat.Prime.not_prime_pow (by decide : 1 < 2) (he.symm ▸ hpr)
    rw [← eq]
    calc
      _ ≤ ∑ p ∈ T.biUnion primesBetweenSquares, slope w p :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ slope_nonneg _ _)
      _ ≤ 4 * ∑ n ∈ T, variation w n := by
        rw [← sum_cells, mul_sum]
        apply sum_le_sum
        intro n _
        rw [variation, mul_sum]
        exact sum_le_sum fun _ hp ↦ (in_cell hs hp).2
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (h.sum_le_tsum T (fun _ _ ↦ variation_nonneg _ _)) (by norm_num)

theorem Thin.cell_iff (hw : Thin w) :
    Summable (slope w) ↔ Summable (variation w) :=
  cell_iff_of_support hw.primes

theorem erased {n : ℕ} (he : ∀ p ∈ primesBetweenSquares n, w p = 0) :
    variation w n = density n := by
  unfold variation density
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun p hp ↦ by simp [sign, he p hp]

theorem gaps.diverges (h : gaps w) : ¬ Summable (variation w) := by
  classical
  intro hs
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  obtain ⟨N, b, hl, hb, hu, hc, he⟩ := h (M + 1) (Nat.succ_pos _)
  obtain ⟨n, hn⟩ := card_pos.mp (show 0 <
    ((roots (M + 1) b).filter (fertile N)).card by unfold crowded at hc; omega)
  obtain ⟨hr, hfert⟩ := mem_filter.mp hn
  obtain ⟨hn1, hn2⟩ := mem_Ico.mp hr
  have hnN := hb.trans hn1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnup : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn2.le.trans hu
  have hh := hM n (by omega)
  have eq : variation w n = density n :=
    erased (fun p hp ↦ he p (mem_biUnion.mpr ⟨n, hr, hp⟩))
  rw [eq, density, ← mul_div_assoc, div_lt_iff₀ hn'] at hh
  have lg := Real.log_le_log (show 0 < (N : ℝ) by exact_mod_cast (show 0 < N by omega))
    (Nat.cast_le.mpr hnN)
  unfold fertile at hfert
  linarith only [hfert, hh, hnup, mul_le_mul_of_nonneg_left lg
    (Nat.cast_nonneg (α := ℝ) (primesBetweenSquares n).card)]

/-- Thus the obstruction already occurs for just one untwisted, real-part increment. -/
theorem forced_rise (hw : Thin w) (hg : gaps w) (C : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Recurs w h (C * h) :=
  hw.blowup (mt hw.cell_iff.mp hg.diverges) C

end LegendreConjecture.Critical
