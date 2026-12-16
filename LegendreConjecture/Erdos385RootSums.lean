module

public import LegendreConjecture.Erdos385FourthMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bilinear sums with the square-root phase from the strip -/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Reciprocal

open Finset

private def node (D i : ℕ) : ℝ := -√((D : ℝ) / i) / 2

private theorem node_bounds {D i : ℕ} (hD : 0 < D) (hi : D ≤ i) :
    -(1 : ℝ) / 2 ≤ node D i ∧ node D i ≤ 0 := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hD.trans_le hi
  have hx : √((D : ℝ) / i) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one hi').mpr (by exact_mod_cast hi))
  unfold node
  constructor <;> linarith [Real.sqrt_nonneg ((D : ℝ) / i)]

private theorem node_gap {D i k : ℕ} (hD : 0 < D) (hi : i ∈ Icc D (4 * D))
    (hk : k ∈ Icc D (4 * D)) (hik : i < k) :
    1 ≤ (64 * D : ℝ) * (node D k - node D i) := by
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hp : (0 : ℝ) < i := by exact_mod_cast hD.trans_le hi₁
  have hq : (0 : ℝ) < k := by exact_mod_cast hD.trans_le hk₁
  have h₁ : 1 ≤ (16 * D : ℝ) * ((D : ℝ) / i - D / k) := by
    have hk' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
    have hm : (i : ℝ) * k ≤ 4 * D * (4 * D : ℝ) :=
      mul_le_mul (by exact_mod_cast hi₂) (by exact_mod_cast hk₂) hq.le (by positivity)
    field_simp
    nlinarith only [hm, mul_le_mul_of_nonneg_left hk' (sq_nonneg (D : ℝ))]
  have hu := node_bounds hD hi₁
  have hv := node_bounds hD hk₁
  have hle : node D i ≤ node D k := by
    unfold node
    gcongr
  unfold node at *
  have ha := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ D / i)
  have hb := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ D / k)
  refine h₁.trans ?_
  rw [show (64 : ℝ) * D = 16 * D * 4 by ring, mul_assoc (16 * (D : ℝ)) 4]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ 2 - √((D : ℝ) / i) - √((D : ℝ) / k) by linarith)]

private theorem node_spacing {D i k : ℕ} (hD : 0 < D) (hi : i ∈ Icc D (4 * D))
    (hk : k ∈ Icc D (4 * D)) (hik : i ≠ k) (j : ℤ) :
    1 ≤ ((64 * D : ℕ) : ℝ) * |node D i - node D k - j| := by
  push_cast
  by_cases hj : j = 0
  · rw [hj, Int.cast_zero, sub_zero]
    rcases hik.lt_or_gt with hik | hki
    · rw [abs_sub_comm]
      exact (node_gap hD hi hk hik).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
    · exact (node_gap hD hk hi hki).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hx := node_bounds hD (mem_Icc.mp hi).1
  have hy := node_bounds hD (mem_Icc.mp hk).1
  have habs : 1 / 2 ≤ |node D i - node D k - j| := by
    have hj' : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    rcases le_abs.mp hj' with h | h
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl (by linarith))
  exact le_trans (by linarith [show (1 : ℝ) ≤ D by exact_mod_cast hD] :
    (1 : ℝ) ≤ 64 * D * (1 / 2 : ℝ)) (mul_le_mul_of_nonneg_left habs (by positivity))

def rootFreq (a : ℝ) (D l : ℕ) : ℝ := 4 * √(a / D) * √l

private theorem node_phase {a : ℝ} {D : ℕ} (ha : 0 ≤ a) (hD : 0 < D) (i l : ℕ) :
    node D i * rootFreq a D l = -2 * √(a * l / i) := by
  have he : √((D : ℝ) / i) * √(a / D) * √l = √(a * l / i) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    have : (D : ℝ) ≠ 0 := by positivity
    field_simp
  rw [node, rootFreq, ← he]
  ring

theorem root_fourth {a B : ℝ} {D R : ℕ} {S L : Finset ℕ} {b : ℕ → ℂ}
    (ha : 0 < a) (hD : 0 < D)
    (hS : S ⊆ Icc D (4 * D)) (hL : L ⊆ Icc R (4 * R))
    (hb : ∀ l ∈ L, ‖b l‖ ≤ B) :
    (∑ i ∈ S, ‖∑ l ∈ L, b l * wave (-2 * √(a * l / i))‖ ^ 4) ≤
      (1 + 2 * Real.pi)^2 * (B^4 * nearCount (L ×ˢ L) (pairFreq (rootFreq a D)) *
        (↑(⌊16 * √(a / D) * √R⌋₊ + 1 : ℕ) +
          ((64 * D : ℕ) : ℝ) * (1 + Real.log (64 * D : ℕ)))) := by
  let J := ⌊16 * √(a / D) * √R⌋₊ + 1
  have hw (l) (hl : l ∈ L) : 0 ≤ rootFreq a D l ∧ 2 * rootFreq a D l < J := by
    have hl' : (l : ℝ) ≤ 4 * R := by exact_mod_cast (mem_Icc.mp (hL hl)).2
    have he : √(l : ℝ) ≤ 2 * √R := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact ⟨by positivity, by linarith⟩
    refine ⟨by unfold rootFreq; positivity, ?_⟩
    dsimp [J, rootFreq]
    rw [Nat.cast_add, Nat.cast_one]
    refine lt_of_le_of_lt ?_ (Nat.lt_floor_add_one _)
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ √(a / D))]
  have hy (i) (hi : i ∈ S) : |node D i| ≤ 1 := by
    have := node_bounds hD (mem_Icc.mp (hS hi)).1
    exact abs_le.mpr (by constructor <;> linarith)
  have h := sample_fourth (M := 64 * D) (by omega)
    (fun _ hi _ hk => node_spacing hD (hS hi) (hS hk)) hy hw hb
  simpa only [node_phase ha.le hD] using h

end LegendreConjecture.Erdos385.Reciprocal
