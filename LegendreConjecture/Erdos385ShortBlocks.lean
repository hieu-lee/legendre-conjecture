module

public import LegendreConjecture.Erdos385ReciprocalRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short divisors against a smooth cofactor -/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Reciprocal

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-- Removing a monotone nonnegative weight only requires a uniform
estimate over terminal subintervals. -/
theorem monotone_weight {a b : ℕ} {w : ℕ → ℝ} (hw : Monotone w) (hw₀ : w 0 = 0)
    {f : ℕ → ℂ} {C : ℝ} (h : ∀ c ≥ a, ‖∑ j ∈ Ico c b, f j‖ ≤ C) :
    ‖∑ j ∈ Ico a b, (w j : ℂ) * f j‖ ≤ w b * C := by
  let d (i : ℕ) := w (i + 1) - w i
  have hd (i : ℕ) : 0 ≤ d i := sub_nonneg.mpr (hw (Nat.le_succ _))
  have he (n : ℕ) : ∑ i ∈ range n, d i = w n := by
    unfold d
    rw [sum_range_sub w, hw₀, sub_zero]
  have hf (j) (hj : j ∈ Ico a b) :
      (w j : ℂ) * f j = ∑ i ∈ range b, if i < j then (d i : ℂ) * f j else 0 := by
    have hi : (range b).filter (· < j) = range j := by
      ext i
      simp only [mem_filter, mem_range]
      have := mem_Ico.mp hj
      omega
    rw [← sum_filter, hi, ← sum_mul, ← Complex.ofReal_sum, he]
  have hg (i : ℕ) :
      (∑ j ∈ Ico a b, if i < j then (d i : ℂ) * f j else 0) =
        (d i : ℂ) * ∑ j ∈ Ico (max a (i + 1)) b, f j := by
    have hi : (Ico a b).filter (i < ·) = Ico (max a (i + 1)) b := by
      ext j
      simp only [mem_filter, mem_Ico]
      omega
    rw [← sum_filter, hi, mul_sum]
  rw [sum_congr rfl hf, sum_comm]
  simp_rw [hg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range b, d i * C := by
      apply sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd i)]
      exact mul_le_mul_of_nonneg_left (h _ (le_max_left _ _)) (hd _)
    _ = _ := by rw [← sum_mul, he]

def amplitude (N : ℕ) : ℝ := 1 + Real.log (4 * (N : ℝ))

theorem amplitude_ge_one (N : ℕ) : 1 ≤ amplitude N := by
  have hl := Real.log_natCast_nonneg (4 * N)
  push_cast at hl
  unfold amplitude
  linarith

theorem log_le_amplitude {n N : ℕ} (h : n ≤ 4 * N) : Real.log n ≤ amplitude N := by
  by_cases hn : n = 0
  · simpa [hn] using (zero_le_one.trans (amplitude_ge_one N))
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he := Real.log_le_log hp (by exact_mod_cast h : (n : ℝ) ≤ 4 * N)
  unfold amplitude
  linarith

/-- The bound common to the two short terms and the bilinear term. -/
def blockError (N H J : ℕ) : ℝ :=
  24 * N * (amplitude N) ^ 2 * (1 / √(J : ℝ) + √(1 / H + 12 / √(J : ℝ)))

theorem blockError_nonneg (N H J : ℕ) : 0 ≤ blockError N H J := by
  unfold blockError
  positivity

variable {N W H J M K a b : ℕ} {x : ℝ}

private theorem inner_single {k l u : ℕ} (hJ : 0 < J) (hl : M ≤ l)
    (hu : u ≤ 2 * M) (hM : 8 * (J : ℝ) ^ 2 ≤ M)
    (hy : 2 * M * (J : ℝ) ^ 2 ≤ x / k) (hz : 8 * (x / k) * J ≤ (M : ℝ) ^ 3) :
    ‖∑ m ∈ Ico l u, wave (x / (m * (k : ℝ)))‖ ≤ 12 * M / √(J : ℝ) := by
  have hh := reciprocal_sum hJ hl hu hM hy hz
  simp_rw [div_mul_eq_div_div_swap (c := (k : ℝ)) (a := x)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hh.trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (M : ℝ)]) (by positivity))

/-- The two permitted long weights are one and log on positive integers. -/
def IsSmoothWeight (g : ArithmeticFunction ℝ) : Prop :=
  Monotone (fun m => g m) ∧ ∀ m, g m ≤ 1 + Real.log m

theorem log_smooth : IsSmoothWeight log := by
  refine ⟨?_, fun m => by rw [log_apply]; linarith⟩
  intro i j hij
  change Real.log i ≤ Real.log j
  by_cases hi : i = 0
  · simpa [hi] using Real.log_natCast_nonneg j
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hi) (Nat.cast_le.mpr hij)

theorem zeta_smooth : IsSmoothWeight (ζ : ArithmeticFunction ℝ) := by
  constructor
  · intro i j hij
    by_cases hi : i = 0
    · simp [hi]; split <;> norm_num
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  · intro m
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm, Real.log_natCast_nonneg]

theorem short_box_le (p : Parameters N W H J x)
    (hM : 0 < M) (hK : 0 < K) (ha : N ≤ a) (hb : b ≤ 2 * N) (hb₀ : 0 < b)
    (f g : ArithmeticFunction ℝ) (hf : IsSmoothWeight f)
    (hg : ∀ k, g k ≠ 0 → k ≤ W ^ 2)
    (hgb : ∀ k ≤ 4 * N, |g k| ≤ amplitude N) :
    ‖box M K a b x f g‖ ≤ blockError N H J := by
  by_cases hn : box M K a b x f g = 0
  · rw [hn, norm_zero]
    exact blockError_nonneg _ _ _
  obtain ⟨h₁, h₂, _, k, hk, hg'⟩ := box_active ha hb hn
  have hK' := (mem_Ico.mp hk).1.trans (hg _ hg')
  have hMK : (M : ℝ) * K ≤ 2 * N := by exact_mod_cast h₂.le
  have hMN : M ≤ 2 * N := (Nat.le_mul_of_pos_right M hK).trans h₂.le
  have hKN : K ≤ 2 * N := (Nat.le_mul_of_pos_left K hM).trans h₂.le
  have hA : 0 ≤ amplitude N := zero_le_one.trans (amplitude_ge_one N)
  rw [box_eq hK (p.posN.trans_le ha) hb₀]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ block K, amplitude N * (amplitude N * (12 * M / √(J : ℝ))) := by
      refine sum_le_sum fun u hu => ?_
      have hub : u ≤ 4 * N := by have := mem_Ico.mp hu; omega
      have hm : upper M b u ≤ 2 * M := min_le_left _ _
      have hfa : f (upper M b u) ≤ amplitude N := by
        have hm' : 0 < upper M b u := lt_min (by omega) (Nat.succ_pos _)
        refine (hf.2 _).trans (add_le_add_right (Real.log_le_log
          (by exact_mod_cast hm') (by exact_mod_cast (show upper M b u ≤ 4 * N by omega))) 1)
      obtain ⟨hm', hy, hz⟩ := p.short_block h₁ h₂ hK' hu
      have hw := monotone_weight (a := lower M a u) (b := upper M b u)
        (w := fun n => f n) hf.1 (by simp) (f := fun m => wave (x / (m * (u : ℝ))))
        (C := 12 * M / √(J : ℝ)) (fun l hl =>
          inner_single p.posJ ((le_max_left _ _).trans hl) hm hm' hy hz)
      simp only [mul_assoc]
      have heq (m : ℕ) : (f m : ℂ) * ((g u : ℂ) * wave (x / (m * (u : ℝ)))) =
          (g u : ℂ) * ((f m : ℂ) * wave (x / (m * (u : ℝ)))) := mul_left_comm _ _ _
      simp_rw [heq, ← mul_sum]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hgb _ hub) (hw.trans (mul_le_mul_of_nonneg_right hfa (by positivity)))
        (norm_nonneg _) hA
    _ ≤ _ := by
      have hcard : (block K).card = K := by simp [block, Nat.card_Ico, two_mul]
      rw [sum_const, hcard, nsmul_eq_mul]
      calc
        _ = 12 * ((M : ℝ) * K) * (amplitude N) ^ 2 * (1 / √(J : ℝ)) := by ring
        _ ≤ 12 * (2 * (N : ℝ)) * (amplitude N) ^ 2 *
            (1 / √(J : ℝ) + √(1 / H + 12 / √(J : ℝ))) := by
          gcongr
          exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
        _ = _ := by unfold blockError; ring

end LegendreConjecture.Erdos385.Reciprocal
