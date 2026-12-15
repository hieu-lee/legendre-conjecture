module

public import LegendreConjecture.CriticalIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp critical-line slope dichotomy

A one-sided signal for just the trivial twist gives the obstruction to a
Lipschitz bound simultaneously for all bounded twists. It recurs in every
sufficiently long interval of heights, for each sufficiently small increment.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Finset Complex Euler Filter
open scoped Topology

/-- The critical prime weight with one logarithm. -/
def slope (w : ℕ → ℕ) (p : ℕ) := fee w p * Real.log p

theorem slope_nonneg (w : ℕ → ℕ) (p : ℕ) : 0 ≤ slope w p :=
  mul_nonneg (fee_nonneg _ _) (Real.log_natCast_nonneg _)

def Recurs (w : ℕ → ℕ) (h b : ℝ) : Prop :=
  ∃ H > 0, ∀ a : ℝ, ∃ t ∈ Set.Icc a (a + H), b < rise w h t

def BoundedSlopes (w : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ a, unitBound a → ∀ s t : ℂ, 1 / 2 ≤ s.re → 1 / 2 ≤ t.re →
    ‖correction w a s - correction w a t‖ ≤ C * ‖s - t‖

variable {w : ℕ → ℕ}

theorem Thin.lipschitz (hw : Thin w) (hsum : Summable (slope w)) :
    BoundedSlopes w := by
  refine ⟨2 * ∑' p, slope w p, fun a ha s t hs ht ↦ ?_⟩
  have hu := (hw.summable ha hs).sub (hw.summable ha ht)
  unfold correction
  rw [← (hw.summable ha hs).tsum_sub (hw.summable ha ht), ← hsum.tsum_mul_left,
    ← (hsum.mul_left 2).tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hu.norm).trans
    (hu.norm.tsum_le_tsum (fun p ↦ ?_) ((hsum.mul_left 2).mul_right _))
  by_cases he : w p = 1
  · simp [part, sign, he, slope, fee]
  obtain ⟨hp, hp'⟩ := hw.primes p he
  simp only [part, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (factor_lip ha hp (by omega) hs ht)
    (abs_nonneg (sign w p))).trans (le_of_eq ?_)
  unfold slope fee
  ring

/-- Finite lower bounds can be tested against the infinite, untwisted series
without a vertical-height restriction or a tail assumption on the derivative. -/
theorem Thin.recurs (hw : Thin w) {h : ℝ} (hh : 0 < h) (U : Finset ℕ) {b : ℝ}
    (hb : b < 1 / 4 * ∑ p ∈ U, |coeff w h p|) : Recurs w h b := by
  let R := ∑' p, fee w p
  let r := 1 / 4 * (∑ p ∈ U, |coeff w h p|) - b
  have hr : 0 < r := sub_pos.mpr hb
  have ht : Tendsto (fun n ↦ 4 * (R - ∑ p ∈ range n, fee w p)) atTop (𝓝 0) := by
    simpa [R] using (tendsto_const_nhds (x := R) |>.sub
      hw.finite.tendsto_sum_tsum_nat).const_mul 4
  obtain ⟨K, hK, hU⟩ := ((ht.eventually (gt_mem_nhds hr)).and
    (eventually_gt_atTop (U.sup id))).exists
  let P := (range K).filter (fun p ↦ w p ≠ 1)
  have hP (p : ℕ) (hp : p ∈ P) := (hw.primes _ (mem_filter.mp hp).2).1
  have hu : ∑ p ∈ U, |coeff w h p| ≤ ∑ p ∈ P, |coeff w h p| := by
    have he : ∑ p ∈ P, |coeff w h p| = ∑ p ∈ range K, |coeff w h p| := by
      apply sum_subset (filter_subset _ _)
      intro p hp he
      have : w p = 1 := by simpa [P, hp] using he
      simp [coeff, sign, this]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg
      (fun p hp ↦ mem_range.mpr ((show p ≤ U.sup id from le_sup (f := id) hp).trans_lt hU))
      (fun _ _ _ ↦ abs_nonneg _)
  obtain ⟨H, hH, hreach⟩ := signed_alignment P hP (coeff w h)
  refine ⟨H, hH, fun a ↦ ?_⟩
  obtain ⟨t, ht', htc⟩ := hreach a
  let F (p : ℕ) := (diff w h t p).re
  have he : ∑ p ∈ P, F p = ∑ p ∈ range K, F p := by
    apply sum_subset (filter_subset _ _)
    intro p hp he
    have : w p = 1 := by simpa [P, hp] using he
    simp [F, diff, part, sign, this]
  have hhead : 1 / 4 * (∑ p ∈ U, |coeff w h p|) ≤ ∑ p ∈ range K, F p := by
    have hx := sum_le_sum (s := P) fun p _ ↦ diff_lower hw t hh.le p
    rw [sum_sub_distrib, ← mul_sum] at hx
    change _ ≤ ∑ p ∈ P, F p at hx
    rw [← he]
    linarith only [hu, hx, htc]
  have hf : HasSum F (rise w h t) := rise_series hw t hh.le
  have htail : 4 * (∑' i, fee w (i + K)) < r := by
    have hm := hw.finite.sum_add_tsum_nat_add K
    change 4 * (R - ∑ p ∈ range K, fee w p) < r at hK
    unfold R at hK
    linarith only [hm, hK]
  have hg := (summable_nat_add_iff K).mpr hw.finite
  have hrest : ∑' i, F (i + K) ≥ ∑' i, (-4 : ℝ) * fee w (i + K) := by
    refine (hg.mul_left (-4)).tsum_le_tsum (fun i ↦ ?_)
      ((summable_nat_add_iff K).mpr hf.summable)
    have hx := (abs_le.mp ((abs_re_le_norm _).trans (diff_bound hw t hh.le (i + K)))).1
    simpa only [neg_mul, F] using hx
  rw [hg.tsum_mul_left] at hrest
  refine ⟨t, ht', ?_⟩
  rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add K]
  unfold r at htail
  linarith only [htail, hrest, hhead]

private theorem small_shift (w : ℕ → ℕ) (p : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, slope w p * h / 2 ≤ |coeff w h p| := by
  have ht : Tendsto (fun h : ℝ ↦ h * Real.log p) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds
      (s := Set.Ioi 0) (a := (0 : ℝ)))).mul_const (Real.log p)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin]
    with h h1 hh
  change 0 < h at hh
  let x := h * Real.log p
  have hx : 0 ≤ x := mul_nonneg hh.le (Real.log_natCast_nonneg _)
  have he : x / 2 ≤ 1 - Real.exp (-x) := by
    rw [Real.exp_neg, le_sub_comm, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    change x < 1 at h1
    nlinarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp x)
      (by linarith : 0 ≤ 1 - x / 2), mul_nonneg hx (sub_nonneg.mpr h1.le)]
  rw [abs_coeff w hh.le, slope]
  exact le_trans (le_of_eq (by unfold x; ring : fee w p * Real.log p * h / 2 =
    fee w p * (x / 2))) (mul_le_mul_of_nonneg_left he (fee_nonneg _ _))

/-- In the divergent case all sufficiently small positive steps exhibit
a one-sided slope above any prescribed constant on a relatively dense set. -/
theorem Thin.blowup (hw : Thin w) (hd : ¬ Summable (slope w)) (C : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Recurs w h (C * h) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, 8 * C < ∑ p ∈ S, slope w p := by
    by_contra! bad
    exact hd (summable_of_sum_le (fun p ↦ slope_nonneg w p) bad)
  filter_upwards [(eventually_all_finset S).mpr (fun p _ ↦ small_shift w p),
    self_mem_nhdsWithin] with h hb hh
  change 0 < h at hh
  refine hw.recurs hh S ?_
  have hl := sum_le_sum hb
  rw [← sum_div, ← sum_mul] at hl
  linarith only [hl, mul_lt_mul_of_pos_right hS hh]

theorem bounded_excludes {C h : ℝ} (hh : 0 < h)
    (hc : ∀ s t : ℂ, 1 / 2 ≤ s.re → 1 / 2 ≤ t.re →
      ‖correction w unit s - correction w unit t‖ ≤ C * ‖s - t‖) :
    ¬ Recurs w h (C * h) := by
  rintro ⟨H, _, hH⟩
  obtain ⟨t, _, ht⟩ := hH 0
  have he := hc _ _ (shift_re t hh.le) (line_re t).ge
  rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos hh] at he
  exact ht.not_ge ((re_le_norm _).trans he)

theorem Thin.slope_iff (hw : Thin w) : Summable (slope w) ↔ BoundedSlopes w := by
  refine ⟨hw.lipschitz, ?_⟩
  rintro ⟨C, hC⟩
  by_contra hd
  obtain ⟨h, hb, hh⟩ := ((hw.blowup hd C).and self_mem_nhdsWithin).exists
  exact bounded_excludes hh (hC unit unit_bound) hb

end LegendreConjecture.Critical
