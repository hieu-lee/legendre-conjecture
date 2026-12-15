module

public import LegendreConjecture.CriticalRecovery
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A criterion using only the untwisted analytic continuation

No information about the size of the correction on the boundary is required.
Even the heights of the rectangles may depend on the horizontal step.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Complex Filter Euler
open scoped Topology

variable {w : ℕ → ℕ} {G : ℂ → ℂ}

/-- The ratio of moduli at two nearby points is at most exp(C h) in
arbitrarily tall rectangles, for arbitrarily small h > 0. -/
def Flat (G : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∃ᶠ h : ℝ in 𝓝[>] 0, ∀ H : ℝ, 0 < H → ∃ u : ℝ, ∀ z : ℂ,
    1 / 2 < z.re → z.re < 2 → z.im ∈ Set.Icc u (u + H) →
      (G (z + h) - G z).re ≤ C * h

theorem Thin.continuous (hw : Thin w) :
    ContinuousOn (correction w unit) {z | 1 / 2 ≤ z.re} := by
  exact continuousOn_tsum (f := fun p z ↦ part w unit z p)
    (fun p ↦ (part_diff hw.primes p).continuousOn.mono
      (fun _ h ↦ lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h))
    (hw.finite.mul_left 2) (fun p _ hz ↦ hw.part_bound unit_bound hz p)

theorem Thin.continuation (hw : Thin w) : Continuation w (correction w unit) := by
  refine ⟨hw.le, hw.primes, ?_, fun _ h ↦ (hw.summable unit_bound (by linarith)).hasSum⟩
  exact differentiableOn_tsum_of_summable_norm (F := fun p z ↦ part w unit z p)
    (hw.finite.mul_left 2) (fun p ↦ (part_diff hw.primes p).mono
      (fun _ h ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 2) h))
    (isOpen_lt continuous_const continuous_re) (fun p _ hz ↦ hw.part_bound unit_bound hz.le p)

theorem Continuation.unique (hG : Continuation w G) (hw : Thin w) :
    Set.EqOn G (correction w unit) {z | 1 / 2 < z.re} := by
  have ho : IsOpen {z : ℂ | 1 / 2 < z.re} := isOpen_lt continuous_const continuous_re
  refine (hG.analytic.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hw.continuation.analytic.analyticOnNhd ho)
    (convex_halfSpace_gt reLm.isLinear (1 / 2)).isPreconnected
    (show 1 / 2 < (2 : ℂ).re by norm_num) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show 1 < (2 : ℂ).re by norm_num)] with z hz
  exact (hG.right _ hz).unique (hw.continuation.right _ hz)

private theorem Flat.windows (h : Flat G) (hG : Continuation w G) :
    Windows (-G) (1 / 2) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨r, hr, hr0⟩ := (hC.and_eventually self_mem_nhdsWithin).exists
  change 0 < r at hr0
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
  replace hn := (div_lt_iff₀ hr0).mp hn
  obtain ⟨A, hA⟩ := hG.right_bound
  refine ⟨A + n * (|C| * r), fun H hH ↦ ?_⟩
  obtain ⟨u, hu⟩ := hr H hH
  have step (k : ℕ) (z : ℂ) (hz : 1 / 2 < z.re) (hi : z.im ∈ Set.Icc u (u + H))
      (hk : 2 ≤ z.re + k * r) : (-G z).re ≤ A + k * (|C| * r) := by
    induction k generalizing z with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero] at hk ⊢
      exact (re_le_norm _).trans ((norm_neg _).le.trans (hA z hk))
    | succ k ih =>
      by_cases hb : 2 ≤ z.re
      · exact (re_le_norm _).trans ((norm_neg _).le.trans
          ((hA _ hb).trans (le_add_of_nonneg_right (by positivity))))
      have hinc := hu _ hz (not_le.mp hb) hi
      rw [sub_re] at hinc
      rw [Nat.cast_succ] at hk ⊢
      have hnext := ih (z + r) (by rw [add_re, ofReal_re]; linarith) (by simpa)
        (by rw [add_re, ofReal_re]; linarith)
      rw [neg_re] at hnext ⊢
      linarith only [hinc, hnext, mul_le_mul_of_nonneg_right (le_abs_self C) hr0.le]
  exact ⟨u, fun z hz _ hi ↦ step n z hz hi (by linarith)⟩

private theorem Thin.approach (hw : Thin w) {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    Tendsto (fun x : ℝ ↦ correction w unit (z + x)) (𝓝[>] 0) (𝓝 (correction w unit z)) := by
  have ht : Tendsto (fun x : ℝ ↦ z + x) (𝓝[>] 0) (𝓝[{s : ℂ | 1 / 2 ≤ s.re}] z) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (show Continuous (fun x : ℝ ↦ z + x) by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    rw [add_re, ofReal_re]
    linarith
  exact (hw.continuous z hz).tendsto.comp ht

theorem Flat.recover (h : Flat G) (hG : Continuation w G) : Thin w ∧ Quiet w := by
  have hw := hG.recover (h.windows hG)
  obtain ⟨C, hC⟩ := h
  refine ⟨hw, C, (hC.and_eventually self_mem_nhdsWithin).mono ?_⟩
  rintro r ⟨hr, hr0⟩ ⟨H, hH, hrec⟩
  change 0 < r at hr0
  obtain ⟨u, hu⟩ := hr H hH
  obtain ⟨t, ht, hbig⟩ := hrec u
  have hlim := continuous_re.continuousAt.tendsto.comp
    ((hw.approach (shift_re t hr0.le)).sub (hw.approach (line_re t).ge))
  refine hbig.not_ge (le_of_tendsto hlim ?_)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with x hx hx1
  change 0 < x at hx
  have hz : 1 / 2 < (line t + x).re := by simp [hx]
  have hi := hu (line t + x) hz (by rw [add_re, line_re, ofReal_re]; linarith)
    (by simpa [line] using ht)
  rw [hG.unique hw hz, hG.unique hw (show 1 / 2 < (line t + x + r).re by
    rw [add_re, ofReal_re]; linarith), add_right_comm (line t)] at hi
  exact hi

/-- The test on open rectangles for one continuation is equivalent to
uniform Lipschitz regularity for *all* unit-disc twists on the closed half-plane. -/
theorem Continuation.flat_iff (hG : Continuation w G) :
    Flat G ↔ Thin w ∧ BoundedSlopes w := by
  constructor
  · intro h
    obtain ⟨hw, hq⟩ := h.recover hG
    exact ⟨hw, hw.slope_iff.mp (hw.cell_iff.mpr (hw.quiet_iff.mp hq))⟩
  rintro ⟨hw, C, hC⟩
  refine ⟨C, Eventually.frequently ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh H _
  change 0 < h at hh
  refine ⟨0, fun z hz _ _ ↦ ?_⟩
  have hz' : 1 / 2 < (z + h).re := by rw [add_re, ofReal_re]; linarith
  rw [hG.unique hw hz', hG.unique hw hz]
  have hb := hC unit unit_bound _ _ hz'.le hz.le
  rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos hh] at hb
  exact (re_le_norm _).trans hb

/-- A formulation without any summability assumption. -/
def Passes (w : ℕ → ℕ) : Prop := ∃ G, Continuation w G ∧ Flat G

theorem passes_iff : Passes w ↔ Thin w ∧ Quiet w := by
  constructor
  · rintro ⟨_, hG, h⟩
    exact h.recover hG
  rintro ⟨hw, hq⟩
  exact ⟨_, hw.continuation, hw.continuation.flat_iff.mpr
    ⟨hw, hw.slope_iff.mp (hw.cell_iff.mpr (hw.quiet_iff.mp hq))⟩⟩

theorem analytic_erasure (U : Set ℕ) (hU : ∀ n ∈ U, 4 ≤ n) :
    (∃ w, Passes w ∧ Erases w U) ↔ Summable (U.indicator density) := by
  simp only [passes_iff, and_assoc]
  exact erasable_iff U hU

theorem analytic_survival (S : Set ℕ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, n ∈ S → c ≤ density n) ↔
    ∀ w, Passes w → ∀ᶠ n in atTop, n ∈ S → Survives w n := by
  simp only [passes_iff, and_imp]
  exact robust_iff S

end LegendreConjecture.Critical

/-- info: 'LegendreConjecture.Critical.analytic_survival' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Critical.analytic_survival
