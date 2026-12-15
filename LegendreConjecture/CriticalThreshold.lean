module

public import LegendreConjecture.CriticalEuler
public import LegendreConjecture.CriticalInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact threshold for losing runs of populated square intervals

Necessity uses one untwisted inequality on moving rectangles. Sufficiency
gives the full family of Dirichlet twists with arbitrarily small constants.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Complex Euler Filter
open scoped Topology

/-- An explicit modulus, equal to h log(e/h) up to distance one. -/
def logMod (h : ℝ) : ℝ := if h ≤ 1 then h * (1 - Real.log h) else 1

theorem logMod_loss : Loss logMod := by
  have aux {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1) :
      x * (1 - Real.log x) ≤ y * (1 - Real.log y) := by
    have hp := hx.trans_le h
    have hl := Real.log_le_sub_one_of_pos (div_pos hp hx)
    rw [Real.log_div hp.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at hl
    nlinarith only [hl, mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr h) (Real.log_nonpos hp.le hy)]
  constructor
  · intro x hx y _ h
    change 0 < x at hx
    unfold logMod
    split_ifs with hx' hy'
    · exact aux hx h hy'
    · simpa using aux hx hx' le_rfl
    · exact (hx' (h.trans (by assumption))).elim
    · exact le_rfl
  · intro x hx
    unfold logMod
    split
    · exact mul_pos hx (by linarith [Real.log_nonpos hx.le (by assumption)])
    · exact zero_lt_one
  · intro C
    refine ⟨min 1 (Real.exp (-C)), by positivity, fun h hh hl ↦ ?_⟩
    obtain ⟨hu, hc⟩ := lt_min_iff.mp hl
    rw [logMod, ite_eq_left hu.le, mul_comm C]
    exact mul_le_mul_of_nonneg_left (by linarith [(Real.log_lt_iff_lt_exp hh).mpr hc]) hh.le

/-- Only the one-sided increments of one untwisted logarithm are tested.
The rectangle may move with both the step and the requested height. -/
def WindowControl (G : ℂ → ℂ) (ω : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ H : ℝ, 0 < H → ∃ u : ℝ, ∀ z : ℂ, 1 / 2 < z.re → z.re < 2 →
    z.im ∈ Set.Icc u (u + H) → (G (z + h) - G z).re ≤ ε * ω h

variable {ω : ℝ → ℝ} {ε : ℝ} {w : ℕ → ℕ} {G : ℂ → ℂ}

theorem Control.windows (hc : Control w ω ε) : WindowControl (correction w unit) ω ε := by
  intro h hh H _
  refine ⟨0, fun z hz _ _ ↦ ?_⟩
  have hz' : 1 / 2 ≤ (z + h).re := by rw [add_re, ofReal_re]; linarith
  have hne : z + (h : ℂ) ≠ z := by simp [hh.ne']
  have he := (hc unit unit_bound _ hz').2 z hz.le hne
  rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos hh] at he
  exact (re_le_norm _).trans he

theorem WindowControl.necessary (hc : WindowControl G ω ε) (he : 0 < ε)
    (hG : Continuation w G) (hg : gaps w) (hm : MonotoneOn ω (Set.Ioi 0))
    (hp : ∀ d, 0 < d → 0 < ω d) : Loss ω := by
  refine ⟨hm, hp, fun C ↦ ?_⟩
  have hn : ¬ Flat G := by
    intro h
    obtain ⟨hw, hq⟩ := h.recover hG
    exact hg.diverges (hw.quiet_iff.mp hq)
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, C * h ≤ ω h := by
    by_contra hbad
    refine hn ⟨ε * C, ((not_eventually.mp hbad).and_eventually self_mem_nhdsWithin).mono ?_⟩
    rintro h ⟨hl, hh⟩ H hH
    obtain ⟨u, hu⟩ := hc h hh H hH
    refine ⟨u, fun z hz hz' hi ↦ (hu z hz hz' hi).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (not_le.mp hl).le he.le
  obtain ⟨d, hd, hl⟩ := Metric.mem_nhdsWithin_iff.mp hb
  refine ⟨d, hd, fun h hh hu ↦ hl ⟨?_, hh⟩⟩
  simpa [Real.dist_eq, abs_of_pos hh] using hu

/-- A single weak example exists exactly for the moduli for which
`critical_gaps` constructs strong examples at every precision. -/
theorem threshold (hm : MonotoneOn ω (Set.Ioi 0)) (hp : ∀ d, 0 < d → 0 < ω d) :
    Loss ω ↔ ∃ w G, Continuation w G ∧ gaps w ∧ WindowControl G ω 1 := by
  constructor
  · intro h
    obtain ⟨w, hw, _, _, _, hc, hg, _⟩ := critical_gaps h zero_lt_one 0
    exact ⟨w, _, hw.continuation, hg, hc.windows⟩
  rintro ⟨w, G, hG, hg, hc⟩
  exact hc.necessary zero_lt_one hG hg hm hp

end LegendreConjecture.Critical

/-- info: 'LegendreConjecture.Critical.threshold' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Critical.threshold
