module

public import LegendreConjecture.CriticalModulus
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A holomorphic correction for every periodic twist

Only finitely many initial stages can fail to preserve a fixed period. Bounds
on the closed critical half-plane hold even for nonperiodic twists.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Finset Complex Euler Filter

def quota (ε : ℝ) (k : ℕ) := ε / 2 * (1 / 2 : ℝ) ^ k

theorem quota_sum (ε : ℝ) : HasSum (quota ε) ε := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left (ε / 2)
  rw [show ε / 2 * (1 - 1 / 2)⁻¹ = ε by ring] at h
  exact h

/-- One construction handles every periodic twist at once. -/
structure Transport (ω : ℝ → ℝ) (ε : ℝ) where
  step (k : ℕ) : Move (k + 1) (k + 1).factorial
  grows (k : ℕ) : 2 * (step k).N < (step (k + 1)).N
  fits (k : ℕ) : (step k).Fits ω (quota ε k)

namespace Transport

variable {ω : ℝ → ℝ} {ε : ℝ}

theorem exists_transport (hw : Loss ω) (hε : 0 < ε) (M : ℕ) :
    ∃ P : Transport ω ε, M ≤ (P.step 0).N := by
  have pick (k bound : ℕ) := Move.exists_fitting hw
    (show 0 < quota ε k by unfold quota; positivity)
    (Nat.succ_pos k) (Nat.factorial_pos (k + 1)) bound
  choose select hs hf using pick
  let step : (k : ℕ) → Move (k + 1) (k + 1).factorial :=
    Nat.rec (motive := fun k ↦ Move (k + 1) (k + 1).factorial)
      (select 0 M) (fun k prev ↦ select (k + 1) (2 * prev.N + 1))
  refine ⟨⟨step, fun k ↦ hs (k + 1) (2 * (step k).N + 1), ?_⟩, hs 0 M⟩
  rintro (_|k)
  · exact hf 0 M
  · exact hf (k + 1) (2 * (step k).N + 1)

variable (P : Transport ω ε)

def change (a : Twist) (s : ℂ) := ∑' k, (P.step k).row a s

theorem increasing : StrictMono fun k ↦ (P.step k).N :=
  strictMono_nat_of_lt_succ fun k ↦ lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
    (P.grows k)

theorem on_right {a : Twist} (ha : unitBound a) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    HasSum (fun k ↦ (P.step k).row a s) (P.change a s) ∧ ‖P.change a s‖ ≤ ε := by
  have hb (k : ℕ) : ‖(P.step k).row a s‖ ≤ quota ε k := by
    refine ((P.step k).row_size ha hs).trans (le_trans ?_ (P.fits k).mass)
    gcongr
    norm_num
  have hu := (quota_sum ε).summable.of_norm_bounded hb
  exact ⟨hu.hasSum, (norm_tsum_le_tsum_norm hu.norm).trans
    ((hu.norm.tsum_le_tsum hb (quota_sum ε).summable).trans (quota_sum ε).tsum_eq.le)⟩

theorem modulus {a : Twist} (ha : unitBound a) {s t : ℂ}
    (hs : 1 / 2 ≤ s.re) (ht : 1 / 2 ≤ t.re) (hne : s ≠ t) :
    ‖P.change a s - P.change a t‖ ≤ ε * ω ‖s - t‖ := by
  have hu := (P.on_right ha hs).1.sub (P.on_right ha ht).1
  have hv := (quota_sum ε).mul_right (ω ‖s - t‖)
  rw [← hu.tsum_eq]
  exact (norm_tsum_le_tsum_norm hu.summable.norm).trans
    ((hu.summable.norm.tsum_le_tsum (fun k ↦ (P.fits k).regular a ha s t hs ht hne)
      hv.summable).trans hv.tsum_eq.le)

theorem tail {a : Twist} (ha : unitBound a) {q : ℕ} (hq : 0 < q)
    (hperiod : ∀ p r : ℕ, p % q = r % q → a p = a r) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℂ, δ ≤ s.re → ‖(P.step k).row a s‖ ≤
      quota ε k * (min ((P.step k).N : ℝ) ‖s‖ / ((P.step k).N : ℝ) ^ (2 * δ)) := by
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp P.increasing.tendsto_atTop)
  filter_upwards [ht.eventually_ge_atTop (1 / δ), eventually_ge_atTop q] with k h hk s hs
  have h1 : 1 ≤ δ * Real.log (P.step k).N := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp h
  have he (p : ℕ) (hp : p ∈ (P.step k).A) : a p = a ((P.step k).f p) := by
    apply hperiod
    exact Nat.ModEq.of_dvd (Nat.dvd_factorial hq (Nat.le_succ_of_le hk))
      (show p ≡ (P.step k).f p [MOD (k + 1).factorial] from
        ((P.step k).target p hp).2.2.2.2.symm)
  exact (P.step k).matched_bound (P.fits k) ha hd hs h1 he

theorem analytic {a : Twist} (ha : unitBound a) {q : ℕ} (hq : 0 < q)
    (hperiod : ∀ p r : ℕ, p % q = r % q → a p = a r) :
    DifferentiableOn ℂ (P.change a) {s | 0 < s.re} := by
  intro z hz
  change 0 < z.re at hz
  let U := {s : ℂ | z.re / 2 < s.re ∧ ‖s‖ < ‖z‖ + 1}
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hm : z ∈ U := ⟨by linarith, by linarith⟩
  let f (k : ℕ) := (P.step k).row a
  have hf (k : ℕ) : DifferentiableOn ℂ (f k) U := by
    have sub : U ⊆ {s : ℂ | 0 < s.re} := fun _ h ↦ (half_pos hz).trans h.1
    exact ((charge_diff ha (A := (P.step k).A)
      (fun _ hp ↦ ((P.step k).source hp).1)).sub
      (charge_diff ha (A := (P.step k).B)
        (fun _ hp ↦ ((P.step k).within (mem_union_right _ hp)).1))).mono sub
  obtain ⟨M, hM⟩ := eventually_atTop.mp (P.tail ha hq hperiod (half_pos hz))
  have maj := (summable_nat_add_iff M).mpr ((quota_sum ε).summable.mul_right (‖z‖ + 1))
  have bound (k : ℕ) (s : ℂ) (hs : s ∈ U) : ‖f (k + M) s‖ ≤ quota ε (k + M) * (‖z‖ + 1) := by
    have h0 := (P.fits (k + M)).mass
    have h1 : 0 ≤ quota ε (k + M) := le_trans (by positivity) h0
    refine (hM _ (Nat.le_add_left M k) s hs.1.le).trans (mul_le_mul_of_nonneg_left ?_ h1)
    have hn : (1 : ℝ) ≤ (P.step (k + M)).N := by
      exact_mod_cast le_trans (by decide : 1 ≤ 4) (P.step (k + M)).large
    exact (div_le_self (by positivity) (Real.one_le_rpow hn (by positivity))).trans
      ((min_le_right _ _).trans hs.2.le)
  have ht := differentiableOn_tsum_of_summable_norm maj (fun j ↦ hf (j + M)) ho bound
  have full : DifferentiableOn ℂ (P.change a) U := by
    apply ((DifferentiableOn.fun_sum (fun j (_ : j ∈ range M) ↦ hf j)).add ht).congr
    intro s hs
    have hu : Summable fun j ↦ f j s :=
      (summable_nat_add_iff M).mp (maj.of_norm_bounded fun j ↦ bound j s hs)
    exact (hu.sum_add_tsum_nat_add M).symm
  exact (full.differentiableAt (ho.mem_nhds hm)).differentiableWithinAt

end Transport
end LegendreConjecture.Critical
