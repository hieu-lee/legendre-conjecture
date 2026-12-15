module

public import LegendreConjecture.CriticalWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth to the left of the critical line

For a fixed periodic twist and fixed δ in (0,1 / 2), the correction is
o(‖s‖ ^ (1-2δ)) on Re s ≥ δ. The geometric budget is summable, so the
estimate costs no extra logarithm at the transition N ≍ ‖s‖.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Finset Complex Euler Filter
open scoped Topology

def SmallGrowth (G : ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ c : ℝ, 0 < c →
    ∃ R : ℝ, ∀ s : ℂ, δ ≤ s.re → R ≤ ‖s‖ → ‖G s‖ ≤ c * ‖s‖ ^ (1 - 2 * δ)

private theorem transition {N t d : ℝ} (hn : 0 < N) (ht : 0 < t)
    (hd : 0 ≤ d) (hu : d ≤ 1) :
    min N t / N ^ d ≤ t ^ (1 - d) := by
  rcases le_total N t with h | h
  · rw [min_eq_left h]
    refine le_trans ?_ (Real.rpow_le_rpow hn.le h (sub_nonneg.mpr hu))
    rw [Real.rpow_sub hn, Real.rpow_one]
  · rw [min_eq_right h, Real.rpow_sub ht, Real.rpow_one]
    exact div_le_div_of_nonneg_left ht.le (by positivity) (Real.rpow_le_rpow ht.le h hd)

private theorem fixed_bound {δ : ℝ} (hd : 0 < δ) {a : Twist} (ha : unitBound a)
    (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    ∃ C : ℝ, ∀ s : ℂ, δ ≤ s.re → ‖charge A a s‖ ≤ C := by
  let r := Real.exp (-δ * Real.log 2)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) (Real.log_pos (by norm_num)))
  refine ⟨∑ _p ∈ A, (r ^ 2 * (1 - r)⁻¹ / 2 + r), fun s hs ↦ (norm_sum_le _ _).trans ?_⟩
  apply sum_le_sum
  intro p hp
  have hu : ‖term a p s‖ ≤ r := by
    refine (term_bound ha (hA p hp) s).trans (Real.exp_le_exp.mpr ?_)
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul hs (Real.log_le_log (by norm_num) (by exact_mod_cast (hA p hp).two_le))
      (Real.log_pos (by norm_num)).le (hd.trans_le hs).le
  refine (norm_log_one_add_le (hu.trans_lt hr)).trans ?_
  have h1 : 0 < 1 - r := sub_pos.mpr hr
  have h2 : 0 < 1 - ‖term a p s‖ := by linarith
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  gcongr

theorem Transport.growth {ω : ℝ → ℝ} {ε : ℝ} (P : Transport ω ε)
    {a : Twist} (ha : unitBound a) {q : ℕ} (hq : 0 < q)
    (hperiod : ∀ p r : ℕ, p % q = r % q → a p = a r) :
    SmallGrowth (P.change a) := by
  intro δ hd hu c hc
  have hsmall := (tendsto_sum_nat_add (quota ε)).eventually
    (gt_mem_nhds (show 0 < c / 2 by positivity))
  obtain ⟨m, hm⟩ := eventually_atTop.mp (P.tail ha hq hperiod hd)
  obtain ⟨K, hK, hc'⟩ := ((eventually_ge_atTop m).and hsmall).exists
  have fixed (k : ℕ) : ∃ C : ℝ, ∀ s : ℂ, δ ≤ s.re → ‖(P.step k).row a s‖ ≤ C := by
    obtain ⟨A, hA⟩ := fixed_bound hd ha (P.step k).A (fun _ h ↦ ((P.step k).source h).1)
    obtain ⟨B, hB⟩ := fixed_bound hd ha (P.step k).B
      (fun _ h ↦ ((P.step k).within (mem_union_right _ h)).1)
    exact ⟨A + B, fun s hs ↦ (norm_sub_le _ _).trans (add_le_add (hA s hs) (hB s hs))⟩
  choose C hC using fixed
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
    (show 0 < 1 - 2 * δ by linarith)).eventually_ge_atTop ((∑ k ∈ range K, C k) / (c / 2)))
  refine ⟨max R 1, fun s hs hsr ↦ ?_⟩
  obtain ⟨hR', h1⟩ := max_le_iff.mp hsr
  have ht : 0 < ‖s‖ := lt_of_lt_of_le zero_lt_one h1
  let v := ‖s‖ ^ (1 - 2 * δ)
  have hv : 0 < v := by unfold v; positivity
  let f (k : ℕ) := (P.step k).row a s
  have head : ‖∑ k ∈ range K, f k‖ ≤ c / 2 * v := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun k _ ↦ hC k s hs)).trans ?_)
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < c / 2)).mp (hR ‖s‖ hR')
  have bound (j : ℕ) : ‖f (j + K)‖ ≤ quota ε (j + K) * v := by
    have h0 : 0 ≤ quota ε (j + K) := le_trans (by positivity) (P.fits _).mass
    have hn := (P.step (j + K)).large
    refine (hm _ (hK.trans (Nat.le_add_left K j)) s hs).trans (mul_le_mul_of_nonneg_left ?_ h0)
    exact transition (by positivity) ht (by positivity) (by linarith)
  have hq' := (summable_nat_add_iff K).mpr (quota_sum ε).summable
  have hf := (hq'.mul_right v).of_norm_bounded bound
  have tail : ‖∑' j, f (j + K)‖ ≤ c / 2 * v := by
    refine (norm_tsum_le_tsum_norm hf.norm).trans
      ((hf.norm.tsum_le_tsum bound (hq'.mul_right v)).trans ?_)
    rw [hq'.tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (le_of_lt hc') hv.le
  change ‖∑' k, f k‖ ≤ c * v
  rw [← ((summable_nat_add_iff K).mp hf).sum_add_tsum_nat_add K]
  exact (norm_add_le _ _).trans (by linarith only [head, tail])

end LegendreConjecture.Critical
