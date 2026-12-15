module

public import LegendreConjecture.Erdos385
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Shifted primorials obstruct logarithmic searches at positive margins -/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Filter Real

/-- Every offset in the window has a common prime factor with its shifted distance
to the endpoint. At positive margin this includes the immediately preceding integer. -/
theorem shifted_primorial_obstructs {B h n m : ℕ} (hh : 0 < h)
    (hdvd : primorial (B + h) ∣ n + h) (hm : n - B ≤ m) (hmn : m < n) :
    m + m.minFac ≤ n + h := by
  let d := n + h - m
  have hd : 1 < d := by unfold d; omega
  have hB : d ≤ B + h := by unfold d; omega
  have hp := Nat.minFac_prime (ne_of_gt hd)
  have hple := Nat.minFac_le (by omega : 0 < d)
  have hpn := (hp.dvd_primorial_iff.mpr (hple.trans hB)).trans hdvd
  have hpm := Nat.dvd_sub hpn (Nat.minFac_dvd d)
  rw [show n + h - d = m by unfold d; omega] at hpm
  have hf := Nat.minFac_le_of_dvd hp.two_le hpm
  unfold d at *
  omega

/-- For every fixed positive margin and every `ε > 0`, even inspecting the last
`(1 - ε) log n` positions can miss all possible witnesses at arbitrarily large `n`. -/
theorem logarithmic_truncated_exceptions (h : ℕ) (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n > N, ∃ B : ℕ, (1 - ε) * log n ≤ B ∧
      ∀ m : ℕ, n - B ≤ m → m < n → m + m.minFac ≤ n + h := by
  have hθ := Nat.tendsto_log_primorial_div_atTop
  have hlow := hθ.eventually (eventually_gt_nhds (show (1 : ℝ) / 2 < 1 by norm_num))
  have hhigh := hθ.eventually (eventually_lt_nhds (show (1 : ℝ) < 1 + ε / 2 by linarith))
  have ht : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨k, ⟨⟨⟨hk, hl⟩, hu⟩, hn⟩, he⟩ :=
    ((((eventually_ge_atTop h).and hlow).and hhigh).and
      (ht.eventually (eventually_gt_atTop (2 * log (↑(N + h : ℕ)))))).and
      (ht.eventually (eventually_gt_atTop (2 * h / ε))) |>.exists
  have hk' : (0 : ℝ) < k := by exact_mod_cast hh.trans_le hk
  have hl' := (lt_div_iff₀ hk').mp hl
  have hu' := (div_lt_iff₀ hk').mp hu
  have he' := (div_lt_iff₀ hε).mp he
  have hP : N + h < primorial k := by
    by_contra! hd
    have := Real.log_le_log (by exact_mod_cast primorial_pos k : (0 : ℝ) < primorial k)
      (Nat.cast_le.mpr hd)
    change 2 * log (↑(N + h : ℕ)) < (k : ℝ) at hn
    linarith
  let n := primorial k - h
  have hn' : N < n := by unfold n; omega
  refine ⟨n, hn', k - h, ?_, fun _ hm hmn => shifted_primorial_obstructs hh ?_ hm hmn⟩
  · rw [Nat.cast_sub hk]
    have hlgn := Real.log_natCast_nonneg n
    by_cases hε' : 1 ≤ ε
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hlgn).trans
        (sub_nonneg.mpr (Nat.cast_le.mpr hk))
    have hlog := Real.log_le_log (show 0 < (n : ℝ) by exact_mod_cast (show 0 < n by omega))
      (Nat.cast_le.mpr (show n ≤ primorial k by unfold n; omega))
    have hmul := mul_le_mul_of_nonneg_left (hlog.trans hu'.le) (sub_nonneg.mpr (le_of_not_ge hε'))
    nlinarith [mul_nonneg (sq_nonneg ε) hk'.le]
  · rw [Nat.sub_add_cancel hk, show n + h = primorial k by unfold n; omega]

end LegendreConjecture.Erdos385
