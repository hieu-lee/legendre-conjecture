module

public import LegendreConjecture.Erdos385Iteration
public import LegendreConjecture.Erdos385Weights
public import LegendreConjecture.Erdos385Variance
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sieve variance and local exception counts for Erdős 385 -/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Finset Filter Real

/-- The finite cost of a bad window. The lower weight can be negative. -/
theorem divisor_deficit {a H L R : ℕ} {w : ℕ → ℝ} {u : ℝ} (ha : 9 * H < a)
    (hu : 0 ≤ u) (hmass : u ≤ ∑ r ∈ Icc 1 R, w r / (r : ℝ))
    (hbad : ∀ t : ℕ, 9 * H < t → F t ≤ t + 2 * H →
      (∑ j ∈ Icc 1 H, ∑ r ∈ Icc 1 R, if r ∣ t - j then w r else 0) ≤ 0) :
    ((intervalExceptions a L (2 * H)).card : ℝ) * (H * u) ^ 2 ≤
      ∑ t ∈ Ico a (a + L),
        ((∑ j ∈ Icc 1 H, ∑ r ∈ Icc 1 R, if r ∣ t - j then w r else 0) -
          (H : ℝ) * ∑ r ∈ Icc 1 R, w r / (r : ℝ)) ^ 2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun _ _ _ => sq_nonneg _)
  intro t ht
  obtain ⟨hi, hf⟩ := mem_filter.mp ht
  have hw := hbad t (ha.trans_le (mem_Ico.mp hi).1) hf
  rw [show ∀ x y : ℝ, (x - y)^2 = (y - x)^2 from fun x y => by ring]
  exact pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg H)).trans (by linarith only [hw])) 2

private theorem modulus_scale {β s : ℝ} (hs : 2 < s) (hexp : β * (s + 1) * 2 < 1) :
    ∀ᶠ Y : ℕ in atTop, ∀ H R : ℕ, (H : ℝ) ≤ (Y : ℝ)^β →
      (R : ℝ) ≤ 8 * H * ((4 * (H : ℝ)) ^ s) →
      (R : ℝ)^2 * (1 + log R) ≤ Y := by
  let K := 8 * (4 : ℝ)^s
  have hk : 0 < K := by unfold K; positivity
  have hs' : 0 ≤ s := by linarith
  filter_upwards [eventually_absorb_log hexp (pow_pos hk 2) 1,
    eventually_gt_atTop (0 : ℕ)] with Y he hy
  intro H R hH hR
  have hy' : (0 : ℝ) < Y := by positivity
  have hup : (R : ℝ) ≤ K * (Y : ℝ)^(β * (s + 1)) := by
    refine hR.trans ?_
    rw [rpow_mul hy'.le, rpow_add (rpow_pos_of_pos hy' _), rpow_one,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity)]
    calc
      _ = K * ((H : ℝ)^s * H) := by unfold K; ring
      _ ≤ _ := by gcongr
  rw [pow_one, rpow_one, rpow_mul hy'.le, rpow_two] at he
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R) hup 2
  rw [mul_pow] at hsq
  have hr : (R : ℝ)^2 * (1 + log Y) ≤ Y := by
    have hl := log_natCast_nonneg Y
    exact (mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 1 + log Y)).trans (by
      linarith only [he])
  rcases R.eq_zero_or_pos with rfl | hr'
  · simp
  have hr1 : (1 : ℝ) ≤ R := by exact_mod_cast hr'
  have hle : (R : ℝ) ≤ Y := by
    have h₁ : (R : ℝ)^2 ≤ (R : ℝ)^2 * (1 + log Y) :=
      le_mul_of_one_le_right (sq_nonneg _) (by simpa using log_natCast_nonneg Y)
    exact le_trans (by nlinarith : (R : ℝ) ≤ (R : ℝ)^2) (h₁.trans hr)
  exact (mul_le_mul_of_nonneg_left (add_le_add_right
    (Real.log_le_log (by positivity) hle) _) (sq_nonneg _)).trans hr

theorem blockBudget_of_sieveSupply (hsupply : SieveSupply) (hv : DivisorVariance)
    {β s : ℝ} (hb : 0 < β) (hs : 2 < s) (hs' : s < 3)
    (hexp : β * (s + 1) * 2 < 1) : BlockBudget β := by
  obtain ⟨c, hc, hw⟩ := hsupply s hs hs'
  obtain ⟨K, hK, hvar⟩ := hv
  refine ⟨3 * K / c^2, by positivity, ?_⟩
  filter_upwards [(floor_power_tendsto hb).eventually hw,
    (floor_power_tendsto hb).eventually (eventually_gt_atTop 1), modulus_scale hs hexp,
    eventually_gt_atTop (1 : ℕ)] with Y hwY hH hscale hy
  let H := ⌊(Y : ℝ)^β⌋₊
  change 1 < H at hH
  obtain ⟨R, w, hr, hR, hbound, hmean, hbad⟩ := hwY
  have hy' : (1 : ℝ) < Y := by exact_mod_cast hy
  have hH' : (1 : ℝ) < H := by exact_mod_cast hH
  have hHY : (H : ℝ) ≤ (Y : ℝ)^β := Nat.floor_le (by positivity)
  have hβ : β ≤ 1 := by nlinarith
  have hHle : (H : ℝ) ≤ Y := hHY.trans
    ((rpow_le_rpow_of_exponent_le hy'.le hβ).trans_eq (rpow_one _))
  have hsc := hscale H R hHY hR
  have hRp : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have hlR := log_natCast_nonneg R
  have hlH := Real.log_pos hH'
  have hlY := Real.log_pos hy'
  have hRle : (R : ℝ) ≤ Y := by nlinarith [mul_nonneg (sq_nonneg (R : ℝ)) hlR]
  have hlogs : 1 + log R ≤ 1 + log Y := by gcongr
  have hmass : c / (1 + log Y)^2 ≤ ∑ r ∈ Icc 1 R, w r / (r : ℝ) := by
    apply le_trans _ hmean
    have := Real.log_le_log (by positivity) hHle
    gcongr
    linarith
  intro H₀ a L ha hL
  change 9 * H < a at ha
  have hsum : (L : ℝ) + (R : ℝ)^2 * (1 + log R) ≤ 3 * Y := by
    have hL' : (L : ℝ) ≤ 2 * Y := by exact_mod_cast hL
    linarith only [hsc, hL']
  have hcost := (divisor_deficit (L := L) ha (by positivity) hmass hbad).trans
    (hvar R H a L w hr (by omega) hbound)
  have hfinal : ((intervalExceptions a L (2 * H)).card : ℝ) * (H * (c / (1 + log Y)^2))^2 ≤
      K * (3 * Y) * H * (1 + log Y)^3 := hcost.trans (by gcongr)
  have hHp : 0 < (H : ℝ) := by positivity
  apply (mul_le_mul_iff_left₀ (show 0 < (H : ℝ) * c^2 / (1 + log Y)^4 by positivity)).mp
  convert hfinal using 1 <;> field_simp
  ring

/-- The complete local iteration, including the exponent and margin losses. -/
theorem uniformCount_of_sieveSupply (hsupply : SieveSupply) (hv : DivisorVariance)
    {α : ℝ} (ha : 4 / 5 < α) (ha' : α < 1) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ UniformCount α ((1 - α) / β) := by
  obtain ⟨β, s, hb, hb₁, hs, hs', hexp, hgap⟩ := iteration_parameters ha ha'
  exact ⟨β, hb, hb₁, uniformCount_of_blockBudget (by linarith) ha' hb hb₁ hgap
    (blockBudget_of_sieveSupply hsupply hv hb hs hs' hexp)⟩

end LegendreConjecture.Erdos385
