module

public import LegendreConjecture.Erdos385Packing
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Iteration of the local counting bound for Erdős 385 -/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Filter Real Finset

/-- A bound on every short subinterval, uniform in its location. -/
def BlockBudget (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
    let H := ⌊(Y : ℝ) ^ β⌋₊
    ∀ a L : ℕ, 9 * H < a → L ≤ 2 * Y →
      ((intervalExceptions a L (2 * H)).card : ℝ) * H ≤ C * Y * (1 + log Y)^7

/-- A power bound with the dependence on the margin made explicit. -/
def UniformCount (α γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (h Y a : ℕ), Y ≤ a →
    ((intervalExceptions a Y h).card : ℝ) ≤ C * ((h : ℝ) + 1)^γ * (Y : ℝ)^α

theorem eventually_absorb_log {a b C : ℝ} (hab : a < b) (hc : 0 < C) (k : ℕ) :
    ∀ᶠ Y : ℕ in atTop, C * (1 + log Y)^k * (Y : ℝ)^a ≤ (Y : ℝ)^b := by
  have ht : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_rpow_rpow_atTop k (sub_pos.mpr hab)).comp_tendsto ht
  filter_upwards [h.def (inv_pos.mpr (by positivity : 0 < C * 2^k)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0 : ℕ)] with Y he hl hy
  change 1 ≤ log (Y : ℝ) at hl
  have hy' : 0 < (Y : ℝ) := by positivity
  simp only [Function.comp_apply, rpow_natCast, norm_eq_abs, abs_pow,
    abs_of_nonneg (log_natCast_nonneg _), abs_of_nonneg (rpow_nonneg hy'.le _)] at he
  have h₁ : C * 2^k * log Y ^ k ≤ (Y : ℝ) ^ (b - a) :=
    (le_inv_mul_iff₀ (by positivity)).mp he
  calc
    _ ≤ C * (2 * log Y)^k * (Y : ℝ)^a := by
      gcongr; linarith
    _ = C * 2^k * log Y ^ k * (Y : ℝ)^a := by rw [mul_pow]; ring
    _ ≤ (Y : ℝ) ^ (b - a) * (Y : ℝ)^a :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by rw [← rpow_add hy', sub_add_cancel]

theorem floor_power_tendsto {β : ℝ} (hb : 0 < β) :
    Tendsto (fun Y : ℕ => ⌊(Y : ℝ) ^ β⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)

private theorem step_scale {α β C : ℝ} (ha : 0 ≤ α) (hb : 0 < β) (hb₁ : β < 1)
    (hgap : 1 + β * α < α + β * 2) (hc : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, let H := ⌊(Y : ℝ) ^ β⌋₊
      0 < H ∧ 10 * H < Y ∧
      C * Y * (1 + log Y)^7 * (H : ℝ)^α ≤ (Y : ℝ)^α * (H : ℝ)^2 := by
  filter_upwards [(floor_power_tendsto hb).eventually (eventually_gt_atTop 0),
    eventually_absorb_log hb₁ (show 0 < (11 : ℝ) by norm_num) 0,
    eventually_absorb_log hgap (show 0 < 4 * C by positivity) 7,
    eventually_gt_atTop (0 : ℕ)] with Y hh hs he hy
  let H := ⌊(Y : ℝ) ^ β⌋₊
  change 0 < H at hh
  have hy' : 0 < (Y : ℝ) := by positivity
  have hh' : (1 : ℝ) ≤ H := by exact_mod_cast hh
  have hle : (H : ℝ) ≤ (Y : ℝ)^β := Nat.floor_le (by positivity)
  have hu : (Y : ℝ)^β ≤ 2 * H := by
    have hlt : (Y : ℝ)^β < H + 1 := Nat.lt_floor_add_one _
    linarith
  simp only [pow_zero, mul_one, rpow_one] at hs
  refine ⟨hh, ?_, ?_⟩
  · exact_mod_cast (by linarith : 10 * (H : ℝ) < Y)
  · change C * Y * (1 + log Y)^7 * (H : ℝ)^α ≤ (Y : ℝ)^α * (H : ℝ)^2
    rw [rpow_add hy', rpow_one, rpow_mul hy'.le, rpow_add hy', rpow_mul hy'.le,
      rpow_two] at he
    have hal := rpow_le_rpow (Nat.cast_nonneg H) hle ha
    have hlog := log_natCast_nonneg Y
    calc
      _ ≤ C * Y * (1 + log Y)^7 * ((Y : ℝ)^β)^α :=
        mul_le_mul_of_nonneg_left hal (by positivity)
      _ = (4 * C * (1 + log Y)^7 * (Y * ((Y : ℝ)^β)^α)) / 4 := by ring
      _ ≤ (Y : ℝ)^α * ((Y : ℝ)^β)^2 / 4 := div_le_div_of_nonneg_right he (by norm_num)
      _ ≤ (Y : ℝ)^α * (2 * H : ℝ)^2 / 4 := by gcongr
      _ = _ := by ring

private theorem pack_step {Y H a h : ℕ} {B K : ℝ} (hH : 0 < H) (hY : 10 * H < Y)
    (ha : Y ≤ a) (hh : h ≤ H) (hB : 0 ≤ B)
    (hbudget : ∀ b L : ℕ, 9 * H < b → L ≤ 2 * Y →
      ((intervalExceptions b L (2 * H)).card : ℝ) * H ≤ K)
    (hlocal : ∀ b : ℕ, H ≤ b → ((intervalExceptions b H h).card : ℝ) ≤ B) :
    ((intervalExceptions a Y h).card : ℝ) * (H : ℝ)^2 ≤ K * B := by
  obtain ⟨T, ht, hs, hc⟩ := separated_cover (intervalExceptions a Y h) hH
  have hp := separated_cost (by omega : H ≤ a) hh ht hs
  have hk : (T.card : ℝ) * (H : ℝ)^2 ≤ K := by
    rw [pow_two, ← mul_assoc]
    have hp' : (T.card : ℝ) * H ≤ (intervalExceptions (a - H) (Y + H) (2 * H)).card := by
      exact_mod_cast hp
    exact (mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg H)).trans
      (hbudget (a - H) (Y + H) (by omega) (by omega))
  have hc' := count_from_cover (h := h) (fun n hn => (mem_filter.mp hn).2) hc
    (fun m hm => hlocal m (by have := (mem_Ico.mp (mem_filter.mp (ht hm)).1).1; omega))
  calc
    _ ≤ (T.card : ℝ) * B * (H : ℝ)^2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
    _ = (T.card : ℝ) * (H : ℝ)^2 * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk hB

/-- For small scales the trivial bound suffices. The second case accounts for the
cost of stopping the induction when the margin exceeds the new window length. -/
private theorem stopping_bound {α β : ℝ} (ha : 0 < α) (ha' : α < 1) (hb : 0 < β)
    {a Y h Y₀ : ℕ} (hstop : Y < Y₀ ∨ ⌊(Y : ℝ) ^ β⌋₊ < h) :
    ((intervalExceptions a Y h).card : ℝ) ≤
      (Y₀ + 1 : ℝ) * ((h : ℝ) + 1)^((1 - α) / β) * (Y : ℝ)^α := by
  have hy : (intervalExceptions a Y h).card ≤ Y := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [Nat.card_Ico]
    omega
  refine (Nat.cast_le.mpr hy).trans ?_
  by_cases h0 : Y = 0
  · subst Y
    simp [Real.zero_rpow ha.ne']
  have h₁ : (1 : ℝ) ≤ Y := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have hγ : 0 ≤ (1 - α) / β := div_nonneg (by linarith) hb.le
  have h₀ : (1 : ℝ) ≤ (Y₀ : ℝ) + 1 := by simp
  have hk := Real.one_le_rpow (show (1 : ℝ) ≤ (h : ℝ) + 1 by simp) hγ
  rcases hstop with ht | ht
  · have hlt : (Y : ℝ) < Y₀ := by exact_mod_cast ht
    calc
      _ ≤ (Y₀ : ℝ) + 1 := by linarith
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) hk).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h₁ ha.le))
  · have hYp : 0 < (Y : ℝ) := by positivity
    have hf : (Y : ℝ)^β < h := (Nat.floor_lt (by positivity)).mp ht
    calc
      (Y : ℝ) = ((Y : ℝ)^β)^((1 - α) / β) * (Y : ℝ)^α := by
        rw [← rpow_mul hYp.le, mul_div_cancel₀ _ hb.ne', ← rpow_add hYp, sub_add_cancel,
          rpow_one]
      _ ≤ ((h : ℝ) + 1)^((1 - α) / β) * (Y : ℝ)^α := by
        gcongr
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h₀)
        (by positivity)

/-- Strong induction on interval length, with one constant for every margin. -/
theorem uniformCount_of_blockBudget {α β : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hb : 0 < β) (hb₁ : β < 1) (hgap : 1 + β * α < α + β * 2)
    (budget : BlockBudget β) : UniformCount α ((1 - α) / β) := by
  obtain ⟨C, hC, hstep⟩ := budget
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp
    (hstep.and (step_scale ha.le hb hb₁ hgap hC))
  refine ⟨Y₀ + 1, by positivity, ?_⟩
  intro h Y
  induction Y using Nat.strong_induction_on with
  | ind Y ih =>
    intro a haY
    by_cases hstop : Y < Y₀ ∨ ⌊(Y : ℝ) ^ β⌋₊ < h
    · exact stopping_bound ha ha' hb hstop
    push Not at hstop
    let H := ⌊(Y : ℝ) ^ β⌋₊
    obtain ⟨hbudget, hscale⟩ := hY₀ Y hstop.1
    obtain ⟨hH, hY, hcontract⟩ := hscale
    change 0 < H at hH
    change 10 * H < Y at hY
    let A := ((Y₀ : ℝ) + 1) * ((h : ℝ) + 1)^((1 - α) / β)
    have hp := pack_step hH hY haY hstop.2 (by unfold A; positivity : 0 ≤ A * (H : ℝ)^α)
      hbudget (ih H (by omega))
    apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < (H : ℝ)^2 by positivity)).mp
    refine hp.trans ?_
    change C * Y * (1 + log Y)^7 * (A * (H : ℝ)^α) ≤ A * (Y : ℝ)^α * (H : ℝ)^2
    have hA : 0 ≤ A := by unfold A; positivity
    linarith only [mul_le_mul_of_nonneg_left hcontract hA]

/-- The allowed exponent range is exactly what is needed to approach four fifths. -/
theorem iteration_parameters {α : ℝ} (ha : 4 / 5 < α) (ha' : α < 1) :
    ∃ β s : ℝ, 0 < β ∧ β < 1 ∧ 2 < s ∧ s < 3 ∧
      β * (s + 1) * 2 < 1 ∧ 1 + β * α < α + β * 2 := by
  have hu : (1 - α) / (2 - α) < 1 / 6 := by
    rw [div_lt_iff₀ (by linarith : 0 < 2 - α)]
    linarith
  obtain ⟨β, hlo, hhi⟩ := exists_between hu
  have hb : 0 < β := (div_pos (by linarith : 0 < 1 - α) (by linarith : 0 < 2 - α)).trans hlo
  have hv : 2 < min (3 : ℝ) (1 / (2 * β) - 1) := by
    refine lt_min (by norm_num) ?_
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨s, hs, hs'⟩ := exists_between hv
  obtain ⟨hs₁, hs₂⟩ := lt_min_iff.mp hs'
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)] at hs₂
  rw [div_lt_iff₀ (by linarith : 0 < 2 - α)] at hlo
  exact ⟨β, s, hb, by linarith, hs, hs₁, by linarith, by linarith⟩

end LegendreConjecture.Erdos385
