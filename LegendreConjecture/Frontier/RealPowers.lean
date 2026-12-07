module

public import LegendreConjecture.Frontier.Oppermann
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-! Transfer from short intervals and finite Oppermann checks to consecutive real powers. -/

@[expose] public section

namespace LegendreConjecture

open Filter Set Topology

/-- A natural prime in a closed interval with real endpoints. -/
def PrimeIn (a b : ℝ) : Prop := ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Icc a b

/-- A prime in each sufficiently large left-facing interval of length `x ^ θ`. -/
def BackwardShortIntervals (θ : ℝ) : Prop := ∀ᶠ x : ℝ in atTop, PrimeIn (x - x ^ θ) x

/-- The fixed-coefficient right-facing bounds used in Fourier approaches on RH. -/
def SqrtLogShortIntervals (C X : ℝ) : Prop :=
  ∀ x : ℝ, X ≤ x → PrimeIn x (x + C * Real.sqrt x * Real.log x)

/-- A prime between consecutive real powers for every real base `x ≥ 1`. -/
def ConsecutiveRealPowers (α : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → PrimeIn (x ^ α) ((x + 1) ^ α)

/-- The open-interval form at positive integer bases. -/
def ConsecutiveIntegerPowers (α : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Ioo ((n : ℝ) ^ α) ((n + 1 : ℝ) ^ α)

theorem PrimeIn.mono {a b c d : ℝ} (h : PrimeIn a b) (ha : c ≤ a) (hb : b ≤ d) :
    PrimeIn c d := by
  obtain ⟨p, hp, hL, hU⟩ := h
  exact ⟨p, hp, ha.trans hL, hU.trans hb⟩

private theorem powers_interval_subset {x α β : ℝ}
    (hx : 1 ≤ x) (hβ : 0 < β) (hα : β ≤ α) :
    (x ^ (α / β)) ^ β = x ^ α ∧ (x ^ (α / β) + 1) ^ β ≤ (x + 1) ^ α := by
  have hx0 : 0 ≤ x := by linarith
  have hmul : α / β * β = α := div_mul_cancel₀ _ hβ.ne'
  have hone : 1 ≤ α / β := (le_div_iff₀ hβ).2 (by simpa using hα)
  refine ⟨by rw [← Real.rpow_mul hx0, hmul], ?_⟩
  calc
    (x ^ (α / β) + 1) ^ β ≤ ((x + 1) ^ (α / β)) ^ β := by
      apply Real.rpow_le_rpow (by positivity) _ hβ.le
      simpa using Real.add_rpow_le_rpow_add hx0 zero_le_one hone
    _ = (x + 1) ^ α := by rw [← Real.rpow_mul (by positivity), hmul]

/-- Increasing the exponent preserves the all-base, closed-interval theorem. -/
theorem consecutiveRealPowers_mono {α β : ℝ} (h : ConsecutiveRealPowers β)
    (hβ : 0 < β) (hα : β ≤ α) : ConsecutiveRealPowers α := by
  intro x hx
  obtain ⟨hleft, hright⟩ := powers_interval_subset hx hβ hα
  exact (h _ (Real.one_le_rpow hx (div_nonneg (hβ.le.trans hα) hβ.le))).mono hleft.ge hright

/-- A finite Oppermann prefix supplies the whole low range for real powers. -/
theorem prime_between_real_powers_of_oppermannThrough {N : ℕ} (h : OppermannThrough N)
    {x α : ℝ} (hx : 1 ≤ x) (hα : 2 ≤ α) (hN : x ^ (α / 2) < N) :
    PrimeIn (x ^ α) ((x + 1) ^ α) := by
  obtain ⟨hleft, hright⟩ := powers_interval_subset hx (by norm_num : (0 : ℝ) < 2) hα
  rw [Real.rpow_two] at hleft hright
  exact (show PrimeIn _ _ from prime_between_real_squares_of_oppermannThrough h
    (Real.one_le_rpow hx (by positivity)) hN).mono hleft.ge hright

/-- Glue the finite Oppermann range to an analytic theorem starting at the same cutoff. -/
theorem consecutiveRealPowers_of_oppermannThrough {N : ℕ} (h : OppermannThrough N)
    {α : ℝ} (hα : 2 ≤ α)
    (hTail : ∀ x : ℝ, 1 ≤ x → (N : ℝ) ≤ x ^ (α / 2) →
      PrimeIn (x ^ α) ((x + 1) ^ α)) : ConsecutiveRealPowers α := by
  intro x hx
  by_cases hN : x ^ (α / 2) < N
  · exact prime_between_real_powers_of_oppermannThrough h hx hα hN
  · exact hTail x hx (le_of_not_gt hN)

/-- A left interval of power length fits at the upper endpoint when `α (1 - θ) ≥ 1`.
At the square-root endpoint this geometry is already strong enough for square intervals. -/
theorem eventually_prime_between_real_powers_of_backward {θ α : ℝ}
    (h : BackwardShortIntervals θ) (hα : 1 < α) (hscale : α * θ ≤ α - 1) :
    ∀ᶠ x : ℝ in atTop, PrimeIn (x ^ α) ((x + 1) ^ α) := by
  have hlim : Tendsto (fun x : ℝ ↦ (x + 1) ^ α) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp
      (tendsto_atTop_mono (fun x : ℝ ↦ le_add_of_nonneg_right zero_le_one) tendsto_id)
  filter_upwards [hlim.eventually h, eventually_ge_atTop (1 : ℝ)] with x hw hx
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by positivity
  have hpow : ((x + 1) ^ α) ^ θ ≤ (x + 1) ^ (α - 1) := by
    rw [← Real.rpow_mul hx1.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hscale
  have hlo : x ^ α ≤ (x + 1) ^ α - (x + 1) ^ (α - 1) := by
    have hmono := Real.rpow_le_rpow hx0.le (show x ≤ x + 1 by linarith)
      (show 0 ≤ α - 1 by linarith)
    rw [show x ^ α = x ^ (α - 1) * x by rw [← Real.rpow_add_one hx0.ne', sub_add_cancel]]
    rw [show (x + 1) ^ α = (x + 1) ^ (α - 1) * (x + 1) by
      rw [← Real.rpow_add_one hx1.ne', sub_add_cancel]]
    linarith [mul_le_mul_of_nonneg_right hmono hx0.le]
  exact hw.mono (by linarith) le_rfl

/-- Closed intervals at exponent two give the open square-interval theorem at integer bases. -/
theorem exists_prime_between_squares_of_primeIn {n : ℕ}
    (h : PrimeIn ((n : ℝ) ^ 2) ((n + 1 : ℝ) ^ 2)) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  obtain ⟨p, hp, hL, hU⟩ := h
  have hl : n ^ 2 ≤ p := by exact_mod_cast hL
  have hu : p ≤ (n + 1) ^ 2 := by exact_mod_cast hU
  have hne (m : ℕ) : p ≠ m ^ 2 :=
    fun he ↦ Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (he ▸ hp)
  exact ⟨p, ⟨hl.lt_of_ne (hne n).symm, hu.lt_of_ne (hne (n + 1))⟩, hp⟩

theorem eventually_legendre_of_backward_sqrt (h : BackwardShortIntervals (1 / 2)) :
    EventuallyLegendre := by
  have hh := eventually_prime_between_real_powers_of_backward h
    (by norm_num : (1 : ℝ) < 2) (by norm_num)
  exact (tendsto_natCast_atTop_atTop.eventually hh).mono fun n hn ↦
    exists_prime_between_squares_of_primeIn (by simpa only [Real.rpow_two] using hn)

/-- O'Neill–Kirkby–Astra–Fable's limiting-exponent argument. The available exponent may
depend on the requested distance from two, and each theorem must cover every positive base. -/
theorem legendre_of_integer_powers_arbitrarily_close_to_two
    (h : ∀ ε : ℝ, 0 < ε → ∃ α : ℝ, 2 < α ∧ α < 2 + ε ∧ ConsecutiveIntegerPowers α) :
    LegendreConjecture := by
  intro n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let f := fun α : ℝ ↦ (n + 1 : ℝ) ^ α
  have hc : ContinuousAt f 2 := Real.continuousAt_const_rpow (by positivity)
  have hlim : f 2 < (n + 1 : ℝ) ^ 2 + 1 := by dsimp [f]; rw [Real.rpow_two]; linarith
  have hnear := hc.eventually_lt tendsto_const_nhds hlim
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨α, ha, haε, hα⟩ := h ε hε
  have hαball : dist α 2 < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha)]
    linarith
  obtain ⟨p, hp, hL, hU⟩ := hα n hn
  have hl : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ α := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn' ha.le
  have hu : (p : ℝ) < (n + 1 : ℝ) ^ 2 + 1 := hU.trans (hball hαball)
  have hu' : p < (n + 1) ^ 2 + 1 := by exact_mod_cast hu
  exact exists_prime_between_squares_of_primeIn ⟨p, hp, (hl.trans hL.le),
    by exact_mod_cast Nat.lt_succ_iff.mp hu'⟩

/-- For every fixed `α > 2` a square-root times logarithm interval fits eventually. -/
theorem eventually_prime_between_real_powers_of_sqrtLog {C X α : ℝ}
    (h : SqrtLogShortIntervals C X) (hα : 2 < α) :
    ∀ᶠ x : ℝ in atTop, PrimeIn (x ^ α) ((x + 1) ^ α) := by
  have ha : 0 < α := by linarith
  have he : 0 < α - 1 - α / 2 := by linarith
  have hlim := (isLittleO_log_rpow_atTop he).def
    (show 0 < (|C * α| + 1)⁻¹ by positivity)
  filter_upwards [(tendsto_rpow_atTop ha).eventually (eventually_ge_atTop X),
    hlim, eventually_ge_atTop (1 : ℝ)] with x hX hlog hx
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by positivity
  rw [Real.norm_of_nonneg (Real.log_nonneg hx), Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul] at hlog
  have hb := (le_div_iff₀ (by positivity : 0 < |C * α| + 1)).1 hlog
  have hcoeff : (C * α) * Real.log x ≤ x ^ (α - 1 - α / 2) := by
    calc
      _ ≤ Real.log x * (|C * α| + 1) := by
        rw [mul_comm (C * α)]
        exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (C * α)])
          (Real.log_nonneg hx)
      _ ≤ _ := hb
  have hwin : C * Real.sqrt (x ^ α) * Real.log (x ^ α) ≤ x ^ (α - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, Real.log_rpow hx0]
    rw [show α * (1 / 2 : ℝ) = α / 2 by ring]
    calc
      _ = (C * α * Real.log x) * x ^ (α / 2) := by ring
      _ ≤ x ^ (α - 1 - α / 2) * x ^ (α / 2) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0, sub_add_cancel]
  have hw : x ^ α + x ^ (α - 1) ≤ (x + 1) ^ α := by
    have hmono := Real.rpow_le_rpow hx0.le (show x ≤ x + 1 by linarith)
      (show 0 ≤ α - 1 by linarith)
    rw [show x ^ α = x ^ (α - 1) * x by rw [← Real.rpow_add_one hx0.ne', sub_add_cancel],
      show (x + 1) ^ α = (x + 1) ^ (α - 1) * (x + 1) by
        rw [← Real.rpow_add_one hx1.ne', sub_add_cancel]]
    linarith [mul_le_mul_of_nonneg_right hmono hx1.le]
  exact (h _ hX).mono le_rfl (by linarith)

/-- A fixed positive coefficient of `√x log x` gives a window wider than the next square
at every sufficiently large integer base. -/
theorem eventually_square_width_lt_sqrtLog {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      (n + 1 : ℝ) ^ 2 - (n : ℝ) ^ 2 < C * Real.sqrt ((n : ℝ) ^ 2) * Real.log ((n : ℝ) ^ 2) := by
  have hlim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_gt_atTop (2 / C)),
    eventually_ge_atTop (1 : ℕ)] with n hlog hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hc := (div_lt_iff₀ hC).1 hlog
  change 2 < Real.log (n : ℝ) * C at hc
  rw [Real.sqrt_sq (Nat.cast_nonneg n), Real.log_pow]
  push_cast
  nlinarith [mul_lt_mul_of_pos_right hc (show 0 < (n : ℝ) by linarith)]

end LegendreConjecture
