module

public import LegendreConjecture.Frontier.RealPowers
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-! From a short-interval prime number theorem for `ψ` to an actual prime witness. -/

@[expose] public section

namespace LegendreConjecture

open Filter Set Topology

/-- The uniform-in-location short interval asymptotic for a fixed power length. -/
def ShortIntervalPNT (θ : ℝ) : Prop :=
  Tendsto (fun x : ℝ ↦ (Chebyshev.psi (x + x ^ θ) - Chebyshev.psi x) / x ^ θ)
    atTop (𝓝 1)

/-- The all-interval asymptotic regime of Guth–Maynard, Corollary 1.3 and its proof in §13. -/
def GuthMaynardShortIntervalPNT : Prop :=
  ∀ θ : ℝ, 17 / 30 < θ → θ ≤ 99 / 100 → ShortIntervalPNT θ

/-- A positive main term at power length strictly greater than `√x` dominates the
contribution of higher prime powers using Mathlib's global `ψ - θ` bound. -/
theorem eventually_prime_in_forward_of_shortIntervalPNT {θ : ℝ}
    (hθ : 1 / 2 < θ) (hθ1 : θ ≤ 1) (h : ShortIntervalPNT θ) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Ioc x (x + x ^ θ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hθ)).eventually
    (eventually_gt_atTop (2 * max C 0 * Real.sqrt 2))
  filter_upwards [h.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
    hlim, eventually_ge_atTop (1 : ℝ)] with x hx hratio hx1
  have hx0 : 0 < x := by linarith
  have hwidth : x ^ θ ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hθ1
  have hhalf : x ^ θ / 2 < Chebyshev.psi (x + x ^ θ) - Chebyshev.psi x := by
    have hh := (lt_div_iff₀ (Real.rpow_pos_of_pos hx0 θ)).1 hx
    linarith
  have hpow : 2 * max C 0 * Real.sqrt 2 * Real.sqrt x < x ^ θ := by
    change 2 * max C 0 * Real.sqrt 2 < x ^ (θ - 1 / 2) at hratio
    rw [Real.rpow_sub hx0, ← Real.sqrt_eq_rpow] at hratio
    exact (lt_div_iff₀ (Real.sqrt_pos_of_pos hx0)).1 hratio
  have hsqrt : Real.sqrt (x + x ^ θ) ≤ Real.sqrt 2 * Real.sqrt x := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hprimepowers : Chebyshev.psi (x + x ^ θ) - Chebyshev.theta (x + x ^ θ) <
      x ^ θ / 2 := by
    calc
      _ ≤ C * Real.sqrt (x + x ^ θ) := hC _
      _ ≤ max C 0 * Real.sqrt (x + x ^ θ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max C 0 * (Real.sqrt 2 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hsqrt (le_max_right _ _)
      _ < _ := by linarith [hpow]
  exact Chebyshev.exists_prime_of_theta_lt (by linarith [Chebyshev.theta_le_psi x])

theorem eventually_prime_in_forward_of_guthMaynard (h : GuthMaynardShortIntervalPNT)
    {θ : ℝ} (hθ : 17 / 30 < θ) (hθ1 : θ ≤ 99 / 100) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Ioc x (x + x ^ θ) :=
  eventually_prime_in_forward_of_shortIntervalPNT (by linarith) (by linarith) (h θ hθ hθ1)

end LegendreConjecture
