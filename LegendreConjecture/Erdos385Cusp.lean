module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The singular case in the sixth moment

The calculations are in coordinates a = x^(-1/2), b = y^(1/2).
For a stationary displacement, z is the velocity of a and s = z/a.
Cyclic differences of the three b coordinates give the coefficients c.
-/

@[expose] public section

namespace LegendreConjecture.Erdos385.SixthMoment

variable {a b d x y z u v w C B : ℝ}

theorem second_moment_ne_zero (h : x + y + z = 0) (h' : x * u + y * v + z * w = 0)
    (hx : x ≠ 0) (huv : u ≠ v) (huw : u ≠ w) :
    x * u ^ 2 + y * v ^ 2 + z * w ^ 2 ≠ 0 := by
  intro he
  apply mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr huv)) (sub_ne_zero.mpr huw)
  linear_combination he - (v + w) * h' + v * w * h

theorem cubic_identity (h : x + y + z = 0) (h' : x * u + y * v + z * w = 0)
    (hu : C * a * u = u - 1) (hv : C * b * v = v - 1) (hw : C * d * w = w - 1) :
    C * (x * a * u ^ 3 + y * b * v ^ 3 + z * d * w ^ 3) =
      (u + v + w - 1) * (x * u ^ 2 + y * v ^ 2 + z * w ^ 2) := by
  linear_combination x * u ^ 2 * hu + y * v ^ 2 * hv + z * w ^ 2 * hw +
    u * v * w * h - (u * v + v * w + w * u) * h'

theorem sum_eq_one_of_cubic_zero (h : x + y + z = 0) (h' : x * u + y * v + z * w = 0)
    (hx : x ≠ 0) (huv : u ≠ v) (huw : u ≠ w)
    (hu : C * a * u = u - 1) (hv : C * b * v = v - 1) (hw : C * d * w = w - 1)
    (hc : x * a * u ^ 3 + y * b * v ^ 3 + z * d * w ^ 3 = 0) :
    u + v + w = 1 := by
  have he := cubic_identity h h' hu hv hw
  rw [hc, mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right
    (second_moment_ne_zero h h' hx huv huw))

/-- The derivative of each b-coordinate on the singular locus agrees
with the required null velocity when the cubic vanishes. -/
theorem tangent_velocity (B : ℝ) (h : u + v + w = 1) :
    B * (u * v + v * w + w * u) * (3 + u) + B * (u * (u - 1) * (3 + u)) =
      B * (3 + u) * v * w := by
  linear_combination B * u * (3 + u) * h

private theorem signed_velocity_pos (hC : C ≠ 0) (ha : 0 < a)
    (hp : 0 < B * (3 + u)) (hu : C * a * u = u - 1) :
    0 < C * B * (u * (u - 1) * (3 + u)) := by
  have h₀ : u ≠ 0 := fun h₀ => by rw [h₀] at hu; norm_num at hu
  rw [← hu, show C * B * (u * (C * a * u) * (3 + u)) =
    C ^ 2 * a * u ^ 2 * (B * (3 + u)) by ring]
  exact mul_pos (by positivity) hp

theorem tangent_sum_ne_zero (hC : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hp : 0 < B * (3 + u)) (hq : 0 < B * (3 + v)) (hr : 0 < B * (3 + w))
    (hu : C * a * u = u - 1) (hv : C * b * v = v - 1) (hw : C * d * w = w - 1) :
    u * (u - 1) * (3 + u) + v * (v - 1) * (3 + v) + w * (w - 1) * (3 + w) ≠ 0 := by
  have h₁ := signed_velocity_pos hC ha hp hu
  have h₂ := signed_velocity_pos hC hb hq hv
  have h₃ := signed_velocity_pos hC hd hr hw
  have h := add_pos (add_pos h₁ h₂) h₃
  rw [← mul_add, ← mul_add] at h
  exact right_ne_zero_of_mul h.ne'

end LegendreConjecture.Erdos385.SixthMoment
