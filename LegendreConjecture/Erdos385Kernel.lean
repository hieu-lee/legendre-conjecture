module

public import LegendreConjecture.Erdos385Cusp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Null vectors of the Hessian in the six-variable trace -/

@[expose] public section

namespace LegendreConjecture.Erdos385.SixthMoment

/-- The three a coordinates are a,b,d. The three b coordinates are p,q,r.
The relative a velocities are u,v,w and the absolute b velocities are i,j,k.
The equations are the differentials of the six components of the gradient. -/
structure Stationary (a b d p q r u v w i j k : ℝ) : Prop where
  ab : a ≠ b
  bd : b ≠ d
  da : d ≠ a
  pq : p ≠ q
  qr : q ≠ r
  rp : r ≠ p
  p₀ : 0 < p
  q₀ : 0 < q
  r₀ : 0 < r
  da₁ : i - k = -3 * (p - r) * u
  da₂ : j - i = -3 * (q - p) * v
  da₃ : k - j = -3 * (r - q) * w
  db₁ : (a - b) * i = p * (a * u - b * v)
  db₂ : (b - d) * j = q * (b * v - d * w)
  db₃ : (d - a) * k = r * (d * w - a * u)

variable {a b d p q r u v w i j k : ℝ}

namespace Stationary

variable (h : Stationary a b d p q r u v w i j k)

include h

theorem relative_plane :
    (p - r) * u + (q - p) * v + (r - q) * w = 0 := by
  linear_combination (h.da₁ + h.da₂ + h.da₃) / 3

theorem absolute_plane :
    (p - r) * (a * u) + (q - p) * (b * v) + (r - q) * (d * w) = 0 := by
  linear_combination (a * h.da₁ + b * h.da₂ + d * h.da₃ - h.db₁ - h.db₂ - h.db₃) / 4

/-- One component difference already determines whether the vector vanishes. -/
theorem zero_of_equal (he : a * u = b * v) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ i = 0 ∧ j = 0 ∧ k = 0 := by
  have hf : b * v = d * w := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.qr)
    linear_combination h.absolute_plane - (p - r) * he
  have hi : i = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.ab)
    rw [h.db₁, he, sub_self, mul_zero, mul_zero]
  have hj : j = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.bd)
    rw [h.db₂, hf, sub_self, mul_zero, mul_zero]
  have hk : k = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.da)
    rw [h.db₃, he, hf, sub_self, mul_zero, mul_zero]
  refine ⟨?_, ?_, ?_, hi, hj, hk⟩
  · apply (mul_eq_zero.mp (show -3 * (p - r) * u = 0 by
      rw [← h.da₁, hi, hk, sub_self])).resolve_left
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr h.rp.symm)
  · apply (mul_eq_zero.mp (show -3 * (q - p) * v = 0 by
      rw [← h.da₂, hj, hi, sub_self])).resolve_left
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr h.pq.symm)
  · apply (mul_eq_zero.mp (show -3 * (r - q) * w = 0 by
      rw [← h.da₃, hk, hj, sub_self])).resolve_left
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr h.qr.symm)

theorem affine (hne : a * u ≠ b * v) :
    ∃ C E : ℝ, u = C * (a * u) + E ∧ v = C * (b * v) + E ∧ w = C * (d * w) + E := by
  let C := (u - v) / (a * u - b * v)
  let E := u - C * (a * u)
  have hu : u = C * (a * u) + E := by unfold E; ring
  have hv : v = C * (b * v) + E := by
    have hh : C * (a * u - b * v) = u - v := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    unfold E
    linear_combination hh
  refine ⟨C, E, hu, hv, ?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.qr.symm)
  linear_combination h.relative_plane - C * h.absolute_plane - (p - r) * hu - (q - p) * hv

theorem normalization (hne : a * u ≠ b * v) :
    ∃ C E : ℝ, C ≠ 0 ∧ E ≠ 0 ∧
        C * a * (u / E) = u / E - 1 ∧ C * b * (v / E) = v / E - 1 ∧
        C * d * (w / E) = w / E - 1 := by
  obtain ⟨C, E, hu, hv, hw⟩ := h.affine hne
  have hC : C ≠ 0 := by
    rintro rfl
    simp only [zero_mul, zero_add] at hu hv hw
    have hi : i = p * E := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h.ab)
      rw [h.db₁, hu, hv]
      ring
    have hj : j = q * E := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h.bd)
      rw [h.db₂, hv, hw]
      ring
    have he : E = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h.pq.symm)
      linear_combination (h.da₂ - hj + hi - 3 * (q - p) * hv) / 4
    exact hne (by rw [hu, hv, he, mul_zero, mul_zero])
  have hE : E ≠ 0 := by
    intro he
    have hzero {t y : ℝ} (hy : y = C * (t * y) + E) (h' : y ≠ 0) : C * t = 1 := by
      apply mul_right_cancel₀ h'
      linear_combination -hy - he
    have h₁ : u = 0 ∨ v = 0 := by
      by_contra! hh
      exact h.ab (mul_left_cancel₀ hC ((hzero hu hh.1).trans (hzero hv hh.2).symm))
    have h₂ : w = 0 := by
      by_contra ht
      have htu : u = 0 := by
        by_contra h'
        exact h.da (mul_left_cancel₀ hC ((hzero hw ht).trans (hzero hu h').symm))
      have htv : v = 0 := by
        by_contra h'
        exact h.bd (mul_left_cancel₀ hC ((hzero hv h').trans (hzero hw ht).symm))
      exact hne (by rw [htu, htv, mul_zero, mul_zero])
    have hs := h.relative_plane
    rcases h₁ with h₁ | h₁
    · rw [h₁, h₂, mul_zero, mul_zero, zero_add, add_zero] at hs
      have hv₀ := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr h.pq.symm)
      exact hne (by rw [h₁, hv₀, mul_zero, mul_zero])
    · rw [h₁, h₂, mul_zero, mul_zero, add_zero, add_zero] at hs
      have hu₀ := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr h.rp.symm)
      exact hne (by rw [h₁, hu₀, mul_zero, mul_zero])
  refine ⟨C, E, hC, hE, ?_, ?_, ?_⟩
  · field_simp
    linear_combination -hu
  · field_simp
    linear_combination -hv
  · field_simp
    linear_combination -hw

omit h in
private theorem speed {C E : ℝ} (hE : E ≠ 0) (hab : a ≠ b)
    (hu : C * a * (u / E) = u / E - 1) (hv : C * b * (v / E) = v / E - 1)
    (hi : (a - b) * i = p * (a * u - b * v)) :
    i / E = p * (u / E) * (v / E) := by
  have he : a * (u / E) - b * (v / E) = (a - b) * (u / E) * (v / E) := by
    linear_combination a * (u / E) * hv - b * (v / E) * hu
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  calc
    _ = p * (a * (u / E) - b * (v / E)) := by
      field_simp
      exact hi
    _ = _ := by rw [he]; ring

omit h in
private theorem ratio_eq {C E : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hu : C * a * (u / E) = u / E - 1) (h₁ : i / E = p * (u / E) * (v / E))
    (h₂ : k / E = r * (w / E) * (u / E)) (he : i - k = -3 * (p - r) * u) :
    (3 + v / E) / r = (3 + w / E) / p := by
  have hu' : u / E ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  apply (div_eq_div_iff hr.ne' hp.ne').mpr
  apply mul_left_cancel₀ hu'
  have hd : i / E - k / E = -3 * (p - r) * (u / E) := by
    rw [← sub_div, he, mul_div_assoc]
  linear_combination hd - h₁ + h₂

theorem parameterize {C E : ℝ} (hE : E ≠ 0)
    (hu : C * a * (u / E) = u / E - 1) (hv : C * b * (v / E) = v / E - 1)
    (hw : C * d * (w / E) = w / E - 1) :
    ∃ B : ℝ, p = B * (3 + w / E) ∧ q = B * (3 + u / E) ∧ r = B * (3 + v / E) := by
  have hi := speed hE h.ab hu hv h.db₁
  have hj := speed hE h.bd hv hw h.db₂
  have hk := speed hE h.da hw hu h.db₃
  have h₁ := ratio_eq h.p₀ h.r₀ hu hi hk h.da₁
  have h₂ := ratio_eq h.q₀ h.p₀ hv hj hi h.da₂
  let t := (3 + w / E) / p
  have hp : 3 + w / E = t * p := (div_eq_iff h.p₀.ne').mp rfl
  have hq : 3 + u / E = t * q := (div_eq_iff h.q₀.ne').mp h₂.symm
  have hr : 3 + v / E = t * r := (div_eq_iff h.r₀.ne').mp h₁
  have ht : t ≠ 0 := by
    intro ht
    rw [ht, zero_mul] at hp hq
    have he : u / E = w / E := by linarith only [hp, hq]
    have hn : C * (w / E) ≠ 0 := by
      intro hn
      rw [mul_right_comm, hn, zero_mul] at hw
      linarith only [hp, hw]
    apply h.da
    apply mul_left_cancel₀ hn
    rw [he] at hu
    linear_combination hw - hu
  exact ⟨t⁻¹, by rw [hp, inv_mul_cancel_left₀ ht], by rw [hq, inv_mul_cancel_left₀ ht],
    by rw [hr, inv_mul_cancel_left₀ ht]⟩

/-- At a cubic degeneracy, the normalized singular parametrization has
coordinate sum one and the derivative of that sum along the tangent is nonzero. -/
theorem cubic_zero_forces_transversality (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hne : a * u ≠ b * v)
    (hc : (p - r) * a * u ^ 3 + (q - p) * b * v ^ 3 + (r - q) * d * w ^ 3 = 0) :
    ∃ C E B : ℝ, C ≠ 0 ∧ E ≠ 0 ∧
      C * a * (u / E) = u / E - 1 ∧ C * b * (v / E) = v / E - 1 ∧
      C * d * (w / E) = w / E - 1 ∧
      p = B * (3 + w / E) ∧ q = B * (3 + u / E) ∧ r = B * (3 + v / E) ∧
      u / E + v / E + w / E = 1 ∧
      (u / E) * (u / E - 1) * (3 + u / E) + (v / E) * (v / E - 1) * (3 + v / E) +
        (w / E) * (w / E - 1) * (3 + w / E) ≠ 0 := by
  obtain ⟨C, E, hC, hE, hu, hv, hw⟩ := h.normalization hne
  obtain ⟨B, hp, hq, hr⟩ := h.parameterize hE hu hv hw
  refine ⟨C, E, B, hC, hE, hu, hv, hw, hp, hq, hr, ?_,
    tangent_sum_ne_zero hC ha hb hd (B := B) (hq ▸ h.q₀) (hr ▸ h.r₀) (hp ▸ h.p₀) hu hv hw⟩
  have huv : u / E ≠ v / E := fun h' => h.qr (by rw [hq, hr, h'])
  have huw : u / E ≠ w / E := fun h' => h.pq (by rw [hp, hq, h'])
  have ht : (p - r) * (u / E) + (q - p) * (v / E) + (r - q) * (w / E) = 0 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div,
      h.relative_plane, zero_div]
  apply sum_eq_one_of_cubic_zero (by ring) ht (sub_ne_zero.mpr h.rp.symm) huv huw hu hv hw
  rw [div_pow, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div, ← add_div, hc, zero_div]

end Stationary

end LegendreConjecture.Erdos385.SixthMoment
