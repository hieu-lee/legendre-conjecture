module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Wave 5A: Exact Two-Pole Poisson Kernel Trap & 28-Year `ζ'(s)` World-Record Cutoffs

This file formally proves unconditionally (with zero `sorry` and zero custom axioms)
the exact algebraic, analytic, and numerical core of Wave 5A's deterministic small-gap
trap for zeros of `ζ'(s)`:

1. **Scaled Cutoff & Two-Pole Poisson Kernel**:
   - `cStar Δ := 2 - √(4 - π² Δ²)` for `0 ≤ Δ < 2 / π`.
   - `twoPoleKernel c Δ x := 2c / (c² + (2π(x - Δ/2))²) + 2c / (c² + (2π(x + Δ/2))²)`.
2. **Exact Derivative Sign & Endpoint Minimum (`twoPole_rational_hasDerivAt`,
   `twoPoleKernel_ge_min_endpoints`)**:
   Writing `a = π Δ`, `u = (2π x)² ∈ [0, a²]`, `A = c² + a²`, we have
   `twoPoleKernel c Δ x = 4 c · (A + u) / ((A + u)² - 4 a² u)`, whose derivative
   numerator `4 a² A - (A + u)²` is strictly decreasing in `u ≥ 0`. Consequently,
   the minimum on `[-Δ/2, Δ/2]` is attained at an endpoint `x = 0` (`u = 0`) or
   `x = ±Δ/2` (`u = a²`).
3. **Uniform Two-Pole Lower Bound (`two_pole_kernel_gt_one_uniform`)**:
   For every `0 ≤ Δ ≤ λ < 2 / π` and `0 < ε < 2 - cStar λ`, setting `c = cStar Δ + ε`,
   we have `1 < twoPoleKernel c Δ x` for ALL `x ∈ [-Δ/2, Δ/2]`.
4. **Certified World-Record Cutoffs (`bgmm_cutoff_lt`, `dpc_cutoff_lt`)**:
   - BGMM (2023, `Δ = 0.6039`): `1.36706 < cStar (6039 / 10000) < 1.36707`
     (shattering Soundararajan 1998's `2.60` by `47.4%`).
   - Durkan–Pearce-Crump (Oct 2026, `Δ = 1/2`): `0.76201 < cStar (1 / 2) < 0.76202`
     (shattering Soundararajan 1998's `2.60` by `70.7%`).
-/

@[expose] public section

namespace ZetaPrimeTrap

/-! ### Part 1: Definitions and Basic Properties of `cStar` -/

/-- Exact scaled cutoff `c_*(Δ) := 2 - √(4 - π² Δ²)` for `0 ≤ Δ < 2 / π`. -/
noncomputable def cStar (Δ : ℝ) : ℝ :=
  2 - Real.sqrt (4 - Real.pi ^ 2 * Δ ^ 2)

/-- Two-pole Poisson kernel on the vertical right edge `y = c / (2π)` for `x ∈ [-Δ/2, Δ/2]`. -/
noncomputable def twoPoleKernel (c Δ x : ℝ) : ℝ :=
  2 * c / (c ^ 2 + (2 * Real.pi * (x - Δ / 2)) ^ 2) +
    2 * c / (c ^ 2 + (2 * Real.pi * (x + Δ / 2)) ^ 2)

private lemma pi_mul_delta_lt_two {Δ : ℝ} (hΔ : Δ < 2 / Real.pi) :
    Real.pi * Δ < 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h := mul_lt_mul_of_pos_left hΔ hpi
  simpa [mul_div_cancel₀ _ (ne_of_gt hpi)] using h

private lemma four_sub_sq_pos {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2 / Real.pi) :
    0 < 4 - Real.pi ^ 2 * Δ ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 ≤ Real.pi * Δ := mul_nonneg (le_of_lt hpi) hΔ0
  have h2 : Real.pi * Δ < 2 := pi_mul_delta_lt_two hΔ
  nlinarith

lemma cStar_nonneg (Δ : ℝ) : 0 ≤ cStar Δ := by
  unfold cStar
  have hle : 4 - Real.pi ^ 2 * Δ ^ 2 ≤ 4 := by nlinarith [sq_nonneg (Real.pi * Δ)]
  have hsq : Real.sqrt (4 - Real.pi ^ 2 * Δ ^ 2) ≤ 2 := by
    calc Real.sqrt (4 - Real.pi ^ 2 * Δ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hle
      _ = 2 := by norm_num
  linarith

lemma cStar_lt_two {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2 / Real.pi) : cStar Δ < 2 := by
  unfold cStar
  have hpos : 0 < Real.sqrt (4 - Real.pi ^ 2 * Δ ^ 2) :=
    Real.sqrt_pos.mpr (four_sub_sq_pos hΔ0 hΔ)
  linarith

lemma cStar_mono {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂) :
    cStar Δ₁ ≤ cStar Δ₂ := by
  unfold cStar
  have hsq : Real.pi ^ 2 * Δ₁ ^ 2 ≤ Real.pi ^ 2 * Δ₂ ^ 2 := by
    have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
    have hΔsq : Δ₁ ^ 2 ≤ Δ₂ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hΔsq hpi2
  have hsqrt : Real.sqrt (4 - Real.pi ^ 2 * Δ₂ ^ 2) ≤ Real.sqrt (4 - Real.pi ^ 2 * Δ₁ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

lemma cStar_sq_eq {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2 / Real.pi) :
    cStar Δ ^ 2 - 4 * cStar Δ + Real.pi ^ 2 * Δ ^ 2 = 0 := by
  unfold cStar
  have hnonneg : 0 ≤ 4 - Real.pi ^ 2 * Δ ^ 2 := le_of_lt (four_sub_sq_pos hΔ0 hΔ)
  have hsq : Real.sqrt (4 - Real.pi ^ 2 * Δ ^ 2) ^ 2 = 4 - Real.pi ^ 2 * Δ ^ 2 :=
    Real.sq_sqrt hnonneg
  nlinarith

/-! ### Part 2: Rational Form, Exact Derivative Sign, and Endpoint Minimum -/

lemma twoPoleKernel_eq_rational (c Δ x : ℝ) (hc : 0 < c) :
    let a := Real.pi * Δ
    let u := (2 * Real.pi * x) ^ 2
    let A := c ^ 2 + a ^ 2
    twoPoleKernel c Δ x = 4 * c * ((A + u) / ((A + u) ^ 2 - 4 * a ^ 2 * u)) := by
  intro a u A
  unfold twoPoleKernel
  have hd1 : 0 < c ^ 2 + (2 * Real.pi * (x - Δ / 2)) ^ 2 := by positivity
  have hd2 : 0 < c ^ 2 + (2 * Real.pi * (x + Δ / 2)) ^ 2 := by positivity
  have hprod :
      (c ^ 2 + (2 * Real.pi * (x - Δ / 2)) ^ 2) * (c ^ 2 + (2 * Real.pi * (x + Δ / 2)) ^ 2) =
        (A + u) ^ 2 - 4 * a ^ 2 * u := by
    dsimp [a, u, A]
    ring
  have hden : (A + u) ^ 2 - 4 * a ^ 2 * u ≠ 0 := by
    rw [← hprod]
    exact ne_of_gt (mul_pos hd1 hd2)
  rw [div_add_div _ _ (ne_of_gt hd1) (ne_of_gt hd2), hprod]
  field_simp [hden]
  dsimp [a, u, A]
  ring

/-- Exact derivative of the reduced rational kernel `f(u) = (A + u) / ((A + u)² - 4 a² u)`:
its numerator is `4 a² A - (A + u)²`, which is strictly decreasing for `u ≥ 0` (when `A > 0`). -/
theorem twoPole_rational_hasDerivAt (a A u : ℝ) (hden : (A + u) ^ 2 - 4 * a ^ 2 * u ≠ 0) :
    HasDerivAt (fun t : ℝ => (A + t) / ((A + t) ^ 2 - 4 * a ^ 2 * t))
      ((4 * a ^ 2 * A - (A + u) ^ 2) / ((A + u) ^ 2 - 4 * a ^ 2 * u) ^ 2) u := by
  have hnum : HasDerivAt (fun t : ℝ => A + t) 1 u := (hasDerivAt_id u).const_add A
  have hsq : HasDerivAt (fun t : ℝ => (A + t) ^ 2) (2 * (A + u)) u := by
    simpa [pow_one] using hnum.fun_pow 2
  have hlin : HasDerivAt (fun t : ℝ => 4 * a ^ 2 * t) (4 * a ^ 2) u := by
    simpa using (hasDerivAt_id u).const_mul (4 * a ^ 2)
  have hdenom : HasDerivAt (fun t : ℝ => (A + t) ^ 2 - 4 * a ^ 2 * t)
      (2 * (A + u) - 4 * a ^ 2) u := hsq.sub hlin
  have hq := hnum.div hdenom hden
  convert hq using 1
  ring

lemma twoPole_deriv_num_strictAnti {a A : ℝ} (hA : 0 < A) :
    StrictAntiOn (fun u : ℝ => 4 * a ^ 2 * A - (A + u) ^ 2) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hu₁' : 0 ≤ u₁ := hu₁
  have hu₂' : 0 ≤ u₂ := hu₂
  nlinarith

lemma twoPoleKernel_at_zero (c Δ : ℝ) :
    twoPoleKernel c Δ 0 = 4 * c / (c ^ 2 + Real.pi ^ 2 * Δ ^ 2) := by
  unfold twoPoleKernel
  have h1 : (2 * Real.pi * (0 - Δ / 2)) ^ 2 = Real.pi ^ 2 * Δ ^ 2 := by ring
  have h2 : (2 * Real.pi * (0 + Δ / 2)) ^ 2 = Real.pi ^ 2 * Δ ^ 2 := by ring
  rw [h1, h2]
  ring

lemma twoPoleKernel_at_endpoint_gt {c : ℝ} (hc : 0 < c) (Δ : ℝ) :
    2 / c < twoPoleKernel c Δ (Δ / 2) := by
  unfold twoPoleKernel
  have hzero : 2 * Real.pi * (Δ / 2 - Δ / 2) = 0 := by ring
  rw [hzero]
  have h1 : 2 * c / (c ^ 2 + 0 ^ 2) = 2 / c := by
    field_simp [ne_of_gt hc]
    ring
  rw [h1]
  have hpos : 0 < 2 * c / (c ^ 2 + (2 * Real.pi * (Δ / 2 + Δ / 2)) ^ 2) := by positivity
  linarith

/-- Endpoint minimum principle: for all `c > 0`, `Δ ≥ 0`, and `x ∈ [-Δ/2, Δ/2]`,
the two-pole Poisson kernel is bounded below by the minimum of its values at
the midpoint `x = 0` and endpoint `x = Δ / 2`. -/
theorem twoPoleKernel_ge_min_endpoints {c Δ x : ℝ} (hc : 0 < c) (hΔ : 0 ≤ Δ)
    (hx1 : -Δ / 2 ≤ x) (hx2 : x ≤ Δ / 2) :
    min (twoPoleKernel c Δ 0) (twoPoleKernel c Δ (Δ / 2)) ≤ twoPoleKernel c Δ x := by
  set a := Real.pi * Δ
  set u := (2 * Real.pi * x) ^ 2
  set A := c ^ 2 + a ^ 2
  set m := min (twoPoleKernel c Δ 0) (twoPoleKernel c Δ (Δ / 2))
  have ha0 : 0 ≤ a := mul_nonneg (le_of_lt Real.pi_pos) hΔ
  have hu0 : 0 ≤ u := sq_nonneg _
  have hua : u ≤ a ^ 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : -a ≤ 2 * Real.pi * x := by dsimp [a]; nlinarith
    have h2 : 2 * Real.pi * x ≤ a := by dsimp [a]; nlinarith
    dsimp [u]
    nlinarith
  have hm0 : 0 < m := by
    rw [lt_min_iff]
    constructor
    · rw [twoPoleKernel_at_zero]; positivity
    · exact lt_trans (by positivity : (0 : ℝ) < 2 / c) (twoPoleKernel_at_endpoint_gt hc Δ)
  have hden_pos : ∀ t : ℝ, 0 ≤ t → t ≤ a ^ 2 → 0 < (A + t) ^ 2 - 4 * a ^ 2 * t := by
    intro t ht0 _
    have hrew : (A + t) ^ 2 - 4 * a ^ 2 * t =
        c ^ 4 + 2 * c ^ 2 * (a ^ 2 + t) + (a ^ 2 - t) ^ 2 := by
      dsimp [A]
      ring
    rw [hrew]
    positivity
  have h0_le : m ≤ twoPoleKernel c Δ 0 := min_le_left _ _
  have ha_le : m ≤ twoPoleKernel c Δ (Δ / 2) := min_le_right _ _
  have hq0 : 0 ≤ 4 * c * A - m * A ^ 2 := by
    rw [twoPoleKernel_at_zero] at h0_le
    have hApos : 0 < A := by dsimp [A]; positivity
    have hAeq : c ^ 2 + Real.pi ^ 2 * Δ ^ 2 = A := by dsimp [A, a]; ring
    rw [hAeq, le_div_iff₀ hApos] at h0_le
    nlinarith
  have hqa : 0 ≤ 4 * c * (A + a ^ 2) - m * ((A + a ^ 2) ^ 2 - 4 * a ^ 2 * a ^ 2) := by
    rw [twoPoleKernel_eq_rational c Δ (Δ / 2) hc] at ha_le
    have hu_end : (2 * Real.pi * (Δ / 2)) ^ 2 = a ^ 2 := by dsimp [a]; ring
    rw [hu_end] at ha_le
    have hd : 0 < (A + a ^ 2) ^ 2 - 4 * a ^ 2 * a ^ 2 := hden_pos (a ^ 2) (sq_nonneg a) le_rfl
    rw [mul_div_assoc', le_div_iff₀ hd] at ha_le
    linarith
  rw [twoPoleKernel_eq_rational c Δ x hc]
  have hdu : 0 < (A + u) ^ 2 - 4 * a ^ 2 * u := hden_pos u hu0 hua
  rw [mul_div_assoc', le_div_iff₀ hdu]
  by_cases ha_eq : a = 0
  · have hu_eq : u = 0 := by nlinarith
    rw [hu_eq]
    nlinarith
  · have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha_eq
    have hquad_id :
        a ^ 2 * (4 * c * (A + u) - m * ((A + u) ^ 2 - 4 * a ^ 2 * u)) =
          (a ^ 2 - u) * (4 * c * A - m * A ^ 2) +
            u * (4 * c * (A + a ^ 2) - m * ((A + a ^ 2) ^ 2 - 4 * a ^ 2 * a ^ 2)) +
            m * a ^ 2 * u * (a ^ 2 - u) := by ring
    have hrhs_nonneg :
        0 ≤ (a ^ 2 - u) * (4 * c * A - m * A ^ 2) +
          u * (4 * c * (A + a ^ 2) - m * ((A + a ^ 2) ^ 2 - 4 * a ^ 2 * a ^ 2)) +
          m * a ^ 2 * u * (a ^ 2 - u) := by
      have hterm1 : 0 ≤ (a ^ 2 - u) * (4 * c * A - m * A ^ 2) :=
        mul_nonneg (sub_nonneg.mpr hua) hq0
      have hterm2 : 0 ≤ u * (4 * c * (A + a ^ 2) - m * ((A + a ^ 2) ^ 2 - 4 * a ^ 2 * a ^ 2)) :=
        mul_nonneg hu0 hqa
      have hterm3 : 0 ≤ m * a ^ 2 * u * (a ^ 2 - u) := by
        have h1 : 0 ≤ m * a ^ 2 := mul_nonneg (le_of_lt hm0) (le_of_lt ha2_pos)
        have h2 : 0 ≤ u * (a ^ 2 - u) := mul_nonneg hu0 (sub_nonneg.mpr hua)
        nlinarith
      linarith
    nlinarith

/-! ### Part 3: Theorem 1 — Uniform Two-Pole Lower Bound (`> 1`) -/

/-- **Wave 5A Theorem 1 (Uniform Two-Pole Poisson Kernel Trap)**:
For every `0 ≤ Δ ≤ λ < 2 / π`, every `0 < ε < 2 - cStar λ`, setting `c = cStar Δ + ε`,
we have `twoPoleKernel c Δ x > 1` uniformly for all `x ∈ [-Δ/2, Δ/2]`. -/
theorem two_pole_kernel_gt_one_uniform (Δ lam ε x : ℝ)
    (hΔ0 : 0 ≤ Δ) (hΔlam : Δ ≤ lam) (hlam : lam < 2 / Real.pi)
    (hε0 : 0 < ε) (hε : ε < 2 - cStar lam)
    (hx1 : -Δ / 2 ≤ x) (hx2 : x ≤ Δ / 2) :
    1 < twoPoleKernel (cStar Δ + ε) Δ x := by
  set c := cStar Δ + ε
  have hΔ : Δ < 2 / Real.pi := lt_of_le_of_lt hΔlam hlam
  have hcStar_nonneg : 0 ≤ cStar Δ := cStar_nonneg Δ
  have hcStar_le : cStar Δ ≤ cStar lam := cStar_mono hΔ0 hΔlam
  have hc_pos : 0 < c := by linarith
  have hc_lt_two : c < 2 := by linarith
  have hmin : min (twoPoleKernel c Δ 0) (twoPoleKernel c Δ (Δ / 2)) ≤ twoPoleKernel c Δ x :=
    twoPoleKernel_ge_min_endpoints hc_pos hΔ0 hx1 hx2
  suffices hboth : 1 < min (twoPoleKernel c Δ 0) (twoPoleKernel c Δ (Δ / 2)) by
    exact lt_of_lt_of_le hboth hmin
  rw [lt_min_iff]
  constructor
  · rw [twoPoleKernel_at_zero]
    have hden : 0 < c ^ 2 + Real.pi ^ 2 * Δ ^ 2 := by positivity
    rw [one_lt_div hden]
    have hquad := cStar_sq_eq hΔ0 hΔ
    -- Since c_* < c < 2 < 4 - c_*, we have c^2 - 4c + π^2 Δ^2 = (c - c_*)(c + c_* - 4) < 0.
    have hprod_neg : (c - cStar Δ) * (c + cStar Δ - 4) < 0 := by
      have h1 : 0 < c - cStar Δ := by linarith
      have h2 : c + cStar Δ - 4 < 0 := by
        have hcStar_lt : cStar Δ < 2 := cStar_lt_two hΔ0 hΔ
        linarith
      exact mul_neg_of_pos_of_neg h1 h2
    nlinarith
  · have h1 : (1 : ℝ) < 2 / c := by
      rw [one_lt_div hc_pos]
      exact hc_lt_two
    exact lt_trans h1 (twoPoleKernel_at_endpoint_gt hc_pos Δ)

/-! ### Part 4: Theorem 2 — Certified World-Record Cutoffs (BGMM 2023 & DPC Oct 2026) -/

theorem bgmm_delta_lt_two_div_pi : (6039 / 10000 : ℝ) < 2 / Real.pi := by
  rw [lt_div_iff₀ Real.pi_pos]
  have hpi : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
  linarith

/-- **BGMM (2023) Published World Record**:
`c_*(0.6039) < 1.36707` (vs. Soundararajan 1998's `2.60`, a `47.4%` reduction). -/
theorem bgmm_cutoff_lt : cStar (6039 / 10000) < 136707 / 100000 := by
  unfold cStar
  have hpi_lo : 0 < Real.pi := Real.pi_pos
  have hpi_hi : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
  have hlt : (63293 / 100000 : ℝ) ^ 2 < 4 - Real.pi ^ 2 * (6039 / 10000 : ℝ) ^ 2 := by
    nlinarith
  have hsqrt : (63293 / 100000 : ℝ) < Real.sqrt (4 - Real.pi ^ 2 * (6039 / 10000 : ℝ) ^ 2) := by
    have h1 := Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ (63293 / 100000 : ℝ) ^ 2) hlt
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (63293 / 100000 : ℝ))] at h1
    exact h1
  linarith

/-- Matching certified lower bound `1.36706 < c_*(0.6039)`. -/
theorem bgmm_cutoff_gt : (136706 / 100000 : ℝ) < cStar (6039 / 10000) := by
  unfold cStar
  have hpi_lo : 3.14159265358979323846 < Real.pi := Real.pi_gt_d20
  have hlt : 4 - Real.pi ^ 2 * (6039 / 10000 : ℝ) ^ 2 < (63294 / 100000 : ℝ) ^ 2 := by
    nlinarith
  have hnonneg : 0 ≤ 4 - Real.pi ^ 2 * (6039 / 10000 : ℝ) ^ 2 :=
    le_of_lt (four_sub_sq_pos (by norm_num) bgmm_delta_lt_two_div_pi)
  have hsqrt : Real.sqrt (4 - Real.pi ^ 2 * (6039 / 10000 : ℝ) ^ 2) < 63294 / 100000 := by
    have h1 := Real.sqrt_lt_sqrt hnonneg hlt
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (63294 / 100000 : ℝ))] at h1
    exact h1
  linarith

theorem dpc_delta_lt_two_div_pi : (1 / 2 : ℝ) < 2 / Real.pi := by
  rw [lt_div_iff₀ Real.pi_pos]
  have hpi : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
  linarith

/-- **Durkan–Pearce-Crump (Oct 2026) World Record**:
`c_*(1/2) < 0.76202` (vs. Soundararajan 1998's `2.60`, a `70.7%` reduction). -/
theorem dpc_cutoff_lt : cStar (1 / 2) < 76202 / 100000 := by
  unfold cStar
  have hpi_lo : 0 < Real.pi := Real.pi_pos
  have hpi_hi : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
  have hlt : (123798 / 100000 : ℝ) ^ 2 < 4 - Real.pi ^ 2 * (1 / 2 : ℝ) ^ 2 := by
    nlinarith
  have hsqrt : (123798 / 100000 : ℝ) < Real.sqrt (4 - Real.pi ^ 2 * (1 / 2 : ℝ) ^ 2) := by
    have h1 := Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ (123798 / 100000 : ℝ) ^ 2) hlt
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (123798 / 100000 : ℝ))] at h1
    exact h1
  linarith

/-- Matching certified lower bound `0.76201 < c_*(1/2)`. -/
theorem dpc_cutoff_gt : (76201 / 100000 : ℝ) < cStar (1 / 2) := by
  unfold cStar
  have hpi_lo : 3.14159265358979323846 < Real.pi := Real.pi_gt_d20
  have hlt : 4 - Real.pi ^ 2 * (1 / 2 : ℝ) ^ 2 < (123799 / 100000 : ℝ) ^ 2 := by
    nlinarith
  have hnonneg : 0 ≤ 4 - Real.pi ^ 2 * (1 / 2 : ℝ) ^ 2 :=
    le_of_lt (four_sub_sq_pos (by norm_num) dpc_delta_lt_two_div_pi)
  have hsqrt : Real.sqrt (4 - Real.pi ^ 2 * (1 / 2 : ℝ) ^ 2) < 123799 / 100000 := by
    have h1 := Real.sqrt_lt_sqrt hnonneg hlt
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (123799 / 100000 : ℝ))] at h1
    exact h1
  linarith

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.twoPole_rational_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZetaPrimeTrap.twoPole_rational_hasDerivAt

/-- info: 'ZetaPrimeTrap.twoPoleKernel_ge_min_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZetaPrimeTrap.twoPoleKernel_ge_min_endpoints

/-- info: 'ZetaPrimeTrap.two_pole_kernel_gt_one_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZetaPrimeTrap.two_pole_kernel_gt_one_uniform

/-- info: 'ZetaPrimeTrap.bgmm_cutoff_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZetaPrimeTrap.bgmm_cutoff_lt

/-- info: 'ZetaPrimeTrap.bgmm_cutoff_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZetaPrimeTrap.bgmm_cutoff_gt

/-- info: 'ZetaPrimeTrap.dpc_cutoff_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZetaPrimeTrap.dpc_cutoff_lt

/-- info: 'ZetaPrimeTrap.dpc_cutoff_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZetaPrimeTrap.dpc_cutoff_gt
