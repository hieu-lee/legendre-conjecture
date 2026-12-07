module

public import LegendreConjecture.Fourier.FourierSelfDuality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Exact Symbolic Antiderivatives, `erf`, and Piecewise Gaussian Integral Bounds

Given `P : QPoly`, `Γ : ℚ`, and `S : QPoly` satisfying the pure rational polynomial identity
`Γ + (2*u - 1)*S(u) - 2*u*S'(u) = P(2*u)`,
this module proves via Mathlib's Fundamental Theorem of Calculus that
`2 * ∫ x in (a / √π)..(b / √π), F_P(x) = I_P(b) - I_P(a)`
and `2 * ∫ x in Ioi (R / √π), F_P(x) = Γ - I_P(R)`,
where `I_P(z) = Γ * erf(z) - (2 / √π) * z * S(z²) * exp(-z²)`.
-/

@[expose] public section

namespace Fourier

open Real MeasureTheory Filter Topology

/-! ### Part 1: Error Function `erf` and Its Limit at `+∞` -/

/-- The error function `erf(z) = (2 / √π) ∫₀ᶻ exp(-t²) dt`. -/
noncomputable def erf (z : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2))

@[simp] theorem erf_zero : erf 0 = 0 := by
  simp [erf]

theorem hasDerivAt_erf (z : ℝ) :
    HasDerivAt erf ((2 / Real.sqrt Real.pi) * Real.exp (-(z ^ 2))) z := by
  unfold erf
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have h1 : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)))
      (Real.exp (-(z ^ 2))) z :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 z)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 z))
      hcont.continuousAt
  exact h1.const_mul (2 / Real.sqrt Real.pi)

/-- Gaussian integral on `(0, ∞)` equals `√π / 2`. -/
theorem integral_Ioi_exp_neg_sq :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
  have hfull : ∫ t : ℝ, Real.exp (-(t ^ 2)) = Real.sqrt Real.pi := by
    simpa [one_mul] using integral_gaussian (1 : ℝ)
  have hint : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) := by
    simpa [one_mul] using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have hneg : ∫ t in Set.Iic (0 : ℝ), Real.exp (-(t ^ 2)) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) := by
    have hcomp := integral_comp_neg_Ioi (f := fun t : ℝ => Real.exp (-(t ^ 2))) (0 : ℝ)
    simp only [neg_zero, neg_sq] at hcomp
    exact hcomp.symm
  have hsplit : ∫ t : ℝ, Real.exp (-(t ^ 2)) =
      (∫ t in Set.Iic (0 : ℝ), Real.exp (-(t ^ 2))) +
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2))) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
  linarith

/-- `erf(z) → 1` as `z → +∞`. -/
theorem tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi 0) := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    simpa [one_mul] using h.integrableOn
  have ht := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint tendsto_id
  rw [integral_Ioi_exp_neg_sq] at ht
  have hmul := ht.const_mul (2 / Real.sqrt Real.pi)
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hone : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
    field_simp [hsqrt_ne]
  refine (hmul.congr (fun x => rfl)).trans ?_
  rw [hone]

/-! ### Part 2: Exact Symbolic Antiderivative Check & FTC -/

/-- Decidable exact check of the polynomial antiderivative identity
`Γ + (2*u - 1)*S(u) - 2*u*S'(u) = P(2*u)` in `ℚ[u]`. -/
def antiderivCheck (p : QPoly) (Γ : ℚ) (S : QPoly) : Bool :=
  let lhs := QPoly.add [Γ]
    (QPoly.sub (QPoly.sub (QPoly.scale 2 (QPoly.mulX S)) S)
      (QPoly.scale 2 (QPoly.mulX (QPoly.deriv S))))
  QPoly.polyEq lhs (QPoly.compTwoX p)

/-- Symbolic antiderivative `I_P(z) = Γ * erf(z) - (2 / √π) * z * S(z²) * exp(-z²)`. -/
noncomputable def antiderivFn (Γ : ℚ) (S : QPoly) (z : ℝ) : ℝ :=
  (Γ : ℝ) * erf z - (2 / Real.sqrt Real.pi) * z * QPoly.evalR S (z ^ 2) * Real.exp (-(z ^ 2))

@[simp] theorem antiderivFn_zero (Γ : ℚ) (S : QPoly) : antiderivFn Γ S 0 = 0 := by
  simp [antiderivFn]

/-- Exact derivative of `antiderivFn Γ S` equals `(2 / √π) * P(2z²) * exp(-z²)` whenever
`antiderivCheck p Γ S = true`. -/
theorem hasDerivAt_antiderivFn {p : QPoly} {Γ : ℚ} {S : QPoly}
    (hcheck : antiderivCheck p Γ S = true) (z : ℝ) :
    HasDerivAt (antiderivFn Γ S)
      ((2 / Real.sqrt Real.pi) * QPoly.evalR p (2 * z ^ 2) * Real.exp (-(z ^ 2))) z := by
  have hid := QPoly.evalR_eq_of_polyEq hcheck (z ^ 2)
  simp only [QPoly.evalR_add, QPoly.evalR_sub, QPoly.evalR_scale, QPoly.evalR_mulX,
    QPoly.evalR_cons, QPoly.evalR_nil, mul_zero, add_zero, QPoly.evalR_compTwoX,
    Rat.cast_ofNat] at hid
  have h1 : HasDerivAt (fun t : ℝ => (Γ : ℝ) * erf t)
      ((Γ : ℝ) * ((2 / Real.sqrt Real.pi) * Real.exp (-(z ^ 2)))) z :=
    (hasDerivAt_erf z).const_mul (Γ : ℝ)
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have hS : HasDerivAt (fun t : ℝ => QPoly.evalR S (t ^ 2))
      (QPoly.evalR (QPoly.deriv S) (z ^ 2) * (2 * z)) z :=
    (QPoly.hasDerivAt_evalR S (z ^ 2)).comp z hsq
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2)))
      (Real.exp (-(z ^ 2)) * (-(2 * z))) z :=
    (hsq.neg).exp
  have hprod1 : HasDerivAt (fun t : ℝ => (2 / Real.sqrt Real.pi) * t * QPoly.evalR S (t ^ 2))
      (((2 / Real.sqrt Real.pi) * 1) * QPoly.evalR S (z ^ 2) +
        ((2 / Real.sqrt Real.pi) * z) * (QPoly.evalR (QPoly.deriv S) (z ^ 2) * (2 * z))) z :=
    ((hasDerivAt_id z).const_mul (2 / Real.sqrt Real.pi)).mul hS
  have hprod2 : HasDerivAt
      (fun t : ℝ => (2 / Real.sqrt Real.pi) * t * QPoly.evalR S (t ^ 2) * Real.exp (-(t ^ 2)))
      ((((2 / Real.sqrt Real.pi) * 1) * QPoly.evalR S (z ^ 2) +
        ((2 / Real.sqrt Real.pi) * z) * (QPoly.evalR (QPoly.deriv S) (z ^ 2) * (2 * z))) *
          Real.exp (-(z ^ 2)) +
        ((2 / Real.sqrt Real.pi) * z * QPoly.evalR S (z ^ 2)) *
          (Real.exp (-(z ^ 2)) * (-(2 * z)))) z :=
    hprod1.mul hexp
  have hsub := h1.sub hprod2
  have hderiv_eq :
      (Γ : ℝ) * ((2 / Real.sqrt Real.pi) * Real.exp (-(z ^ 2))) -
        ((((2 / Real.sqrt Real.pi) * 1) * QPoly.evalR S (z ^ 2) +
          ((2 / Real.sqrt Real.pi) * z) * (QPoly.evalR (QPoly.deriv S) (z ^ 2) * (2 * z))) *
            Real.exp (-(z ^ 2)) +
          ((2 / Real.sqrt Real.pi) * z * QPoly.evalR S (z ^ 2)) *
            (Real.exp (-(z ^ 2)) * (-(2 * z)))) =
      (2 / Real.sqrt Real.pi) * QPoly.evalR p (2 * z ^ 2) * Real.exp (-(z ^ 2)) := by
    rw [← hid]
    ring
  rw [hderiv_eq] at hsub
  exact hsub

/-- FTC evaluation in the `z`-variable:
`(2 / √π) * ∫ z in a..b, P(2z²) exp(-z²) dz = I_P(b) - I_P(a)`. -/
theorem integral_z_gaussian_eq_sub {p : QPoly} {Γ : ℚ} {S : QPoly}
    (hcheck : antiderivCheck p Γ S = true) (a b : ℝ) :
    (2 / Real.sqrt Real.pi) *
        ∫ z in a..b, QPoly.evalR p (2 * z ^ 2) * Real.exp (-(z ^ 2)) =
      antiderivFn Γ S b - antiderivFn Γ S a := by
  have hcont : Continuous (fun z : ℝ =>
      (2 / Real.sqrt Real.pi) * QPoly.evalR p (2 * z ^ 2) * Real.exp (-(z ^ 2))) := by
    have := QPoly.continuous_evalR p
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := antiderivFn Γ S)
    (f' := fun z => (2 / Real.sqrt Real.pi) * QPoly.evalR p (2 * z ^ 2) * Real.exp (-(z ^ 2)))
    (fun z _ => hasDerivAt_antiderivFn hcheck z)
    (hcont.intervalIntegrable a b)
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  congr 1; ext z; ring

/-- Change of variables `x = z / √π`:
`2 * ∫ x in (a / √π)..(b / √π), gaussianFn p x = I_P(b) - I_P(a)`. -/
theorem two_mul_integral_gaussianFn_eq_sub {p : QPoly} {Γ : ℚ} {S : QPoly}
    (hcheck : antiderivCheck p Γ S = true) (a b : ℝ) :
    2 * ∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), gaussianFn p x =
      antiderivFn Γ S b - antiderivFn Γ S a := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt hsqrt_pos
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun z : ℝ => QPoly.evalR p (2 * z ^ 2) * Real.exp (-(z ^ 2)))
    (a := a / Real.sqrt Real.pi) (b := b / Real.sqrt Real.pi)
    hsqrt_ne
  have hfun : (fun x : ℝ => QPoly.evalR p (2 * (Real.sqrt Real.pi * x) ^ 2) *
      Real.exp (-((Real.sqrt Real.pi * x) ^ 2))) = gaussianFn p := by
    ext x
    simp only [gaussianFn, mul_pow, hsq]
    congr 2 <;> ring
  rw [hfun, mul_div_cancel₀ _ hsqrt_ne, mul_div_cancel₀ _ hsqrt_ne] at hcomp
  rw [hcomp, smul_eq_mul]
  have hrw : 2 * ((Real.sqrt Real.pi)⁻¹ *
        ∫ z in a..b, QPoly.evalR p (2 * z ^ 2) * Real.exp (-(z ^ 2))) =
      (2 / Real.sqrt Real.pi) *
        ∫ z in a..b, QPoly.evalR p (2 * z ^ 2) * Real.exp (-(z ^ 2)) := by
    ring
  rw [hrw]
  exact integral_z_gaussian_eq_sub hcheck a b

/-! ### Part 3: Limit at `+∞` and Improper Tail Integral -/

/-- `z^m * exp(-z²) → 0` as `z → +∞`. -/
private lemma tendsto_pow_mul_exp_neg_sq_atTop (m : ℕ) :
    Tendsto (fun z : ℝ => z ^ m * Real.exp (-(z ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u ^ m * Real.exp (-u)) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have h2 : Tendsto (fun z : ℝ => z ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hdom : Tendsto (fun z : ℝ => (z ^ 2) ^ m * Real.exp (-(z ^ 2))) atTop (𝓝 0) :=
    h1.comp h2
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have hz0 : 0 ≤ z := by linarith
  have hpow : z ^ m ≤ (z ^ 2) ^ m := by
    refine pow_le_pow_left₀ hz0 ?_ m
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz0, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))

/-- `z * S(z²) * exp(-z²) → 0` as `z → +∞` for any `S : QPoly`. -/
private lemma tendsto_mul_evalR_sq_exp_neg_sq_atTop (S : QPoly) :
    Tendsto (fun z : ℝ => z * QPoly.evalR S (z ^ 2) * Real.exp (-(z ^ 2))) atTop (𝓝 0) := by
  have hgen : ∀ (q : QPoly) (k : ℕ),
      Tendsto (fun z : ℝ => z ^ k * QPoly.evalR q (z ^ 2) * Real.exp (-(z ^ 2))) atTop (𝓝 0) := by
    intro q
    induction q with
    | nil =>
      intro k
      simp
    | cons c cs ih =>
      intro k
      have h1 : Tendsto (fun z : ℝ => (c : ℝ) * (z ^ k * Real.exp (-(z ^ 2)))) atTop (𝓝 0) := by
        simpa using (tendsto_pow_mul_exp_neg_sq_atTop k).const_mul (c : ℝ)
      have h2 := ih (k + 2)
      have hsum : Tendsto (fun z : ℝ => (c : ℝ) * (z ^ k * Real.exp (-(z ^ 2))) +
          z ^ (k + 2) * QPoly.evalR cs (z ^ 2) * Real.exp (-(z ^ 2))) atTop (𝓝 0) := by
        simpa using h1.add h2
      refine hsum.congr (fun z => ?_)
      simp only [QPoly.evalR_cons, pow_add]
      ring
  simpa using hgen S 1

/-- `antiderivFn Γ S z → Γ` as `z → +∞`. -/
theorem tendsto_antiderivFn_atTop (Γ : ℚ) (S : QPoly) :
    Tendsto (antiderivFn Γ S) atTop (𝓝 (Γ : ℝ)) := by
  have h1 : Tendsto (fun z : ℝ => (Γ : ℝ) * erf z) atTop (𝓝 ((Γ : ℝ) * 1)) :=
    tendsto_erf_atTop.const_mul (Γ : ℝ)
  have h2 : Tendsto (fun z : ℝ =>
      (2 / Real.sqrt Real.pi) * (z * QPoly.evalR S (z ^ 2) * Real.exp (-(z ^ 2)))) atTop (𝓝 0) := by
    simpa using (tendsto_mul_evalR_sq_exp_neg_sq_atTop S).const_mul (2 / Real.sqrt Real.pi)
  have hsub := h1.sub h2
  simp only [mul_one, sub_zero] at hsub
  refine hsub.congr (fun z => ?_)
  simp only [antiderivFn]
  ring

/-- Improper tail integral:
`2 * ∫ x in Ioi (R / √π), gaussianFn p x = Γ - I_P(R)`. -/
theorem two_mul_integral_Ioi_gaussianFn_eq {p : QPoly} {Γ : ℚ} {S : QPoly}
    (hcheck : antiderivCheck p Γ S = true) (R : ℝ) :
    2 * ∫ x in Set.Ioi (R / Real.sqrt Real.pi), gaussianFn p x =
      (Γ : ℝ) - antiderivFn Γ S R := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hint : IntegrableOn (gaussianFn p) (Set.Ioi (R / Real.sqrt Real.pi)) :=
    (gaussianFn_integrable p).integrableOn
  have hlim_b : Tendsto (fun Z : ℝ => Z / Real.sqrt Real.pi) atTop atTop :=
    tendsto_id.atTop_div_const hsqrt_pos
  have ht1 : Tendsto (fun Z : ℝ =>
      2 * ∫ x in (R / Real.sqrt Real.pi)..(Z / Real.sqrt Real.pi), gaussianFn p x)
      atTop (𝓝 (2 * ∫ x in Set.Ioi (R / Real.sqrt Real.pi), gaussianFn p x)) :=
    (intervalIntegral_tendsto_integral_Ioi (a := R / Real.sqrt Real.pi) hint hlim_b).const_mul 2
  have ht2 : Tendsto (fun Z : ℝ => antiderivFn Γ S Z - antiderivFn Γ S R)
      atTop (𝓝 ((Γ : ℝ) - antiderivFn Γ S R)) :=
    (tendsto_antiderivFn_atTop Γ S).sub tendsto_const_nhds
  have heq : (fun Z : ℝ =>
      2 * ∫ x in (R / Real.sqrt Real.pi)..(Z / Real.sqrt Real.pi), gaussianFn p x) =
      (fun Z : ℝ => antiderivFn Γ S Z - antiderivFn Γ S R) :=
    funext (fun Z => two_mul_integral_gaussianFn_eq_sub hcheck R Z)
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-! ### Part 4: Evenness Reductions & Piecewise Segment Bounds -/

/-- For an even integrable function `g`, `∫ x, g x = 2 * ∫ x in Ioi 0, g x`. -/
theorem integral_even_eq_two_mul_Ioi {g : ℝ → ℝ} (hg : Integrable g)
    (heven : ∀ x, g (-x) = g x) :
    ∫ x : ℝ, g x = 2 * ∫ x in Set.Ioi (0 : ℝ), g x := by
  have hneg : ∫ x in Set.Iic (0 : ℝ), g x = ∫ x in Set.Ioi (0 : ℝ), g x := by
    have hcomp := integral_comp_neg_Ioi (f := g) (0 : ℝ)
    simp only [neg_zero, heven] at hcomp
    exact hcomp.symm
  have hsplit : ∫ x : ℝ, g x =
      (∫ x in Set.Iic (0 : ℝ), g x) + (∫ x in Set.Ioi (0 : ℝ), g x) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg.integrableOn hg.integrableOn]
  linarith

/-- For an even integrable function `g`, `∫ t in {t | 1 ≤ |t|}, g t = 2 * ∫ t in Ioi 1, g t`. -/
theorem integral_abs_ge_one_even_eq_two_mul_Ioi {g : ℝ → ℝ} (hg : Integrable g)
    (heven : ∀ x, g (-x) = g x) :
    ∫ t in {t : ℝ | 1 ≤ |t|}, g t = 2 * ∫ t in Set.Ioi (1 : ℝ), g t := by
  have hset : {t : ℝ | 1 ≤ |t|} = Set.Iic (-1 : ℝ) ∪ Set.Ici (1 : ℝ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor
    · rintro (h | h)
      · right; exact h
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; exact h
  have hdisj : Disjoint (Set.Iic (-1 : ℝ)) (Set.Ici (1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [Set.mem_Iic, Set.mem_Ici] at ht1 ht2
    linarith
  rw [hset, setIntegral_union hdisj measurableSet_Ici hg.integrableOn hg.integrableOn,
    integral_Ici_eq_integral_Ioi]
  have hcomp := integral_comp_neg_Ioi (f := g) (1 : ℝ)
  simp only [heven] at hcomp
  linarith

/-- `|gaussianFn p x|` is integrable and even, so `∫ |F_P| = 2 * ∫_{Ioi 0} |F_P|`. -/
theorem integral_abs_gaussianFn_eq_two_mul_Ioi (p : QPoly) :
    ∫ x : ℝ, |gaussianFn p x| = 2 * ∫ x in Set.Ioi (0 : ℝ), |gaussianFn p x| :=
  integral_even_eq_two_mul_Ioi (gaussianFn_integrable p).abs
    (fun x => by rw [gaussianFn_neg])

/-- `max (gaussianFn q t) 0` is integrable and even, so
`∫_{|t| ≥ 1} max(F_Q(t), 0) dt = 2 * ∫_{Ioi 1} max(F_Q(t), 0) dt`. -/
theorem integral_posPart_tail_gaussianFn_eq_two_mul_Ioi (q : QPoly) :
    ∫ t in {t : ℝ | 1 ≤ |t|}, max (gaussianFn q t) 0 =
      2 * ∫ t in Set.Ioi (1 : ℝ), max (gaussianFn q t) 0 := by
  have hint : Integrable (fun t : ℝ => max (gaussianFn q t) 0) := by
    have hcont : Continuous (fun t : ℝ => max (gaussianFn q t) 0) :=
      (continuous_gaussianFn q).max continuous_const
    refine (gaussianFn_integrable q).abs.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  exact integral_abs_ge_one_even_eq_two_mul_Ioi hint (fun t => by rw [gaussianFn_neg])

/-- Enlarging the tail domain from `Ioi 1` to `Ioi (z_lo / √π)` gives a valid upper bound
for nonnegative integrands whenever `z_lo ≤ √π`. -/
theorem integral_Ioi_one_le_of_le_sqrt_pi {g : ℝ → ℝ} (hg : Integrable g)
    (hnonneg : ∀ t, 0 ≤ g t) {z_lo : ℝ} (hz : z_lo ≤ Real.sqrt Real.pi) :
    ∫ t in Set.Ioi (1 : ℝ), g t ≤ ∫ t in Set.Ioi (z_lo / Real.sqrt Real.pi), g t := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hle : z_lo / Real.sqrt Real.pi ≤ 1 := (div_le_one hsqrt_pos).mpr hz
  have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (z_lo / Real.sqrt Real.pi) :=
    Set.Ioi_subset_Ioi hle
  exact setIntegral_mono_set hg.integrableOn
    (Filter.Eventually.of_forall hnonneg) (Filter.Eventually.of_forall hsub)

/-- Splitting `∫_{Ioi (a/√π)} g` at `b/√π` (for `a ≤ b`). -/
theorem integral_Ioi_split {g : ℝ → ℝ} (hg : Integrable g) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioi (a / Real.sqrt Real.pi), g x =
      (∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), g x) +
      (∫ x in Set.Ioi (b / Real.sqrt Real.pi), g x) := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hle : a / Real.sqrt Real.pi ≤ b / Real.sqrt Real.pi :=
    div_le_div_of_nonneg_right hab (le_of_lt hsqrt_pos)
  rw [intervalIntegral.integral_of_le hle]
  have hunion : Set.Ioi (a / Real.sqrt Real.pi) =
      Set.Ioc (a / Real.sqrt Real.pi) (b / Real.sqrt Real.pi) ∪
      Set.Ioi (b / Real.sqrt Real.pi) := (Set.Ioc_union_Ioi_eq_Ioi hle).symm
  have hdisj : Disjoint (Set.Ioc (a / Real.sqrt Real.pi) (b / Real.sqrt Real.pi))
      (Set.Ioi (b / Real.sqrt Real.pi)) := Set.Ioc_disjoint_Ioi_same
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn]

/-- Segment bound when `p ≥ 0` on `[2a², 2b²]` (`0 ≤ a ≤ b`):
`2 * ∫_{a/√π}^{b/√π} |F_P| = I_P(b) - I_P(a)` and same for `max(F_P, 0)`. -/
theorem seg_nonneg_abs {p : QPoly} {Γ : ℚ} {S : QPoly}
    (hcheck : antiderivCheck p Γ S = true) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hpos : ∀ v ∈ Set.Icc (2 * a ^ 2) (2 * b ^ 2), 0 ≤ QPoly.evalR p v) :
    2 * ∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), |gaussianFn p x| =
      antiderivFn Γ S b - antiderivFn Γ S a := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  have hle : a / Real.sqrt Real.pi ≤ b / Real.sqrt Real.pi :=
    div_le_div_of_nonneg_right hab (le_of_lt hsqrt_pos)
  rw [← two_mul_integral_gaussianFn_eq_sub hcheck a b]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hle] at hx
  have hx0 : 0 ≤ x := le_trans (div_nonneg ha (le_of_lt hsqrt_pos)) hx.1
  have hv1 : 2 * a ^ 2 ≤ 2 * Real.pi * x ^ 2 := by
    have hax : a ≤ x * Real.sqrt Real.pi := (div_le_iff₀ hsqrt_pos).mp hx.1
    have hsq1 : a ^ 2 ≤ (x * Real.sqrt Real.pi) ^ 2 := pow_le_pow_left₀ ha hax 2
    rw [mul_pow, hsq] at hsq1
    linarith
  have hv2 : 2 * Real.pi * x ^ 2 ≤ 2 * b ^ 2 := by
    have hxb : x * Real.sqrt Real.pi ≤ b := (le_div_iff₀ hsqrt_pos).mp hx.2
    have hsq2 : (x * Real.sqrt Real.pi) ^ 2 ≤ b ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hx0 (le_of_lt hsqrt_pos)) hxb 2
    rw [mul_pow, hsq] at hsq2
    linarith
  have hpv : 0 ≤ QPoly.evalR p (2 * Real.pi * x ^ 2) := hpos _ ⟨hv1, hv2⟩
  exact abs_of_nonneg (mul_nonneg hpv (le_of_lt (Real.exp_pos _)))

theorem seg_nonneg_posPart {p : QPoly} {Γ : ℚ} {S : QPoly}
    (hcheck : antiderivCheck p Γ S = true) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hpos : ∀ v ∈ Set.Icc (2 * a ^ 2) (2 * b ^ 2), 0 ≤ QPoly.evalR p v) :
    2 * ∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), max (gaussianFn p x) 0 =
      antiderivFn Γ S b - antiderivFn Γ S a := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  have hle : a / Real.sqrt Real.pi ≤ b / Real.sqrt Real.pi :=
    div_le_div_of_nonneg_right hab (le_of_lt hsqrt_pos)
  rw [← two_mul_integral_gaussianFn_eq_sub hcheck a b]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hle] at hx
  have hx0 : 0 ≤ x := le_trans (div_nonneg ha (le_of_lt hsqrt_pos)) hx.1
  have hv1 : 2 * a ^ 2 ≤ 2 * Real.pi * x ^ 2 := by
    have hax : a ≤ x * Real.sqrt Real.pi := (div_le_iff₀ hsqrt_pos).mp hx.1
    have hsq1 : a ^ 2 ≤ (x * Real.sqrt Real.pi) ^ 2 := pow_le_pow_left₀ ha hax 2
    rw [mul_pow, hsq] at hsq1
    linarith
  have hv2 : 2 * Real.pi * x ^ 2 ≤ 2 * b ^ 2 := by
    have hxb : x * Real.sqrt Real.pi ≤ b := (le_div_iff₀ hsqrt_pos).mp hx.2
    have hsq2 : (x * Real.sqrt Real.pi) ^ 2 ≤ b ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hx0 (le_of_lt hsqrt_pos)) hxb 2
    rw [mul_pow, hsq] at hsq2
    linarith
  have hpv : 0 ≤ QPoly.evalR p (2 * Real.pi * x ^ 2) := hpos _ ⟨hv1, hv2⟩
  exact max_eq_left (mul_nonneg hpv (le_of_lt (Real.exp_pos _)))

/-- Segment bound when `p ≤ 0` on `[2a², 2b²]` (`0 ≤ a ≤ b`):
`2 * ∫_{a/√π}^{b/√π} |F_P| = -(I_P(b) - I_P(a))` and `2 * ∫ max(F_P, 0) = 0`. -/
theorem seg_nonpos_abs {p : QPoly} {Γ : ℚ} {S : QPoly}
    (hcheck : antiderivCheck p Γ S = true) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hneg : ∀ v ∈ Set.Icc (2 * a ^ 2) (2 * b ^ 2), QPoly.evalR p v ≤ 0) :
    2 * ∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), |gaussianFn p x| =
      -(antiderivFn Γ S b - antiderivFn Γ S a) := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  have hle : a / Real.sqrt Real.pi ≤ b / Real.sqrt Real.pi :=
    div_le_div_of_nonneg_right hab (le_of_lt hsqrt_pos)
  rw [← two_mul_integral_gaussianFn_eq_sub hcheck a b, ← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hle] at hx
  have hx0 : 0 ≤ x := le_trans (div_nonneg ha (le_of_lt hsqrt_pos)) hx.1
  have hv1 : 2 * a ^ 2 ≤ 2 * Real.pi * x ^ 2 := by
    have hax : a ≤ x * Real.sqrt Real.pi := (div_le_iff₀ hsqrt_pos).mp hx.1
    have hsq1 : a ^ 2 ≤ (x * Real.sqrt Real.pi) ^ 2 := pow_le_pow_left₀ ha hax 2
    rw [mul_pow, hsq] at hsq1
    linarith
  have hv2 : 2 * Real.pi * x ^ 2 ≤ 2 * b ^ 2 := by
    have hxb : x * Real.sqrt Real.pi ≤ b := (le_div_iff₀ hsqrt_pos).mp hx.2
    have hsq2 : (x * Real.sqrt Real.pi) ^ 2 ≤ b ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hx0 (le_of_lt hsqrt_pos)) hxb 2
    rw [mul_pow, hsq] at hsq2
    linarith
  have hpv : QPoly.evalR p (2 * Real.pi * x ^ 2) ≤ 0 := hneg _ ⟨hv1, hv2⟩
  exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hpv (le_of_lt (Real.exp_pos _)))

theorem seg_nonpos_posPart {p : QPoly} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hneg : ∀ v ∈ Set.Icc (2 * a ^ 2) (2 * b ^ 2), QPoly.evalR p v ≤ 0) :
    2 * ∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), max (gaussianFn p x) 0 = 0 := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  have hle : a / Real.sqrt Real.pi ≤ b / Real.sqrt Real.pi :=
    div_le_div_of_nonneg_right hab (le_of_lt hsqrt_pos)
  suffices h : ∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi),
      max (gaussianFn p x) 0 = 0 by
    rw [h, mul_zero]
  trans (∫ _ in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), (0 : ℝ))
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hle] at hx
    have hx0 : 0 ≤ x := le_trans (div_nonneg ha (le_of_lt hsqrt_pos)) hx.1
    have hv1 : 2 * a ^ 2 ≤ 2 * Real.pi * x ^ 2 := by
      have hax : a ≤ x * Real.sqrt Real.pi := (div_le_iff₀ hsqrt_pos).mp hx.1
      have hsq1 : a ^ 2 ≤ (x * Real.sqrt Real.pi) ^ 2 := pow_le_pow_left₀ ha hax 2
      rw [mul_pow, hsq] at hsq1
      linarith
    have hv2 : 2 * Real.pi * x ^ 2 ≤ 2 * b ^ 2 := by
      have hxb : x * Real.sqrt Real.pi ≤ b := (le_div_iff₀ hsqrt_pos).mp hx.2
      have hsq2 : (x * Real.sqrt Real.pi) ^ 2 ≤ b ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hx0 (le_of_lt hsqrt_pos)) hxb 2
      rw [mul_pow, hsq] at hsq2
      linarith
    have hpv : QPoly.evalR p (2 * Real.pi * x ^ 2) ≤ 0 := hneg _ ⟨hv1, hv2⟩
    exact max_eq_right (mul_nonpos_of_nonpos_of_nonneg hpv (le_of_lt (Real.exp_pos _)))
  · simp

/-- Box upper bound on a tiny root bracket `[a, b]` where `|P(v)| ≤ M` on `[2a², 2b²]`:
`2 * ∫_{a/√π}^{b/√π} |F_P| ≤ (2 / √π) * M * exp(-a²) * (b - a)`. -/
theorem seg_box_abs {p : QPoly} {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbox : ∀ v ∈ Set.Icc (2 * a ^ 2) (2 * b ^ 2), |QPoly.evalR p v| ≤ M) :
    2 * ∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), |gaussianFn p x| ≤
      (2 / Real.sqrt Real.pi) * M * Real.exp (-(a ^ 2)) * (b - a) := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  have hle : a / Real.sqrt Real.pi ≤ b / Real.sqrt Real.pi :=
    div_le_div_of_nonneg_right hab (le_of_lt hsqrt_pos)
  have hmono : ∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), |gaussianFn p x| ≤
      ∫ _ in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), M * Real.exp (-(a ^ 2)) := by
    refine intervalIntegral.integral_mono_on hle
      ((continuous_gaussianFn p).abs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun x hx => ?_
    have hx0 : 0 ≤ x := le_trans (div_nonneg ha (le_of_lt hsqrt_pos)) hx.1
    have hax : a ≤ x * Real.sqrt Real.pi := (div_le_iff₀ hsqrt_pos).mp hx.1
    have hsq1 : a ^ 2 ≤ Real.pi * x ^ 2 := by
      have := pow_le_pow_left₀ ha hax 2
      rw [mul_pow, hsq] at this
      linarith
    have hv2 : 2 * Real.pi * x ^ 2 ≤ 2 * b ^ 2 := by
      have hxb : x * Real.sqrt Real.pi ≤ b := (le_div_iff₀ hsqrt_pos).mp hx.2
      have hsq2 : (x * Real.sqrt Real.pi) ^ 2 ≤ b ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hx0 (le_of_lt hsqrt_pos)) hxb 2
      rw [mul_pow, hsq] at hsq2
      linarith
    have hpv : |QPoly.evalR p (2 * Real.pi * x ^ 2)| ≤ M := hbox _ ⟨by linarith, hv2⟩
    have hexp : Real.exp (-Real.pi * x ^ 2) ≤ Real.exp (-(a ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    simp only [gaussianFn, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hpv hexp (le_of_lt (Real.exp_pos _)) (le_trans (abs_nonneg _) hpv)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hcalc : 2 * ((b / Real.sqrt Real.pi - a / Real.sqrt Real.pi) * (M * Real.exp (-(a ^ 2)))) =
      (2 / Real.sqrt Real.pi) * M * Real.exp (-(a ^ 2)) * (b - a) := by
    ring
  linarith

theorem seg_box_posPart {p : QPoly} {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbox : ∀ v ∈ Set.Icc (2 * a ^ 2) (2 * b ^ 2), |QPoly.evalR p v| ≤ M) :
    2 * ∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), max (gaussianFn p x) 0 ≤
      (2 / Real.sqrt Real.pi) * M * Real.exp (-(a ^ 2)) * (b - a) := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hle : a / Real.sqrt Real.pi ≤ b / Real.sqrt Real.pi :=
    div_le_div_of_nonneg_right hab (le_of_lt hsqrt_pos)
  have hpt : ∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), max (gaussianFn p x) 0 ≤
      ∫ x in (a / Real.sqrt Real.pi)..(b / Real.sqrt Real.pi), |gaussianFn p x| := by
    refine intervalIntegral.integral_mono_on hle
      (((continuous_gaussianFn p).max continuous_const).intervalIntegrable _ _)
      ((continuous_gaussianFn p).abs.intervalIntegrable _ _) fun x _ =>
      max_le (le_abs_self _) (abs_nonneg _)
  have hbox' := seg_box_abs ha hab hbox
  linarith

/-- Tail integral when `p ≥ 0` on `[2R², ∞)` (`0 ≤ R`):
`2 * ∫_{Ioi (R/√π)} |F_P| = Γ - I_P(R)` and same for `max(F_P, 0)`. -/
theorem tail_nonneg_abs {p : QPoly} {Γ : ℚ} {S : QPoly}
    (hcheck : antiderivCheck p Γ S = true) {R : ℝ} (hR : 0 ≤ R)
    (hpos : ∀ v : ℝ, 2 * R ^ 2 ≤ v → 0 ≤ QPoly.evalR p v) :
    2 * ∫ x in Set.Ioi (R / Real.sqrt Real.pi), |gaussianFn p x| =
      (Γ : ℝ) - antiderivFn Γ S R := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  rw [← two_mul_integral_Ioi_gaussianFn_eq hcheck R]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hRx : R ≤ x * Real.sqrt Real.pi := (div_lt_iff₀ hsqrt_pos).mp hx |>.le
  have hv : 2 * R ^ 2 ≤ 2 * Real.pi * x ^ 2 := by
    have := pow_le_pow_left₀ hR hRx 2
    rw [mul_pow, hsq] at this
    linarith
  exact abs_of_nonneg (mul_nonneg (hpos _ hv) (le_of_lt (Real.exp_pos _)))

theorem tail_nonneg_posPart {p : QPoly} {Γ : ℚ} {S : QPoly}
    (hcheck : antiderivCheck p Γ S = true) {R : ℝ} (hR : 0 ≤ R)
    (hpos : ∀ v : ℝ, 2 * R ^ 2 ≤ v → 0 ≤ QPoly.evalR p v) :
    2 * ∫ x in Set.Ioi (R / Real.sqrt Real.pi), max (gaussianFn p x) 0 =
      (Γ : ℝ) - antiderivFn Γ S R := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  rw [← two_mul_integral_Ioi_gaussianFn_eq hcheck R]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hRx : R ≤ x * Real.sqrt Real.pi := (div_lt_iff₀ hsqrt_pos).mp hx |>.le
  have hv : 2 * R ^ 2 ≤ 2 * Real.pi * x ^ 2 := by
    have := pow_le_pow_left₀ hR hRx 2
    rw [mul_pow, hsq] at this
    linarith
  exact max_eq_left (mul_nonneg (hpos _ hv) (le_of_lt (Real.exp_pos _)))

theorem tail_nonpos_abs {p : QPoly} {Γ : ℚ} {S : QPoly}
    (hcheck : antiderivCheck p Γ S = true) {R : ℝ} (hR : 0 ≤ R)
    (hneg : ∀ v : ℝ, 2 * R ^ 2 ≤ v → QPoly.evalR p v ≤ 0) :
    2 * ∫ x in Set.Ioi (R / Real.sqrt Real.pi), |gaussianFn p x| =
      -((Γ : ℝ) - antiderivFn Γ S R) := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  rw [← two_mul_integral_Ioi_gaussianFn_eq hcheck R, ← mul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hRx : R ≤ x * Real.sqrt Real.pi := (div_lt_iff₀ hsqrt_pos).mp hx |>.le
  have hv : 2 * R ^ 2 ≤ 2 * Real.pi * x ^ 2 := by
    have := pow_le_pow_left₀ hR hRx 2
    rw [mul_pow, hsq] at this
    linarith
  exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (hneg _ hv) (le_of_lt (Real.exp_pos _)))

theorem tail_nonpos_posPart {p : QPoly} {R : ℝ} (hR : 0 ≤ R)
    (hneg : ∀ v : ℝ, 2 * R ^ 2 ≤ v → QPoly.evalR p v ≤ 0) :
    2 * ∫ x in Set.Ioi (R / Real.sqrt Real.pi), max (gaussianFn p x) 0 = 0 := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  suffices h : ∫ x in Set.Ioi (R / Real.sqrt Real.pi), max (gaussianFn p x) 0 = 0 by
    rw [h, mul_zero]
  trans (∫ _ in Set.Ioi (R / Real.sqrt Real.pi), (0 : ℝ))
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hRx : R ≤ x * Real.sqrt Real.pi := (div_lt_iff₀ hsqrt_pos).mp hx |>.le
    have hv : 2 * R ^ 2 ≤ 2 * Real.pi * x ^ 2 := by
      have := pow_le_pow_left₀ hR hRx 2
      rw [mul_pow, hsq] at this
      linarith
    exact max_eq_right (mul_nonpos_of_nonpos_of_nonneg (hneg _ hv) (le_of_lt (Real.exp_pos _)))
  · simp

end Fourier
