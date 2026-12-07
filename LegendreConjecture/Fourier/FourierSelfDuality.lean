module

public import LegendreConjecture.Fourier.PolyCert
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Tactic

/-!
# Exact Fourier Self-Duality of the Gaussian–Polynomial / Laguerre–Hermite Eigenbasis

For any rational polynomial `P ∈ ℚ[X]`, define the real-valued Schwartz function
`gaussianFn P x = P(2π x²) * exp(-π x²)` and its complex cast `gaussianFnC P x`.

Using Mathlib's:
- `fourier_gaussian_pi`
- `Real.iteratedDeriv_fourier`
- `Polynomial.deriv_gaussian_eq_hermite_mul_gaussian`

this module proves unconditionally (with zero `sorry` and zero custom axioms) that
`𝓕 (gaussianFnC P) = gaussianFnC (fourierPoly P)` for EVERY `P : QPoly`,
where `fourierPoly : QPoly → QPoly` is a computable exact rational linear map!
-/

@[expose] public section

namespace Fourier

open Real Complex MeasureTheory FourierTransform Polynomial

/-! ### Part 1: Computable Hermite & Fourier Polynomial Map -/

/-- Check that all even-indexed coefficients vanish (odd polynomial). -/
def QPoly.isOddPoly : QPoly → Bool
  | [] => true
  | e :: cs => (e == 0) && QPoly.isEvenPoly cs

private theorem QPoly.add_nil (p : QPoly) : QPoly.add p [] = p := by
  cases p <;> rfl

private theorem isEven_add {p q : QPoly}
    (hp : QPoly.isEvenPoly p = true) (hq : QPoly.isEvenPoly q = true) :
    QPoly.isEvenPoly (QPoly.add p q) = true := by
  match p, q with
  | [], _ => simpa [QPoly.add] using hq
  | _, [] => simpa [QPoly.add_nil] using hp
  | [a], [b] => simp [QPoly.add, QPoly.isEvenPoly]
  | [a], b :: o :: bs =>
    simp only [QPoly.isEvenPoly, Bool.and_eq_true, beq_iff_eq] at hq
    simp [QPoly.add, QPoly.isEvenPoly, hq.1, hq.2]
  | a :: o :: as, [b] =>
    simp only [QPoly.isEvenPoly, Bool.and_eq_true, beq_iff_eq] at hp
    simp [QPoly.add, QPoly.isEvenPoly, hp.1, hp.2]
  | a :: oa :: as, b :: ob :: bs =>
    simp only [QPoly.isEvenPoly, Bool.and_eq_true, beq_iff_eq] at hp hq
    simp only [QPoly.add, QPoly.isEvenPoly, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [hp.1, hq.1]; ring, isEven_add hp.2 hq.2⟩

private theorem isOdd_add {p q : QPoly}
    (hp : QPoly.isOddPoly p = true) (hq : QPoly.isOddPoly q = true) :
    QPoly.isOddPoly (QPoly.add p q) = true := by
  match p, q with
  | [], _ => simpa [QPoly.add] using hq
  | _, [] => simpa [QPoly.add_nil] using hp
  | a :: as, b :: bs =>
    simp only [QPoly.isOddPoly, Bool.and_eq_true, beq_iff_eq] at hp hq
    simp only [QPoly.add, QPoly.isOddPoly, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [hp.1, hq.1]; ring, isEven_add hp.2 hq.2⟩

private theorem isEven_scale (s : ℚ) {p : QPoly} (hp : QPoly.isEvenPoly p = true) :
    QPoly.isEvenPoly (QPoly.scale s p) = true := by
  match p with
  | [] => simp [QPoly.scale, QPoly.isEvenPoly]
  | [a] => simp [QPoly.scale, QPoly.isEvenPoly]
  | a :: o :: as =>
    simp only [QPoly.isEvenPoly, Bool.and_eq_true, beq_iff_eq] at hp
    simp only [QPoly.scale, QPoly.isEvenPoly, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [hp.1, mul_zero], isEven_scale s hp.2⟩

private theorem isOdd_scale (s : ℚ) {p : QPoly} (hp : QPoly.isOddPoly p = true) :
    QPoly.isOddPoly (QPoly.scale s p) = true := by
  match p with
  | [] => simp [QPoly.scale, QPoly.isOddPoly]
  | a :: as =>
    simp only [QPoly.isOddPoly, Bool.and_eq_true, beq_iff_eq] at hp
    simp only [QPoly.scale, QPoly.isOddPoly, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [hp.1, mul_zero], isEven_scale s hp.2⟩

private theorem isOdd_mulX {p : QPoly} (hp : QPoly.isEvenPoly p = true) :
    QPoly.isOddPoly (QPoly.mulX p) = true := by
  simp [QPoly.mulX, QPoly.isOddPoly, hp]

private theorem isEven_mulX {p : QPoly} (hp : QPoly.isOddPoly p = true) :
    QPoly.isEvenPoly (QPoly.mulX p) = true := by
  cases p with
  | nil => simp [QPoly.mulX, QPoly.isEvenPoly]
  | cons a as =>
    simp only [QPoly.isOddPoly, Bool.and_eq_true, beq_iff_eq] at hp
    simp [QPoly.mulX, QPoly.isEvenPoly, hp.1, hp.2]

private theorem isEven_derivAux (k : ℕ) {p : QPoly} (hp : QPoly.isEvenPoly p = true) :
    QPoly.isEvenPoly (QPoly.derivAux k p) = true := by
  match p with
  | [] => simp [QPoly.derivAux, QPoly.isEvenPoly]
  | [a] => simp [QPoly.derivAux, QPoly.isEvenPoly]
  | a :: o :: as =>
    simp only [QPoly.isEvenPoly, Bool.and_eq_true, beq_iff_eq] at hp
    simp only [QPoly.derivAux, QPoly.isEvenPoly, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [hp.1, mul_zero], isEven_derivAux (k + 2) hp.2⟩

private theorem isOdd_derivAux (k : ℕ) {p : QPoly} (hp : QPoly.isOddPoly p = true) :
    QPoly.isOddPoly (QPoly.derivAux k p) = true := by
  cases p with
  | nil => simp [QPoly.derivAux, QPoly.isOddPoly]
  | cons a as =>
    simp only [QPoly.isOddPoly, Bool.and_eq_true, beq_iff_eq] at hp
    simp only [QPoly.derivAux, QPoly.isOddPoly, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [hp.1, mul_zero], isEven_derivAux (k + 1) hp.2⟩

private theorem isOdd_deriv {p : QPoly} (hp : QPoly.isEvenPoly p = true) :
    QPoly.isOddPoly (QPoly.deriv p) = true := by
  cases p with
  | nil => simp [QPoly.deriv, QPoly.isOddPoly]
  | cons a as =>
    cases as with
    | nil => simp [QPoly.deriv, QPoly.derivAux, QPoly.isOddPoly]
    | cons o bs =>
      simp only [QPoly.isEvenPoly, Bool.and_eq_true, beq_iff_eq] at hp
      have hodd : QPoly.isOddPoly (o :: bs) = true := by simp [QPoly.isOddPoly, hp.1, hp.2]
      exact isOdd_derivAux 1 hodd

private theorem isEven_deriv {p : QPoly} (hp : QPoly.isOddPoly p = true) :
    QPoly.isEvenPoly (QPoly.deriv p) = true := by
  cases p with
  | nil => simp [QPoly.deriv, QPoly.isEvenPoly]
  | cons a as =>
    simp only [QPoly.isOddPoly, Bool.and_eq_true, beq_iff_eq] at hp
    exact isEven_derivAux 1 hp.2

/-- Computable probabilists' Hermite polynomial `He_n` as a `QPoly`,
matching `Polynomial.hermite n`. -/
def hermiteQ : ℕ → QPoly
  | 0 => [1]
  | n + 1 => QPoly.sub (QPoly.mulX (hermiteQ n)) (QPoly.deriv (hermiteQ n))

/-- `hermiteQ n` evaluates identically to Mathlib's `Polynomial.hermite n`. -/
theorem evalR_hermiteQ (n : ℕ) (x : ℝ) :
    QPoly.evalR (hermiteQ n) x = Polynomial.aeval x (Polynomial.hermite n) := by
  induction n generalizing x with
  | zero => simp [hermiteQ]
  | succ n ih =>
    have hfun : (fun y : ℝ => QPoly.evalR (hermiteQ n) y) =
        (fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n)) := funext ih
    have hderiv : QPoly.evalR (QPoly.deriv (hermiteQ n)) x =
        Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)) := by
      have hd1 := (QPoly.hasDerivAt_evalR (hermiteQ n) x).deriv
      have hd2 : deriv (fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n)) x =
          Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)) :=
        (Polynomial.hasDerivAt_aeval (q := Polynomial.hermite n) (x := x)).deriv
      rw [← hd1, hfun, hd2]
    simp only [hermiteQ, QPoly.evalR_sub, QPoly.evalR_mulX, ih, hderiv,
      Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X]

/-- Parity of `hermiteQ`: even index gives even polynomial, odd index gives odd polynomial. -/
theorem hermiteQ_parity (k : ℕ) :
    QPoly.isEvenPoly (hermiteQ (2 * k)) = true ∧
    QPoly.isOddPoly (hermiteQ (2 * k + 1)) = true := by
  induction k with
  | zero =>
    constructor
    · simp [hermiteQ, QPoly.isEvenPoly]
    · decide
  | succ k ih =>
    have heven : QPoly.isEvenPoly (hermiteQ (2 * (k + 1))) = true := by
      change QPoly.isEvenPoly (QPoly.sub (QPoly.mulX (hermiteQ (2 * k + 1)))
        (QPoly.deriv (hermiteQ (2 * k + 1)))) = true
      exact isEven_add (isEven_mulX ih.2) (isEven_scale (-1) (isEven_deriv ih.2))
    have hodd : QPoly.isOddPoly (hermiteQ (2 * (k + 1) + 1)) = true := by
      change QPoly.isOddPoly (QPoly.sub (QPoly.mulX (hermiteQ (2 * (k + 1))))
        (QPoly.deriv (hermiteQ (2 * (k + 1))))) = true
      exact isOdd_add (isOdd_mulX heven) (isOdd_scale (-1) (isOdd_deriv heven))
    exact ⟨heven, hodd⟩

/-- Even half of `He_{2k}`: satisfies `evalR (evenHermiteQ k) (y^2) = aeval y (hermite (2*k))`. -/
def evenHermiteQ (k : ℕ) : QPoly := QPoly.evenHalf (hermiteQ (2 * k))

theorem evalR_evenHermiteQ (k : ℕ) (y : ℝ) :
    QPoly.evalR (evenHermiteQ k) (y ^ 2) = Polynomial.aeval y (Polynomial.hermite (2 * k)) := by
  rw [evenHermiteQ, QPoly.evalR_evenHalf_of_isEvenPoly _ (hermiteQ_parity k).1, evalR_hermiteQ]

/-- Exact rational Fourier polynomial map: sends `P = ∑ p_k v^k` to
`Q = ∑ (-1)^k p_k * evenHermiteQ k`, so `𝓕(P(2π x²) e^{-π x²})(t) = Q(2π t²) e^{-π t²}`. -/
def fourierPolyAux (k : ℕ) (sgn : ℚ) : QPoly → QPoly
  | [] => []
  | c :: cs =>
      QPoly.add (QPoly.scale (sgn * c) (evenHermiteQ k))
        (fourierPolyAux (k + 1) (-sgn) cs)

def fourierPoly (p : QPoly) : QPoly := fourierPolyAux 0 1 p

/-! ### Part 2: Gaussian Functions and Integrability -/

/-- Real-valued Gaussian–polynomial function `F_P(x) = P(2π x²) * exp(-π x²)`. -/
noncomputable def gaussianFn (p : QPoly) (x : ℝ) : ℝ :=
  QPoly.evalR p (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2)

/-- Complex-valued cast `x ↦ (F_P(x) : ℂ)`. -/
noncomputable def gaussianFnC (p : QPoly) (x : ℝ) : ℂ :=
  (gaussianFn p x : ℂ)

/-- Evenness of `gaussianFn p`. -/
theorem gaussianFn_neg (p : QPoly) (x : ℝ) : gaussianFn p (-x) = gaussianFn p x := by
  simp [gaussianFn]

/-- Value at `0`: `F_P(0) = P(0)`. -/
theorem gaussianFn_zero (p : QPoly) : gaussianFn p 0 = QPoly.evalR p 0 := by
  simp [gaussianFn]

/-- Continuity of `gaussianFn p`. -/
theorem continuous_gaussianFn (p : QPoly) : Continuous (gaussianFn p) := by
  unfold gaussianFn
  exact ((QPoly.continuous_evalR p).comp (continuous_const.mul (continuous_pow 2))).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))

/-- Integrability of `x ↦ x^m * exp(-π x²)` for every `m : ℕ`. -/
theorem integrable_pow_mul_exp_neg_pi_sq (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m * Real.exp (-Real.pi * x ^ 2)) := by
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdom : Integrable (fun x : ℝ => |x| ^ (m : ℝ) * Real.exp (-Real.pi * x ^ 2)) := by
    have hpos := integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos hm
    have heven : IntegrableOn (fun x : ℝ => |x| ^ (m : ℝ) * Real.exp (-Real.pi * x ^ 2))
        (Set.Ioi 0) :=
      hpos.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
    have hneg : IntegrableOn (fun x : ℝ => |x| ^ (m : ℝ) * Real.exp (-Real.pi * x ^ 2))
        (Set.Iio 0) := by
      have hcomp := heven.comp_neg
      rw [Set.neg_Ioi, neg_zero] at hcomp
      refine hcomp.congr_fun (fun x _ => ?_) measurableSet_Iio
      simp
    have hneg_Iic : IntegrableOn (fun x : ℝ => |x| ^ (m : ℝ) * Real.exp (-Real.pi * x ^ 2))
        (Set.Iic 0) := by
      rw [← Set.Iio_union_right]
      exact hneg.union (integrableOn_singleton (hx := by simp))
    have hunion : IntegrableOn (fun x : ℝ => |x| ^ (m : ℝ) * Real.exp (-Real.pi * x ^ 2))
        (Set.Iic 0 ∪ Set.Ioi 0) := hneg_Iic.union heven
    rw [Set.Iic_union_Ioi, integrableOn_univ] at hunion
    exact hunion
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((continuous_pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), Real.rpow_natCast]

/-- Integrability of `x ↦ (2π x²)^k * exp(-π x²)` for every `k : ℕ`. -/
theorem integrable_monomial_gaussian (k : ℕ) :
    Integrable (fun x : ℝ => (2 * Real.pi * x ^ 2) ^ k * Real.exp (-Real.pi * x ^ 2)) := by
  have h1 := (integrable_pow_mul_exp_neg_pi_sq (2 * k)).const_mul ((2 * Real.pi) ^ k)
  refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [mul_pow, pow_mul]
  ring

/-- Integrability of `gaussianFn p` for every `p : QPoly`. -/
theorem gaussianFn_integrable (p : QPoly) : Integrable (gaussianFn p) := by
  have hgen : ∀ (q : QPoly) (k : ℕ),
      Integrable (fun x : ℝ => (2 * Real.pi * x ^ 2) ^ k *
        QPoly.evalR q (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2)) := by
    intro q
    induction q with
    | nil =>
      intro k
      simp
    | cons c cs ih =>
      intro k
      have h1 := (integrable_monomial_gaussian k).const_mul (c : ℝ)
      have h2 := ih (k + 1)
      refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, QPoly.evalR_cons, pow_succ]
      ring
  refine (hgen p 0).congr (Filter.Eventually.of_forall fun x => ?_)
  simp [gaussianFn]

/-- Integrability of `gaussianFnC p` for every `p : QPoly`. -/
theorem gaussianFnC_integrable (p : QPoly) : Integrable (gaussianFnC p) := by
  exact Complex.ofRealCLM.integrable_comp (gaussianFn_integrable p)

/-! ### Part 3: Proof of `𝓕 (gaussianFnC p) = gaussianFnC (fourierPoly p)` -/

/-- Chain rule for iterated derivatives with linear scaling `t ↦ f (c * t)`. -/
private lemma iterate_deriv_comp_const_mul (f : ℝ → ℝ) (hf : ∀ m, Differentiable ℝ (deriv^[m] f))
    (c : ℝ) (n : ℕ) :
    ∀ t : ℝ, deriv^[n] (fun u => f (c * u)) t = c ^ n * deriv^[n] f (c * t) := by
  induction n with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    have hfun : deriv^[n] (fun u => f (c * u)) = fun u => c ^ n * deriv^[n] f (c * u) :=
      funext ih
    rw [Function.iterate_succ_apply', hfun, deriv_const_mul_field]
    have hd : HasDerivAt (fun u => deriv^[n] f (c * u)) (deriv (deriv^[n] f) (c * t) * c) t := by
      have h1 := (hf n (c * t)).hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ => c * u) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      exact h1.comp t h2
    rw [hd.deriv, Function.iterate_succ_apply', pow_succ]
    ring

/-- Complex cast commutes with iterated derivative on `ℝ → ℝ`. -/
private lemma iteratedDeriv_ofReal (f : ℝ → ℝ) (hf : ∀ m, Differentiable ℝ (deriv^[m] f)) (n : ℕ) :
    ∀ t : ℝ, iteratedDeriv n (fun u : ℝ => (f u : ℂ)) t = ((deriv^[n] f t : ℝ) : ℂ) := by
  induction n with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    rw [iteratedDeriv_succ, funext ih]
    have hd : HasDerivAt (fun u : ℝ => ((deriv^[n] f u : ℝ) : ℂ))
        ((deriv (deriv^[n] f) t : ℝ) : ℂ) t :=
      (hf n t).hasDerivAt.ofReal_comp
    rw [hd.deriv, Function.iterate_succ_apply']

/-- Iterated derivative of the base Gaussian `y ↦ exp(-(y^2 / 2))` is everywhere differentiable. -/
private lemma differentiable_iterate_deriv_std_gaussian (m : ℕ) :
    Differentiable ℝ (deriv^[m] (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))) := by
  have hfun : deriv^[m] (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) =
      fun x => (-1 : ℝ) ^ m * Polynomial.aeval x (Polynomial.hermite m) *
        Real.exp (-(x ^ 2 / 2)) :=
    funext (Polynomial.deriv_gaussian_eq_hermite_mul_gaussian m)
  rw [hfun]
  have hpoly : Differentiable ℝ (fun x : ℝ => Polynomial.aeval x (Polynomial.hermite m)) := by
    intro x
    exact (Polynomial.hasDerivAt_aeval (q := Polynomial.hermite m) (x := x)).differentiableAt
  exact ((differentiable_const _).mul hpoly).mul
    (Real.differentiable_exp.comp (((differentiable_pow 2).div_const 2).neg))

/-- Iterated derivative of `t ↦ exp(-π t²)` is everywhere differentiable. -/
private lemma differentiable_iterate_deriv_pi_gaussian (m : ℕ) :
    Differentiable ℝ (deriv^[m] (fun t : ℝ => Real.exp (-Real.pi * t ^ 2))) := by
  set c : ℝ := Real.sqrt (2 * Real.pi)
  have hc2 : c ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hrew : (fun t : ℝ => Real.exp (-Real.pi * t ^ 2)) =
      (fun t : ℝ => Real.exp (-((c * t) ^ 2 / 2))) := by
    ext t; congr 1; rw [mul_pow, hc2]; ring
  rw [hrew]
  have hfun : deriv^[m] (fun t : ℝ => Real.exp (-((c * t) ^ 2 / 2))) =
      fun t => c ^ m * deriv^[m] (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) (c * t) :=
    funext (iterate_deriv_comp_const_mul _ differentiable_iterate_deriv_std_gaussian c m)
  rw [hfun]
  exact (differentiable_const _).mul
    ((differentiable_iterate_deriv_std_gaussian m).comp (differentiable_id.const_mul c))

/-- **Monomial Fourier Eigenbasis Lemma**:
`𝓕 (x ↦ (2π x²)^k * exp(-π x²)) t = (-1)^k * evenHermiteQ(k)(2π t²) * exp(-π t²)`. -/
theorem fourier_monomial_gaussian (k : ℕ) (t : ℝ) :
    𝓕 (fun x : ℝ => (((2 * Real.pi * x ^ 2) ^ k * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) t =
      (((-1 : ℝ) ^ k * QPoly.evalR (evenHermiteQ k) (2 * Real.pi * t ^ 2) *
        Real.exp (-Real.pi * t ^ 2) : ℝ) : ℂ) := by
  -- Step 1: Base Gaussian Fourier transform from Mathlib's `fourier_gaussian_pi`
  have hbase : 𝓕 (fun x : ℝ => (Real.exp (-Real.pi * x ^ 2) : ℂ)) =
      fun u : ℝ => (Real.exp (-Real.pi * u ^ 2) : ℂ) := by
    have h := fourier_gaussian_pi (b := (1 : ℂ)) (by simp)
    ext u
    have hu := congr_fun h u
    simp only [mul_one, one_cpow, div_one, one_mul] at hu
    have hcast : ∀ y : ℝ,
        (Real.exp (-Real.pi * y ^ 2) : ℂ) = cexp (-(Real.pi : ℂ) * (y : ℂ) ^ 2) := by
      intro y; push_cast; rfl
    simp only [hcast]
    exact hu
  -- Step 2: Apply `Real.iteratedDeriv_fourier` at order `2 * k`
  have hint : ∀ (m : ℕ), m ≤ (2 * k : ℕ∞) →
      Integrable (fun x : ℝ => x ^ m • (Real.exp (-Real.pi * x ^ 2) : ℂ)) := by
    intro m _
    have hm := Complex.ofRealCLM.integrable_comp (integrable_pow_mul_exp_neg_pi_sq m)
    refine hm.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [Complex.real_smul]
  have hiter := Real.iteratedDeriv_fourier (N := (2 * k : ℕ∞)) hint le_rfl
  rw [hbase] at hiter
  have hiter_t := congr_fun hiter t
  -- Step 3: Evaluate LHS via `Polynomial.deriv_gaussian_eq_hermite_mul_gaussian`
  set c : ℝ := Real.sqrt (2 * Real.pi)
  have hc2 : c ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hrew : (fun u : ℝ => Real.exp (-Real.pi * u ^ 2)) =
      (fun u : ℝ => Real.exp (-((c * u) ^ 2 / 2))) := by
    ext u; congr 1; rw [mul_pow, hc2]; ring
  have hlhs : iteratedDeriv (2 * k) (fun u : ℝ => (Real.exp (-Real.pi * u ^ 2) : ℂ)) t =
      (((2 * Real.pi) ^ k * QPoly.evalR (evenHermiteQ k) (2 * Real.pi * t ^ 2) *
        Real.exp (-Real.pi * t ^ 2) : ℝ) : ℂ) := by
    rw [iteratedDeriv_ofReal _ differentiable_iterate_deriv_pi_gaussian (2 * k) t, hrew,
      iterate_deriv_comp_const_mul _ differentiable_iterate_deriv_std_gaussian c (2 * k) t,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian (2 * k) (c * t)]
    have hpow_c : c ^ (2 * k) = (2 * Real.pi) ^ k := by rw [pow_mul, hc2]
    have hneg1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hct2 : (c * t) ^ 2 = 2 * Real.pi * t ^ 2 := by rw [mul_pow, hc2]
    have hexp : -((c * t) ^ 2 / 2) = -Real.pi * t ^ 2 := by rw [hct2]; ring
    rw [hpow_c, hneg1, one_mul, hexp, ← evalR_evenHermiteQ k (c * t), hct2]
    congr 1
    ring
  -- Step 4: Simplify RHS `(-2π i x)^(2k) = (-1)^k * (2π)^k * (2π x²)^k`
  have hrhs_fun : (fun x : ℝ => (-2 * (Real.pi : ℂ) * I * (x : ℂ)) ^ (2 * k) •
        (Real.exp (-Real.pi * x ^ 2) : ℂ)) =
      fun x : ℝ => ((((-1 : ℝ) ^ k * (2 * Real.pi) ^ k : ℝ) : ℂ)) *
        ((((2 * Real.pi * x ^ 2) ^ k * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) := by
    ext x
    simp only [smul_eq_mul, pow_mul]
    have hsq : (-2 * (Real.pi : ℂ) * I * (x : ℂ)) ^ 2 =
        (-1 : ℂ) * (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ) * (x : ℂ) ^ 2) := by
      ring_nf; simp [Complex.I_sq]
    rw [hsq, mul_pow, mul_pow]
    push_cast
    ring
  rw [hlhs, hrhs_fun] at hiter_t
  -- Pull the nonzero constant `(-1)^k * (2π)^k` out of `𝓕` and cancel
  have hpull : 𝓕 (fun x : ℝ => ((((-1 : ℝ) ^ k * (2 * Real.pi) ^ k : ℝ) : ℂ)) *
        ((((2 * Real.pi * x ^ 2) ^ k * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ))) t =
      ((((-1 : ℝ) ^ k * (2 * Real.pi) ^ k : ℝ) : ℂ)) *
        𝓕 (fun x : ℝ => (((2 * Real.pi * x ^ 2) ^ k * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) t := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    have hfun : (fun v : ℝ => cexp (↑(-2 * Real.pi * v * t) * I) *
          (((((-1 : ℝ) ^ k * (2 * Real.pi) ^ k : ℝ) : ℂ)) *
            (((2 * Real.pi * v ^ 2) ^ k * Real.exp (-Real.pi * v ^ 2) : ℝ) : ℂ))) =
        fun v : ℝ => ((((-1 : ℝ) ^ k * (2 * Real.pi) ^ k : ℝ) : ℂ)) *
          (cexp (↑(-2 * Real.pi * v * t) * I) *
            (((2 * Real.pi * v ^ 2) ^ k * Real.exp (-Real.pi * v ^ 2) : ℝ) : ℂ)) := by
      ext v; ring
    rw [hfun, integral_const_mul]
  rw [hpull] at hiter_t
  have hconst_ne : ((((-1 : ℝ) ^ k * (2 * Real.pi) ^ k : ℝ) : ℂ)) ≠ 0 := by
    have h1 : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h2 : (2 * Real.pi) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt (by positivity))
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero h1 h2)
  apply mul_left_cancel₀ hconst_ne
  rw [← hiter_t]
  have hsign2 : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
    rw [← mul_pow]; norm_num
  have hreal : (2 * Real.pi) ^ k * QPoly.evalR (evenHermiteQ k) (2 * Real.pi * t ^ 2) *
        Real.exp (-Real.pi * t ^ 2) =
      ((-1 : ℝ) ^ k * (2 * Real.pi) ^ k) *
        ((-1 : ℝ) ^ k * QPoly.evalR (evenHermiteQ k) (2 * Real.pi * t ^ 2) *
          Real.exp (-Real.pi * t ^ 2)) := by
    calc (2 * Real.pi) ^ k * QPoly.evalR (evenHermiteQ k) (2 * Real.pi * t ^ 2) *
            Real.exp (-Real.pi * t ^ 2)
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (2 * Real.pi) ^ k *
            QPoly.evalR (evenHermiteQ k) (2 * Real.pi * t ^ 2) *
            Real.exp (-Real.pi * t ^ 2) := by rw [hsign2, one_mul]
      _ = ((-1 : ℝ) ^ k * (2 * Real.pi) ^ k) *
            ((-1 : ℝ) ^ k * QPoly.evalR (evenHermiteQ k) (2 * Real.pi * t ^ 2) *
              Real.exp (-Real.pi * t ^ 2)) := by ring
  exact_mod_cast hreal

/-- **Main Exact Fourier Self-Duality Theorem**:
For EVERY rational polynomial `p : QPoly`,
`𝓕 (gaussianFnC p) = gaussianFnC (fourierPoly p)`. -/
theorem fourier_gaussianFnC (p : QPoly) :
    𝓕 (gaussianFnC p) = gaussianFnC (fourierPoly p) := by
  have hgen : ∀ (q : QPoly) (k : ℕ) (sgn : ℚ),
      (sgn : ℝ) = (-1 : ℝ) ^ k →
      ∀ t : ℝ, 𝓕 (fun x : ℝ => (((2 * Real.pi * x ^ 2) ^ k *
          QPoly.evalR q (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) t =
        gaussianFnC (fourierPolyAux k sgn q) t := by
    intro q
    induction q with
    | nil =>
      intro k sgn _ t
      simp [fourierPolyAux, gaussianFnC, gaussianFn, Real.fourier_real_eq_integral_exp_smul]
    | cons c cs ih =>
      intro k sgn hsgn t
      have h1 : Integrable (fun x : ℝ => (c : ℂ) *
          (((2 * Real.pi * x ^ 2) ^ k * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) :=
        (Complex.ofRealCLM.integrable_comp (integrable_monomial_gaussian k)).const_mul (c : ℂ)
      have h2 : Integrable (fun x : ℝ => (((2 * Real.pi * x ^ 2) ^ (k + 1) *
          QPoly.evalR cs (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) := by
        have hcs : Integrable (fun x : ℝ => (2 * Real.pi * x ^ 2) ^ (k + 1) *
            QPoly.evalR cs (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2)) := by
          have : ∀ (r : QPoly) (m : ℕ),
              Integrable (fun x : ℝ => (2 * Real.pi * x ^ 2) ^ m *
                QPoly.evalR r (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2)) := by
            intro r
            induction r with
            | nil => intro m; simp
            | cons a as iha =>
              intro m
              have ha := (integrable_monomial_gaussian m).const_mul (a : ℝ)
              refine (ha.add (iha (m + 1))).congr (Filter.Eventually.of_forall fun x => ?_)
              simp only [Pi.add_apply, QPoly.evalR_cons, pow_succ]
              ring
          exact this cs (k + 1)
        exact Complex.ofRealCLM.integrable_comp hcs
      have hsplit : (fun x : ℝ => (((2 * Real.pi * x ^ 2) ^ k *
          QPoly.evalR (c :: cs) (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) =
          (fun x : ℝ => (c : ℂ) *
            (((2 * Real.pi * x ^ 2) ^ k * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) +
            (((2 * Real.pi * x ^ 2) ^ (k + 1) *
              QPoly.evalR cs (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) := by
        ext x
        simp only [QPoly.evalR_cons, pow_succ]
        push_cast
        ring
      rw [hsplit]
      have hadd : 𝓕 (fun x : ℝ => (c : ℂ) *
            (((2 * Real.pi * x ^ 2) ^ k * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) +
            (((2 * Real.pi * x ^ 2) ^ (k + 1) *
              QPoly.evalR cs (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) t =
          (c : ℂ) * 𝓕 (fun x : ℝ =>
            (((2 * Real.pi * x ^ 2) ^ k * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) t +
          𝓕 (fun x : ℝ => (((2 * Real.pi * x ^ 2) ^ (k + 1) *
            QPoly.evalR cs (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) t := by
        rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
          Real.fourier_real_eq_integral_exp_smul]
        simp only [smul_eq_mul, mul_add]
        have hnorm_exp : ∀ v : ℝ, ‖cexp (↑(-2 * Real.pi * v * t) * I)‖ = 1 := fun v =>
          Complex.norm_exp_ofReal_mul_I _
        have hi1 : Integrable (fun v : ℝ => cexp (↑(-2 * Real.pi * v * t) * I) *
            ((c : ℂ) * (((2 * Real.pi * v ^ 2) ^ k * Real.exp (-Real.pi * v ^ 2) : ℝ) : ℂ))) := by
          refine h1.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
          · exact ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul
              (continuous_const.mul
                (Complex.continuous_ofReal.comp (by fun_prop)))).aestronglyMeasurable
          · rw [norm_mul, hnorm_exp, one_mul]
        have hi2 : Integrable (fun v : ℝ => cexp (↑(-2 * Real.pi * v * t) * I) *
            (((2 * Real.pi * v ^ 2) ^ (k + 1) *
              QPoly.evalR cs (2 * Real.pi * v ^ 2) * Real.exp (-Real.pi * v ^ 2) : ℝ) : ℂ)) := by
          refine h2.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
          · exact ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul
              (Complex.continuous_ofReal.comp (by
                have := QPoly.continuous_evalR cs
                fun_prop))).aestronglyMeasurable
          · rw [norm_mul, hnorm_exp, one_mul]
        rw [integral_add hi1 hi2]
        congr 1
        have hfun : (fun v : ℝ => cexp (↑(-2 * Real.pi * v * t) * I) *
              ((c : ℂ) * (((2 * Real.pi * v ^ 2) ^ k * Real.exp (-Real.pi * v ^ 2) : ℝ) : ℂ))) =
            fun v : ℝ => (c : ℂ) * (cexp (↑(-2 * Real.pi * v * t) * I) *
              (((2 * Real.pi * v ^ 2) ^ k * Real.exp (-Real.pi * v ^ 2) : ℝ) : ℂ)) := by
          ext v; ring
        rw [hfun, integral_const_mul]
      rw [hadd, fourier_monomial_gaussian k t,
        ih (k + 1) (-sgn) (by rw [Rat.cast_neg, hsgn, pow_succ]; ring) t]
      simp only [fourierPolyAux, gaussianFnC, gaussianFn, QPoly.evalR_add, QPoly.evalR_scale,
        Rat.cast_mul, hsgn]
      push_cast
      ring
  ext t
  have h := hgen p 0 1 (by simp) t
  have hfun : (fun x : ℝ => (((2 * Real.pi * x ^ 2) ^ 0 *
      QPoly.evalR p (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) =
      gaussianFnC p := by
    ext x
    simp [gaussianFnC, gaussianFn]
  rw [hfun] at h
  exact h

/-- Corollary: if `polyEq (fourierPoly p) q = true`, then `𝓕 (gaussianFnC p) = gaussianFnC q`. -/
theorem fourier_gaussianFnC_of_polyEq {p q : QPoly}
    (h : QPoly.polyEq (fourierPoly p) q = true) :
    𝓕 (gaussianFnC p) = gaussianFnC q := by
  rw [fourier_gaussianFnC p]
  ext t
  simp only [gaussianFnC, gaussianFn, QPoly.evalR_eq_of_polyEq h]

/-! ### Part 4: Exact Laguerre Basis `L_k^{(-1/2)}` -/

/-- Exact rational generalized Laguerre polynomial `L_k^{(-1/2)}(v)`. -/
def laguerrePair : ℕ → QPoly × QPoly
  | 0 => ([1], [1 / 2, -1])
  | k + 1 =>
      let (lPrev, lCurr) := laguerrePair k
      let kq : ℚ := (k + 1 : ℕ)
      let t1 := QPoly.scale (2 * kq + 1 / 2) lCurr
      let t2 := QPoly.mulX lCurr
      let t3 := QPoly.scale (kq - 1 / 2) lPrev
      let lNext := QPoly.scale (1 / (kq + 1)) (QPoly.sub (QPoly.sub t1 t2) t3)
      (lCurr, lNext)

def laguerrePoly (k : ℕ) : QPoly := (laguerrePair k).1

/-- Build `P(v) = ∑_{k=0}^D c_k L_k^{(-1/2)}(v)`. -/
def laguerreComboAux (k : ℕ) : List ℚ → QPoly
  | [] => []
  | c :: cs => QPoly.add (QPoly.scale c (laguerrePoly k)) (laguerreComboAux (k + 1) cs)

def laguerreCombo (cs : List ℚ) : QPoly := laguerreComboAux 0 cs

/-- Build `Q(w) = ∑_{k=0}^D (-1)^k c_k L_k^{(-1/2)}(w)`. -/
def laguerreDualComboAux (k : ℕ) (sgn : ℚ) : List ℚ → QPoly
  | [] => []
  | c :: cs => QPoly.add (QPoly.scale (sgn * c) (laguerrePoly k))
      (laguerreDualComboAux (k + 1) (-sgn) cs)

def laguerreDualCombo (cs : List ℚ) : QPoly := laguerreDualComboAux 0 1 cs

end Fourier
