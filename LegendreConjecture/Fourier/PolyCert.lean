module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic

/-!
# Certified Rational Polynomials & Zero-Subdivision Möbius/Shift Positivity

This module provides computable exact `ℚ`-polynomial operations backed by `List ℚ`
(low-to-high degree: `[c₀, c₁, ..., c_d]` represents `∑ c_k x^k`), together with
kernel-verified positivity certificates on bounded intervals `[a, b]` (via the
Möbius transform `(1 + t)^d P((a + b*t)/(1 + t))`) and half-lines `[R, ∞)` (via
the shifted polynomial `P(R + t)`).
-/

@[expose] public section

namespace Fourier

/-- A polynomial over `ℚ`, stored as a list of coefficients `[c₀, c₁, ..., c_d]`. -/
abbrev QPoly := List ℚ

namespace QPoly

/-- Horner evaluation of a `QPoly` at a real number `x`. -/
def evalR : QPoly → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalR cs x

/-- Horner evaluation of a `QPoly` at a complex number `z`. -/
def evalC : QPoly → ℂ → ℂ
  | [], _ => 0
  | c :: cs, z => (c : ℂ) + z * evalC cs z

/-- Horner evaluation of a `QPoly` at a rational number `q`. -/
def evalQ : QPoly → ℚ → ℚ
  | [], _ => 0
  | c :: cs, q => c + q * evalQ cs q

@[simp] theorem evalR_nil (x : ℝ) : evalR [] x = 0 := rfl
@[simp] theorem evalR_cons (c : ℚ) (cs : QPoly) (x : ℝ) :
    evalR (c :: cs) x = (c : ℝ) + x * evalR cs x := rfl

@[simp] theorem evalC_nil (z : ℂ) : evalC [] z = 0 := rfl
@[simp] theorem evalC_cons (c : ℚ) (cs : QPoly) (z : ℂ) :
    evalC (c :: cs) z = (c : ℂ) + z * evalC cs z := rfl

theorem evalC_ofReal (p : QPoly) (x : ℝ) : evalC p (x : ℂ) = (evalR p x : ℂ) := by
  induction p with
  | nil => simp
  | cons c cs ih => simp [ih]

theorem evalR_ratCast (p : QPoly) (q : ℚ) : evalR p (q : ℝ) = ((evalQ p q : ℚ) : ℝ) := by
  induction p with
  | nil => simp [evalQ]
  | cons c cs ih => simp [evalQ, ih]

/-- Continuity of `evalR p`. -/
theorem continuous_evalR (p : QPoly) : Continuous (evalR p) := by
  induction p with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

/-- Pointwise addition of `QPoly`. -/
def add : QPoly → QPoly → QPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: add as bs

/-- Scalar multiplication of `QPoly`. -/
def scale (s : ℚ) : QPoly → QPoly
  | [] => []
  | c :: cs => (s * c) :: scale s cs

/-- Negation of `QPoly`. -/
def neg (p : QPoly) : QPoly := scale (-1) p

/-- Subtraction of `QPoly`. -/
def sub (p q : QPoly) : QPoly := add p (neg q)

/-- Multiplication by `X`: shifts coefficients right by one. -/
def mulX (p : QPoly) : QPoly := 0 :: p

/-- Multiplication by the linear factor `a + b * X`. -/
def mulLin (a b : ℚ) (p : QPoly) : QPoly := add (scale a p) (mulX (scale b p))

/-- Polynomial multiplication. -/
def mul : QPoly → QPoly → QPoly
  | [], _ => []
  | c :: cs, q => add (scale c q) (mulX (mul cs q))

/-- Formal derivative helper multiplying coefficient `j` by `k + j`. -/
def derivAux (k : ℕ) : QPoly → QPoly
  | [] => []
  | c :: cs => ((k : ℚ) * c) :: derivAux (k + 1) cs

/-- Formal derivative of `QPoly`. -/
def deriv : QPoly → QPoly
  | [] => []
  | _ :: cs => derivAux 1 cs

/-- Composition `P(2 * u)`. -/
def compTwoXAux (pow2 : ℚ) : QPoly → QPoly
  | [] => []
  | c :: cs => (pow2 * c) :: compTwoXAux (2 * pow2) cs

/-- Composition `P(2 * u)`. -/
def compTwoX (p : QPoly) : QPoly := compTwoXAux 1 p

/-- Trim trailing zeros so canonical equality holds. -/
def trim : QPoly → QPoly
  | [] => []
  | c :: cs =>
    match trim cs with
    | [] => if c = 0 then [] else [c]
    | t => c :: t

/-- Extract the even-indexed coefficients `[c₀, c₂, c₄, ...]`. -/
def evenHalf : QPoly → QPoly
  | [] => []
  | [c] => [c]
  | c :: _ :: cs => c :: evenHalf cs

/-- Check that all odd-indexed coefficients vanish. -/
def isEvenPoly : QPoly → Bool
  | [] => true
  | [_] => true
  | _ :: o :: cs => (o == 0) && isEvenPoly cs

theorem evalR_add (p q : QPoly) (x : ℝ) : evalR (add p q) x = evalR p x + evalR q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a as ih =>
    cases q with
    | nil => simp [add]
    | cons b bs =>
      simp only [add, evalR_cons, Rat.cast_add, ih]
      ring

theorem evalR_scale (s : ℚ) (p : QPoly) (x : ℝ) : evalR (scale s p) x = (s : ℝ) * evalR p x := by
  induction p with
  | nil => simp [scale]
  | cons c cs ih =>
    simp only [scale, evalR_cons, Rat.cast_mul, ih]
    ring

theorem evalR_neg (p : QPoly) (x : ℝ) : evalR (neg p) x = -evalR p x := by
  simp [neg, evalR_scale]

theorem evalR_sub (p q : QPoly) (x : ℝ) : evalR (sub p q) x = evalR p x - evalR q x := by
  simp [sub, evalR_add, evalR_neg, sub_eq_add_neg]

theorem evalR_mulX (p : QPoly) (x : ℝ) : evalR (mulX p) x = x * evalR p x := by
  simp [mulX]

theorem evalR_mulLin (a b : ℚ) (p : QPoly) (x : ℝ) :
    evalR (mulLin a b p) x = ((a : ℝ) + (b : ℝ) * x) * evalR p x := by
  simp only [mulLin, evalR_add, evalR_scale, evalR_mulX]
  ring

theorem evalR_mul (p q : QPoly) (x : ℝ) : evalR (mul p q) x = evalR p x * evalR q x := by
  induction p with
  | nil => simp [mul]
  | cons c cs ih =>
    simp only [mul, evalR_add, evalR_scale, evalR_mulX, evalR_cons, ih]
    ring

theorem evalR_trim (p : QPoly) (x : ℝ) : evalR (trim p) x = evalR p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [trim]
    cases h : trim cs with
    | nil =>
      have hcs : evalR cs x = 0 := by rw [← ih, h]; rfl
      split_ifs with hc
      · simp [hc, hcs]
      · simp [hcs]
    | cons d ds =>
      simp only [evalR_cons, ← ih, h]

/-- Boolean equality of two `QPoly`s up to trailing zeros. -/
def polyEq (p q : QPoly) : Bool := trim p == trim q

theorem evalR_eq_of_polyEq {p q : QPoly} (h : polyEq p q = true) (x : ℝ) :
    evalR p x = evalR q x := by
  have htrim : trim p = trim q := by simpa [polyEq] using h
  rw [← evalR_trim p, ← evalR_trim q, htrim]

theorem evalC_eq_of_polyEq {p q : QPoly} (h : polyEq p q = true) (x : ℝ) :
    evalC p (x : ℂ) = evalC q (x : ℂ) := by
  rw [evalC_ofReal, evalC_ofReal, evalR_eq_of_polyEq h]

private theorem evalR_derivAux_succ (p : QPoly) (k : ℕ) (x : ℝ) :
    evalR (derivAux (k + 1) p) x = evalR p x + evalR (derivAux k p) x := by
  induction p generalizing k with
  | nil => simp [derivAux]
  | cons c cs ih =>
    simp only [derivAux, evalR_cons, Nat.cast_add, Nat.cast_one, Rat.cast_mul, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one, ih]
    ring

private theorem evalR_derivAux_zero (p : QPoly) (x : ℝ) :
    evalR (derivAux 0 p) x = x * evalR (deriv p) x := by
  cases p with
  | nil => simp [derivAux, deriv]
  | cons c cs => simp [derivAux, deriv]

/-- Exact derivative of `evalR p` is `evalR (deriv p)`. -/
theorem hasDerivAt_evalR (p : QPoly) (x : ℝ) :
    HasDerivAt (fun t => evalR p t) (evalR (deriv p) x) x := by
  induction p with
  | nil =>
    simpa [deriv] using hasDerivAt_const x (0 : ℝ)
  | cons c cs ih =>
    have h1 : HasDerivAt (fun t => (c : ℝ) + t * evalR cs t)
        (0 + (1 * evalR cs x + x * evalR (deriv cs) x)) x :=
      (hasDerivAt_const x (c : ℝ)).add ((hasDerivAt_id x).mul ih)
    have heq : 0 + (1 * evalR cs x + x * evalR (deriv cs) x) = evalR (deriv (c :: cs)) x := by
      change 0 + (1 * evalR cs x + x * evalR (deriv cs) x) = evalR (derivAux 1 cs) x
      rw [evalR_derivAux_succ cs 0 x, evalR_derivAux_zero cs x]
      ring
    simpa only [evalR_cons, heq] using h1

private theorem evalR_compTwoXAux (p : QPoly) (pow2 : ℚ) (u : ℝ) :
    evalR (compTwoXAux pow2 p) u = (pow2 : ℝ) * evalR p (2 * u) := by
  induction p generalizing pow2 with
  | nil => simp [compTwoXAux]
  | cons c cs ih =>
    simp only [compTwoXAux, evalR_cons, Rat.cast_mul, Rat.cast_ofNat, ih]
    ring

theorem evalR_compTwoX (p : QPoly) (u : ℝ) : evalR (compTwoX p) u = evalR p (2 * u) := by
  simpa [compTwoX] using evalR_compTwoXAux p 1 u

theorem evalR_evenHalf_of_isEvenPoly (p : QPoly) (he : isEvenPoly p = true) (x : ℝ) :
    evalR (evenHalf p) (x ^ 2) = evalR p x := by
  match p with
  | [] => simp [evenHalf]
  | [c] => simp [evenHalf]
  | c :: o :: cs =>
    simp only [isEvenPoly, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with ⟨ho, hcs⟩
    have ih := evalR_evenHalf_of_isEvenPoly cs hcs x
    simp only [evenHalf, evalR_cons, ho, Rat.cast_zero, zero_add, ih]
    ring

/-! ### Coefficient-wise Nonnegativity, Möbius Transform, and Tail Shift -/

/-- Decidable check that every coefficient of `p` is nonnegative. -/
def allNonneg (p : QPoly) : Bool := p.all (fun c => decide (0 ≤ c))

theorem evalR_nonneg_of_allNonneg {p : QPoly} (hp : allNonneg p = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evalR p x := by
  induction p with
  | nil => simp
  | cons c cs ih =>
    simp only [allNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hp.1
    have hcs : 0 ≤ evalR cs x := ih hp.2
    simp only [evalR_cons]
    positivity

/-- `(1 + X)^n` as a `QPoly`. -/
def powOnePlusX : ℕ → QPoly
  | 0 => [1]
  | n + 1 => mulLin 1 1 (powOnePlusX n)

theorem evalR_powOnePlusX (n : ℕ) (t : ℝ) :
    evalR (powOnePlusX n) t = (1 + t) ^ n := by
  induction n with
  | zero => simp [powOnePlusX]
  | succ n ih =>
    simp only [powOnePlusX, evalR_mulLin, Rat.cast_one, one_mul, ih, pow_succ]
    ring

/-- Möbius transform `(1 + t)^{deg} * p((a + b*t)/(1 + t))` sending `t ∈ [0, ∞)` to `x ∈ [a, b)`. -/
def mobiusPoly : QPoly → ℚ → ℚ → QPoly
  | [], _, _ => []
  | [c], _, _ => [c]
  | c :: d :: ds, a, b =>
      add (scale c (powOnePlusX (ds.length + 1))) (mulLin a b (mobiusPoly (d :: ds) a b))

theorem evalR_mobiusPoly (p : QPoly) (a b : ℚ) (t : ℝ) (ht : 1 + t ≠ 0) :
    evalR (mobiusPoly p a b) t =
      (1 + t) ^ (p.length - 1) * evalR p (((a : ℝ) + (b : ℝ) * t) / (1 + t)) := by
  match p with
  | [] => simp [mobiusPoly]
  | [c] => simp [mobiusPoly]
  | c :: d :: ds =>
    have ih := evalR_mobiusPoly (d :: ds) a b t ht
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    simp only [mobiusPoly, evalR_add, evalR_scale, evalR_powOnePlusX, evalR_mulLin]
    rw [ih]
    conv_rhs => rw [evalR_cons]
    have hdiv : ((a : ℝ) + (b : ℝ) * t) * ((1 + t) ^ ds.length *
        evalR (d :: ds) (((a : ℝ) + (b : ℝ) * t) / (1 + t))) =
        (1 + t) ^ (ds.length + 1) *
        ((((a : ℝ) + (b : ℝ) * t) / (1 + t)) *
          evalR (d :: ds) (((a : ℝ) + (b : ℝ) * t) / (1 + t))) := by
      rw [pow_succ]
      field_simp [ht]
    rw [hdiv]
    ring

/-- **Zero-subdivision Möbius positivity certificate**:
if `a < b` and `mobiusPoly p a b` has all nonnegative coefficients, then `p(x) ≥ 0` on `[a, b]`. -/
theorem nonneg_on_Icc_of_mobius {p : QPoly} {a b : ℚ} (hab : a < b)
    (hm : allNonneg (mobiusPoly p a b) = true) :
    ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), 0 ≤ evalR p x := by
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hIco : ∀ x ∈ Set.Ico (a : ℝ) (b : ℝ), 0 ≤ evalR p x := by
    intro x ⟨hax, hxb⟩
    set t : ℝ := (x - (a : ℝ)) / ((b : ℝ) - x)
    have hbx_pos : 0 < (b : ℝ) - x := sub_pos.mpr hxb
    have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) (le_of_lt hbx_pos)
    have h1t_pos : 0 < 1 + t := by linarith
    have h1t_ne : 1 + t ≠ 0 := ne_of_gt h1t_pos
    have hx_eq : ((a : ℝ) + (b : ℝ) * t) / (1 + t) = x := by
      have hbx_ne : (b : ℝ) - x ≠ 0 := ne_of_gt hbx_pos
      have hba_ne : (b : ℝ) - (a : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr habR)
      simp only [t]
      field_simp [hbx_ne, hba_ne]
      ring
    have hmob : 0 ≤ evalR (mobiusPoly p a b) t := evalR_nonneg_of_allNonneg hm ht_nonneg
    rw [evalR_mobiusPoly p a b t h1t_ne, hx_eq] at hmob
    have hpow_pos : 0 < (1 + t) ^ (p.length - 1) := pow_pos h1t_pos _
    exact nonneg_of_mul_nonneg_right hmob hpow_pos
  intro x ⟨hax, hxb⟩
  rcases eq_or_lt_of_le hxb with rfl | hlt
  · -- Deduce `0 ≤ evalR p b` from continuity of `evalR p` on `[a, b)`
    have hmem : (b : ℝ) ∈ closure (Set.Ico (a : ℝ) (b : ℝ)) := by
      rw [closure_Ico (ne_of_lt habR)]
      exact ⟨le_of_lt habR, le_rfl⟩
    have hclosed : IsClosed {y : ℝ | 0 ≤ evalR p y} :=
      isClosed_le continuous_const (continuous_evalR p)
    exact hclosed.closure_subset_iff.mpr hIco hmem
  · exact hIco x ⟨hax, hlt⟩

/-- Möbius nonpositivity certificate on `[a, b]`. -/
theorem nonpos_on_Icc_of_mobius {p : QPoly} {a b : ℚ} (hab : a < b)
    (hm : allNonneg (mobiusPoly (neg p) a b) = true) :
    ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), evalR p x ≤ 0 := by
  intro x hx
  have h := nonneg_on_Icc_of_mobius hab hm x hx
  rw [evalR_neg] at h
  linarith

/-- Möbius upper-bound certificate `p(x) ≤ M` on `[a, b]`. -/
theorem le_on_Icc_of_mobius {p : QPoly} {M a b : ℚ} (hab : a < b)
    (hm : allNonneg (mobiusPoly (sub [M] p) a b) = true) :
    ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), evalR p x ≤ (M : ℝ) := by
  intro x hx
  have h := nonneg_on_Icc_of_mobius hab hm x hx
  rw [evalR_sub, evalR_cons, evalR_nil, mul_zero, add_zero] at h
  linarith

/-- Möbius box-bound certificate `|p(x)| ≤ M` on `[a, b]`. -/
theorem abs_le_on_Icc_of_mobius {p : QPoly} {M a b : ℚ} (hab : a < b)
    (hhi : allNonneg (mobiusPoly (sub [M] p) a b) = true)
    (hlo : allNonneg (mobiusPoly (add [M] p) a b) = true) :
    ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), |evalR p x| ≤ (M : ℝ) := by
  intro x hx
  have h1 := le_on_Icc_of_mobius hab hhi x hx
  have h2 := nonneg_on_Icc_of_mobius hab hlo x hx
  rw [evalR_add, evalR_cons, evalR_nil, mul_zero, add_zero] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Shifted polynomial `p(R + t)` for certifying sign on the unbounded tail `[R, ∞)`. -/
def shiftPoly : QPoly → ℚ → QPoly
  | [], _ => []
  | c :: cs, R => add [c] (mulLin R 1 (shiftPoly cs R))

theorem evalR_shiftPoly (p : QPoly) (R : ℚ) (t : ℝ) :
    evalR (shiftPoly p R) t = evalR p ((R : ℝ) + t) := by
  induction p with
  | nil => simp [shiftPoly]
  | cons c cs ih =>
    simp only [shiftPoly, evalR_add, evalR_cons, evalR_nil, mul_zero, add_zero,
      evalR_mulLin, Rat.cast_one, one_mul, ih]

/-- Tail nonnegativity certificate on `[R, ∞)`. -/
theorem nonneg_on_Ici_of_shift {p : QPoly} {R : ℚ}
    (hs : allNonneg (shiftPoly p R) = true) :
    ∀ x : ℝ, (R : ℝ) ≤ x → 0 ≤ evalR p x := by
  intro x hx
  have ht : 0 ≤ x - (R : ℝ) := sub_nonneg.mpr hx
  have h := evalR_nonneg_of_allNonneg hs ht
  rw [evalR_shiftPoly, add_sub_cancel] at h
  exact h

/-- Tail nonpositivity certificate on `[R, ∞)`. -/
theorem nonpos_on_Ici_of_shift {p : QPoly} {R : ℚ}
    (hs : allNonneg (shiftPoly (neg p) R) = true) :
    ∀ x : ℝ, (R : ℝ) ≤ x → evalR p x ≤ 0 := by
  intro x hx
  have h := nonneg_on_Ici_of_shift hs x hx
  rw [evalR_neg] at h
  linarith

end QPoly
end Fourier
