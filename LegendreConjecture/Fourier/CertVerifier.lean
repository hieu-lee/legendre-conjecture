module

public import LegendreConjecture.Fourier.TranscendentalBounds
public import Mathlib.Tactic

/-!
# Certified Piecewise Integral Verifier & Extremal Fourier Functional `C⁺(A)`

This module connects:
- `Fourier.PolyCert` (Möbius/shift positivity & box bounds),
- `Fourier.FourierSelfDuality` (`𝓕 (gaussianFnC P) = gaussianFnC Q`),
- `Fourier.Antiderivative` (symbolic FTC & tail limits), and
- `Fourier.TranscendentalBounds` (`ZInterval` enclosures of `exp`, `erf`, `antiderivFn`)

into a single computable certificate verifier (`checkAbsBound`, `checkTailPosBound`) and defines
the extremal Fourier functional `fourierRatio A F` and `Cplus A` for the RH/GRH prime-gap problem.
-/

@[expose] public section

namespace Fourier

open Real MeasureTheory FourierTransform

/-! ### Part 1: Extremal Fourier Functional `C⁺(A)` -/

/-- Admissibility predicate (following Carneiro–Milinovich–Soundararajan 2019) for an even,
continuous, integrable, real-valued test function `F : ℝ → ℝ` whose Fourier transform
`𝓕 (fun x => (F x : ℂ))` is real-valued (`(𝓕 F t).im = 0`) and integrable, with strictly
positive `L¹` norm. Continuity and `L¹`-integrability of `𝓕 F` guarantee Fourier inversion at
`0` and finiteness of the positive-part tail integral, preventing point-spike blowup. -/
def AdmissibleTestFn (F : ℝ → ℝ) : Prop :=
  Continuous F ∧
  Integrable F ∧
  Integrable (fun t : ℝ => (𝓕 (fun x : ℝ => (F x : ℂ)) t).re) ∧
  (∀ x : ℝ, F (-x) = F x) ∧
  0 < ∫ x : ℝ, |F x| ∧
  (∀ t : ℝ, (𝓕 (fun x : ℝ => (F x : ℂ)) t).im = 0)

/-- The Fourier prime-gap ratio for a real test function `F` and parameter `A : ℝ`:
`(F(0) - A * ∫_{|t| ≥ 1} max((𝓕 F t).re, 0) dt) / ∫ |F(x)| dx`. -/
noncomputable def fourierRatio (A : ℝ) (F : ℝ → ℝ) : ℝ :=
  (F 0 - A * ∫ t in {t : ℝ | 1 ≤ |t|}, max ((𝓕 (fun x : ℝ => (F x : ℂ)) t).re) 0) /
    ∫ x : ℝ, |F x|

/-- The extremal Fourier constant `C⁺(A) = sup { fourierRatio A F | AdmissibleTestFn F }`. -/
noncomputable def Cplus (A : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ F : ℝ → ℝ, AdmissibleTestFn F ∧ r = fourierRatio A F}

/-- For any `p : QPoly` with `0 < ∫ |gaussianFn p|`, `gaussianFn p` is an `AdmissibleTestFn`. -/
theorem gaussianFn_admissible (p : QPoly) (hpos : 0 < ∫ x : ℝ, |gaussianFn p x|) :
    AdmissibleTestFn (gaussianFn p) := by
  have hre : (fun t : ℝ => (𝓕 (fun x : ℝ => (gaussianFn p x : ℂ)) t).re) =
      gaussianFn (fourierPoly p) := by
    funext t
    have hft : 𝓕 (fun x : ℝ => (gaussianFn p x : ℂ)) t = gaussianFnC (fourierPoly p) t :=
      congr_fun (fourier_gaussianFnC p) t
    rw [hft]
    simp [gaussianFnC]
  refine ⟨continuous_gaussianFn p, gaussianFn_integrable p, ?_, gaussianFn_neg p, hpos, fun t => ?_⟩
  · rw [hre]
    exact gaussianFn_integrable (fourierPoly p)
  · have hft : 𝓕 (fun x : ℝ => (gaussianFn p x : ℂ)) t = gaussianFnC (fourierPoly p) t :=
      congr_fun (fourier_gaussianFnC p) t
    rw [hft]
    simp [gaussianFnC]

/-- If `gaussianFn p 0 ≠ 0`, then `0 < ∫ |gaussianFn p x| dx` (by continuity at `0`). -/
theorem integral_abs_gaussianFn_pos_of_zero_ne {p : QPoly} (h0 : QPoly.evalR p 0 ≠ 0) :
    0 < ∫ x : ℝ, |gaussianFn p x| := by
  have hcont : Continuous (fun x : ℝ => |gaussianFn p x|) := (continuous_gaussianFn p).abs
  have hnonneg : ∀ x : ℝ, 0 ≤ |gaussianFn p x| := fun x => abs_nonneg _
  have hpos0 : 0 < |gaussianFn p 0| := by
    rw [gaussianFn_zero]
    exact abs_pos.mpr h0
  exact integral_pos_of_integrable_nonneg_ne_zero hcont (gaussianFn_integrable p).abs hnonneg
    (ne_of_gt hpos0)

/-- Evaluation of `fourierRatio A (gaussianFn p)` using the exact rational Fourier dual `q`. -/
theorem fourierRatio_gaussianFn {A : ℝ} {p q : QPoly}
    (hft : QPoly.polyEq (fourierPoly p) q = true) :
    fourierRatio A (gaussianFn p) =
      (QPoly.evalR p 0 - A * ∫ t in {t : ℝ | 1 ≤ |t|}, max (gaussianFn q t) 0) /
        ∫ x : ℝ, |gaussianFn p x| := by
  unfold fourierRatio
  rw [gaussianFn_zero]
  have hre : ∀ t : ℝ, (𝓕 (fun x : ℝ => (gaussianFn p x : ℂ)) t).re = gaussianFn q t := by
    intro t
    have h := congr_fun (fourier_gaussianFnC_of_polyEq hft) t
    change (𝓕 (gaussianFnC p) t).re = gaussianFn q t
    rw [h]
    simp [gaussianFnC]
  simp_rw [hre]

/-! ### Part 2: Computable Segment Certificate Verifier -/

/-- A segment in the partition of `[z_start, ∞)` for `z = √π * x` (so `v = 2π x² = 2z²`). -/
inductive SegKind where
  | pos : ℚ → ℚ → SegKind
  | neg : ℚ → ℚ → SegKind
  | box : ℚ → ℚ → ℚ → SegKind
  deriving DecidableEq, Repr

/-- Check sign of `p` on `[2*cur², ∞)` by splitting into Möbius on `[2*cur², 2*R²]`
and shift on `[2*R², ∞)`. -/
def checkTailSign (p : QPoly) (tailPos : Bool) (cur R : ℚ) : Bool :=
  let sp := if tailPos then p else QPoly.neg p
  decide (cur < R) &&
    QPoly.allNonneg (QPoly.mobiusPoly sp (2 * cur ^ 2) (2 * R ^ 2)) &&
    QPoly.allNonneg (QPoly.shiftPoly sp (2 * R ^ 2))

private theorem tailSign_sound {p : QPoly} {tailPos : Bool} {cur R : ℚ}
    (hcur : 0 ≤ cur) (hcheck : checkTailSign p tailPos cur R = true) :
    (tailPos = true → ∀ v : ℝ, 2 * (cur : ℝ) ^ 2 ≤ v → 0 ≤ QPoly.evalR p v) ∧
    (tailPos = false → ∀ v : ℝ, 2 * (cur : ℝ) ^ 2 ≤ v → QPoly.evalR p v ≤ 0) := by
  simp only [checkTailSign, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨hlt, hmob⟩, hsh⟩
  have hvlt : (2 * cur ^ 2 : ℚ) < (2 * R ^ 2 : ℚ) := by nlinarith
  have hcurR : (cur : ℝ) < (R : ℝ) := by exact_mod_cast hlt
  have h2cur : ((2 * cur ^ 2 : ℚ) : ℝ) = 2 * (cur : ℝ) ^ 2 := by push_cast; ring
  have h2R : ((2 * R ^ 2 : ℚ) : ℝ) = 2 * (R : ℝ) ^ 2 := by push_cast; ring
  constructor
  · intro ht v hv
    subst ht
    simp only [ite_true] at hmob hsh
    by_cases hvR : v ≤ 2 * (R : ℝ) ^ 2
    · exact QPoly.nonneg_on_Icc_of_mobius hvlt hmob v ⟨by linarith, by linarith⟩
    · exact QPoly.nonneg_on_Ici_of_shift hsh v (by linarith)
  · intro hf v hv
    subst hf
    simp only [Bool.false_eq_true, ite_false] at hmob hsh
    by_cases hvR : v ≤ 2 * (R : ℝ) ^ 2
    · exact QPoly.nonpos_on_Icc_of_mobius hvlt hmob v ⟨by linarith, by linarith⟩
    · exact QPoly.nonpos_on_Ici_of_shift hsh v (by linarith)

/-- Compute a certified integer upper bound (at scale `B = 10^40`) for
`2 * ∫_{Ioi (cur / √π)} |gaussianFn p x| dx`. -/
def segUpperAbs (p : QPoly) (Γ : ℚ) (S : QPoly) (cur : ℚ) :
    List SegKind → Bool → ℚ → Option ℤ
  | [], tailPos, R =>
    if checkTailSign p tailPos cur R then
      let Icur := antiderivI Γ S cur
      let IG := ZInterval.ofRat Γ
      let diff := if tailPos then ZInterval.sub IG Icur else ZInterval.sub Icur IG
      some diff.hi
    else none
  | SegKind.pos a b :: rest, tailPos, R =>
    if cur == a && decide (a < b) &&
        QPoly.allNonneg (QPoly.mobiusPoly p (2 * a ^ 2) (2 * b ^ 2)) then
      let segHi := (ZInterval.sub (antiderivI Γ S b) (antiderivI Γ S a)).hi
      match segUpperAbs p Γ S b rest tailPos R with
      | some restHi => some (segHi + restHi)
      | none => none
    else none
  | SegKind.neg a b :: rest, tailPos, R =>
    if cur == a && decide (a < b) &&
        QPoly.allNonneg (QPoly.mobiusPoly (QPoly.neg p) (2 * a ^ 2) (2 * b ^ 2)) then
      let segHi := (ZInterval.sub (antiderivI Γ S a) (antiderivI Γ S b)).hi
      match segUpperAbs p Γ S b rest tailPos R with
      | some restHi => some (segHi + restHi)
      | none => none
    else none
  | SegKind.box a b M :: rest, tailPos, R =>
    if cur == a && decide (a < b) &&
        QPoly.allNonneg (QPoly.mobiusPoly (QPoly.sub [M] p) (2 * a ^ 2) (2 * b ^ 2)) &&
        QPoly.allNonneg (QPoly.mobiusPoly (QPoly.add [M] p) (2 * a ^ 2) (2 * b ^ 2)) then
      let boxI := ZInterval.mul
        (ZInterval.mul (ZInterval.mul twoDivSqrtPiI (ZInterval.ofRat M)) (expNegSqI a))
        (ZInterval.ofRat (b - a))
      match segUpperAbs p Γ S b rest tailPos R with
      | some restHi => some (boxI.hi + restHi)
      | none => none
    else none

theorem segUpperAbs_sound {p : QPoly} {Γ : ℚ} {S : QPoly}
    (hanti : antiderivCheck p Γ S = true)
    (segs : List SegKind) (tailPos : Bool) (R : ℚ) :
    ∀ {cur : ℚ} {ub : ℤ}, 0 ≤ cur →
      segUpperAbs p Γ S cur segs tailPos R = some ub →
      2 * ∫ x in Set.Ioi ((cur : ℝ) / Real.sqrt Real.pi), |gaussianFn p x| ≤
        (ub : ℝ) / (B : ℝ) := by
  induction segs with
  | nil =>
    intro cur ub hcur hEq
    cases tailPos with
    | true =>
      simp only [segUpperAbs, ite_true] at hEq
      split_ifs at hEq with htail
      simp only [Option.some.injEq] at hEq
      subst hEq
      have hcurR : (0 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hcur
      have hts := tailSign_sound hcur htail
      rw [tail_nonneg_abs hanti hcurR (hts.1 rfl)]
      exact (ZInterval.mem_sub (ZInterval.mem_ofRat Γ) (mem_antiderivI Γ S hcur)).2
    | false =>
      simp only [segUpperAbs, Bool.false_eq_true, ite_false] at hEq
      split_ifs at hEq with htail
      simp only [Option.some.injEq] at hEq
      subst hEq
      have hcurR : (0 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hcur
      have hts := tailSign_sound hcur htail
      rw [tail_nonpos_abs hanti hcurR (hts.2 rfl)]
      have hneg : -((Γ : ℝ) - antiderivFn Γ S (cur : ℝ)) = antiderivFn Γ S (cur : ℝ) - (Γ : ℝ) := by
        ring
      rw [hneg]
      exact (ZInterval.mem_sub (mem_antiderivI Γ S hcur) (ZInterval.mem_ofRat Γ)).2
  | cons seg rest ih =>
    intro cur ub hcur hEq
    cases seg with
    | pos a b =>
      simp only [segUpperAbs] at hEq
      split_ifs at hEq with hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hca, hab⟩, hmob⟩
      subst hca
      cases hrec : segUpperAbs p Γ S b rest tailPos R with
      | none => rw [hrec] at hEq; simp at hEq
      | some restHi =>
        rw [hrec] at hEq
        simp only [Option.some.injEq] at hEq
        subst hEq
        have haR : (0 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hcur
        have hb0 : 0 ≤ b := le_trans hcur (le_of_lt hab)
        have habR : (cur : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hab
        have hvlt : (2 * cur ^ 2 : ℚ) < (2 * b ^ 2 : ℚ) := by nlinarith
        have hpos : ∀ v ∈ Set.Icc (2 * (cur : ℝ) ^ 2) (2 * (b : ℝ) ^ 2), 0 ≤ QPoly.evalR p v := by
          intro v hv
          have h2a : ((2 * cur ^ 2 : ℚ) : ℝ) = 2 * (cur : ℝ) ^ 2 := by push_cast; ring
          have h2b : ((2 * b ^ 2 : ℚ) : ℝ) = 2 * (b : ℝ) ^ 2 := by push_cast; ring
          exact QPoly.nonneg_on_Icc_of_mobius hvlt hmob v ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [integral_Ioi_split (gaussianFn_integrable p).abs habR, mul_add,
          seg_nonneg_abs hanti haR habR hpos]
        have hseg := (ZInterval.mem_sub (mem_antiderivI Γ S hb0) (mem_antiderivI Γ S hcur)).2
        have hrest := ih hb0 hrec
        simp only [Int.cast_add, add_div]
        linarith
    | neg a b =>
      simp only [segUpperAbs] at hEq
      split_ifs at hEq with hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hca, hab⟩, hmob⟩
      subst hca
      cases hrec : segUpperAbs p Γ S b rest tailPos R with
      | none => rw [hrec] at hEq; simp at hEq
      | some restHi =>
        rw [hrec] at hEq
        simp only [Option.some.injEq] at hEq
        subst hEq
        have haR : (0 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hcur
        have hb0 : 0 ≤ b := le_trans hcur (le_of_lt hab)
        have habR : (cur : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hab
        have hvlt : (2 * cur ^ 2 : ℚ) < (2 * b ^ 2 : ℚ) := by nlinarith
        have hneg : ∀ v ∈ Set.Icc (2 * (cur : ℝ) ^ 2) (2 * (b : ℝ) ^ 2), QPoly.evalR p v ≤ 0 := by
          intro v hv
          have h2a : ((2 * cur ^ 2 : ℚ) : ℝ) = 2 * (cur : ℝ) ^ 2 := by push_cast; ring
          have h2b : ((2 * b ^ 2 : ℚ) : ℝ) = 2 * (b : ℝ) ^ 2 := by push_cast; ring
          exact QPoly.nonpos_on_Icc_of_mobius hvlt hmob v ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [integral_Ioi_split (gaussianFn_integrable p).abs habR, mul_add,
          seg_nonpos_abs hanti haR habR hneg]
        have hsw : -(antiderivFn Γ S (b : ℝ) - antiderivFn Γ S (cur : ℝ)) =
            antiderivFn Γ S (cur : ℝ) - antiderivFn Γ S (b : ℝ) := by ring
        rw [hsw]
        have hseg := (ZInterval.mem_sub (mem_antiderivI Γ S hcur) (mem_antiderivI Γ S hb0)).2
        have hrest := ih hb0 hrec
        simp only [Int.cast_add, add_div]
        linarith
    | box a b M =>
      simp only [segUpperAbs] at hEq
      split_ifs at hEq with hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hca, hab⟩, hhi⟩, hlo⟩
      subst hca
      cases hrec : segUpperAbs p Γ S b rest tailPos R with
      | none => rw [hrec] at hEq; simp at hEq
      | some restHi =>
        rw [hrec] at hEq
        simp only [Option.some.injEq] at hEq
        subst hEq
        have haR : (0 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hcur
        have hb0 : 0 ≤ b := le_trans hcur (le_of_lt hab)
        have habR : (cur : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hab
        have hvlt : (2 * cur ^ 2 : ℚ) < (2 * b ^ 2 : ℚ) := by nlinarith
        have hbox : ∀ v ∈ Set.Icc (2 * (cur : ℝ) ^ 2) (2 * (b : ℝ) ^ 2),
            |QPoly.evalR p v| ≤ (M : ℝ) := by
          intro v hv
          have h2a : ((2 * cur ^ 2 : ℚ) : ℝ) = 2 * (cur : ℝ) ^ 2 := by push_cast; ring
          have h2b : ((2 * b ^ 2 : ℚ) : ℝ) = 2 * (b : ℝ) ^ 2 := by push_cast; ring
          exact QPoly.abs_le_on_Icc_of_mobius hvlt hhi hlo v
            ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [integral_Ioi_split (gaussianFn_integrable p).abs habR, mul_add]
        have hseg1 := seg_box_abs haR habR hbox
        have hba : ZInterval.mem (ZInterval.ofRat (b - cur)) ((b : ℝ) - (cur : ℝ)) := by
          simpa using ZInterval.mem_ofRat (b - cur)
        have hseg2 := (ZInterval.mem_mul
          (ZInterval.mem_mul (ZInterval.mem_mul mem_twoDivSqrtPiI (ZInterval.mem_ofRat M))
            (mem_expNegSqI cur)) hba).2
        have hrest := ih hb0 hrec
        simp only [Int.cast_add, add_div]
        linarith

/-- Compute a certified integer upper bound (at scale `B = 10^40`) for
`2 * ∫_{Ioi (cur / √π)} max (gaussianFn q t) 0 dt`. -/
def segUpperPosPart (q : QPoly) (Γ : ℚ) (S : QPoly) (cur : ℚ) :
    List SegKind → Bool → ℚ → Option ℤ
  | [], tailPos, R =>
    if checkTailSign q tailPos cur R then
      if tailPos then
        some (ZInterval.sub (ZInterval.ofRat Γ) (antiderivI Γ S cur)).hi
      else
        some 0
    else none
  | SegKind.pos a b :: rest, tailPos, R =>
    if cur == a && decide (a < b) &&
        QPoly.allNonneg (QPoly.mobiusPoly q (2 * a ^ 2) (2 * b ^ 2)) then
      let segHi := (ZInterval.sub (antiderivI Γ S b) (antiderivI Γ S a)).hi
      match segUpperPosPart q Γ S b rest tailPos R with
      | some restHi => some (segHi + restHi)
      | none => none
    else none
  | SegKind.neg a b :: rest, tailPos, R =>
    if cur == a && decide (a < b) &&
        QPoly.allNonneg (QPoly.mobiusPoly (QPoly.neg q) (2 * a ^ 2) (2 * b ^ 2)) then
      segUpperPosPart q Γ S b rest tailPos R
    else none
  | SegKind.box a b M :: rest, tailPos, R =>
    if cur == a && decide (a < b) &&
        QPoly.allNonneg (QPoly.mobiusPoly (QPoly.sub [M] q) (2 * a ^ 2) (2 * b ^ 2)) &&
        QPoly.allNonneg (QPoly.mobiusPoly (QPoly.add [M] q) (2 * a ^ 2) (2 * b ^ 2)) then
      let boxI := ZInterval.mul
        (ZInterval.mul (ZInterval.mul twoDivSqrtPiI (ZInterval.ofRat M)) (expNegSqI a))
        (ZInterval.ofRat (b - a))
      match segUpperPosPart q Γ S b rest tailPos R with
      | some restHi => some (boxI.hi + restHi)
      | none => none
    else none

private lemma integrable_posPart_gaussianFn (q : QPoly) :
    Integrable (fun t : ℝ => max (gaussianFn q t) 0) := by
  have hcont : Continuous (fun t : ℝ => max (gaussianFn q t) 0) :=
    (continuous_gaussianFn q).max continuous_const
  refine (gaussianFn_integrable q).abs.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem segUpperPosPart_sound {q : QPoly} {Γ : ℚ} {S : QPoly}
    (hanti : antiderivCheck q Γ S = true)
    (segs : List SegKind) (tailPos : Bool) (R : ℚ) :
    ∀ {cur : ℚ} {ub : ℤ}, 0 ≤ cur →
      segUpperPosPart q Γ S cur segs tailPos R = some ub →
      2 * ∫ t in Set.Ioi ((cur : ℝ) / Real.sqrt Real.pi), max (gaussianFn q t) 0 ≤
        (ub : ℝ) / (B : ℝ) := by
  induction segs with
  | nil =>
    intro cur ub hcur hEq
    cases tailPos with
    | true =>
      simp only [segUpperPosPart, ite_true] at hEq
      split_ifs at hEq with htail
      simp only [Option.some.injEq] at hEq
      subst hEq
      have hcurR : (0 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hcur
      have hts := tailSign_sound hcur htail
      rw [tail_nonneg_posPart hanti hcurR (hts.1 rfl)]
      exact (ZInterval.mem_sub (ZInterval.mem_ofRat Γ) (mem_antiderivI Γ S hcur)).2
    | false =>
      simp only [segUpperPosPart, Bool.false_eq_true, ite_false] at hEq
      split_ifs at hEq with htail
      simp only [Option.some.injEq] at hEq
      subst hEq
      have hcurR : (0 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hcur
      have hts := tailSign_sound hcur htail
      rw [tail_nonpos_posPart hcurR (hts.2 rfl)]
      simp
  | cons seg rest ih =>
    intro cur ub hcur hEq
    cases seg with
    | pos a b =>
      simp only [segUpperPosPart] at hEq
      split_ifs at hEq with hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hca, hab⟩, hmob⟩
      subst hca
      cases hrec : segUpperPosPart q Γ S b rest tailPos R with
      | none => rw [hrec] at hEq; simp at hEq
      | some restHi =>
        rw [hrec] at hEq
        simp only [Option.some.injEq] at hEq
        subst hEq
        have haR : (0 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hcur
        have hb0 : 0 ≤ b := le_trans hcur (le_of_lt hab)
        have habR : (cur : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hab
        have hvlt : (2 * cur ^ 2 : ℚ) < (2 * b ^ 2 : ℚ) := by nlinarith
        have hpos : ∀ v ∈ Set.Icc (2 * (cur : ℝ) ^ 2) (2 * (b : ℝ) ^ 2), 0 ≤ QPoly.evalR q v := by
          intro v hv
          have h2a : ((2 * cur ^ 2 : ℚ) : ℝ) = 2 * (cur : ℝ) ^ 2 := by push_cast; ring
          have h2b : ((2 * b ^ 2 : ℚ) : ℝ) = 2 * (b : ℝ) ^ 2 := by push_cast; ring
          exact QPoly.nonneg_on_Icc_of_mobius hvlt hmob v ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [integral_Ioi_split (integrable_posPart_gaussianFn q) habR, mul_add,
          seg_nonneg_posPart hanti haR habR hpos]
        have hseg := (ZInterval.mem_sub (mem_antiderivI Γ S hb0) (mem_antiderivI Γ S hcur)).2
        have hrest := ih hb0 hrec
        simp only [Int.cast_add, add_div]
        linarith
    | neg a b =>
      simp only [segUpperPosPart] at hEq
      split_ifs at hEq with hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hca, hab⟩, hmob⟩
      subst hca
      have haR : (0 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hcur
      have hb0 : 0 ≤ b := le_trans hcur (le_of_lt hab)
      have habR : (cur : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hab
      have hvlt : (2 * cur ^ 2 : ℚ) < (2 * b ^ 2 : ℚ) := by nlinarith
      have hneg : ∀ v ∈ Set.Icc (2 * (cur : ℝ) ^ 2) (2 * (b : ℝ) ^ 2), QPoly.evalR q v ≤ 0 := by
        intro v hv
        have h2a : ((2 * cur ^ 2 : ℚ) : ℝ) = 2 * (cur : ℝ) ^ 2 := by push_cast; ring
        have h2b : ((2 * b ^ 2 : ℚ) : ℝ) = 2 * (b : ℝ) ^ 2 := by push_cast; ring
        exact QPoly.nonpos_on_Icc_of_mobius hvlt hmob v ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rw [integral_Ioi_split (integrable_posPart_gaussianFn q) habR, mul_add,
        seg_nonpos_posPart haR habR hneg, zero_add]
      exact ih hb0 hEq
    | box a b M =>
      simp only [segUpperPosPart] at hEq
      split_ifs at hEq with hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hca, hab⟩, hhi⟩, hlo⟩
      subst hca
      cases hrec : segUpperPosPart q Γ S b rest tailPos R with
      | none => rw [hrec] at hEq; simp at hEq
      | some restHi =>
        rw [hrec] at hEq
        simp only [Option.some.injEq] at hEq
        subst hEq
        have haR : (0 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hcur
        have hb0 : 0 ≤ b := le_trans hcur (le_of_lt hab)
        have habR : (cur : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hab
        have hvlt : (2 * cur ^ 2 : ℚ) < (2 * b ^ 2 : ℚ) := by nlinarith
        have hbox : ∀ v ∈ Set.Icc (2 * (cur : ℝ) ^ 2) (2 * (b : ℝ) ^ 2),
            |QPoly.evalR q v| ≤ (M : ℝ) := by
          intro v hv
          have h2a : ((2 * cur ^ 2 : ℚ) : ℝ) = 2 * (cur : ℝ) ^ 2 := by push_cast; ring
          have h2b : ((2 * b ^ 2 : ℚ) : ℝ) = 2 * (b : ℝ) ^ 2 := by push_cast; ring
          exact QPoly.abs_le_on_Icc_of_mobius hvlt hhi hlo v
            ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [integral_Ioi_split (integrable_posPart_gaussianFn q) habR, mul_add]
        have hseg1 := seg_box_posPart haR habR hbox
        have hba : ZInterval.mem (ZInterval.ofRat (b - cur)) ((b : ℝ) - (cur : ℝ)) := by
          simpa using ZInterval.mem_ofRat (b - cur)
        have hseg2 := (ZInterval.mem_mul
          (ZInterval.mem_mul (ZInterval.mem_mul mem_twoDivSqrtPiI (ZInterval.mem_ofRat M))
            (mem_expNegSqI cur)) hba).2
        have hrest := ih hb0 hrec
        simp only [Int.cast_add, add_div]
        linarith

/-- Top-level computable checker for `∫ |gaussianFn p| ≤ bound`. -/
def checkAbsBound (p : QPoly) (Γ : ℚ) (S : QPoly)
    (segs : List SegKind) (tailPos : Bool) (R : ℚ) (bound : ℚ) : Bool :=
  antiderivCheck p Γ S &&
  match segUpperAbs p Γ S 0 segs tailPos R with
  | some ub => decide ((ub : ℚ) ≤ bound * (B : ℚ))
  | none => false

theorem integral_abs_le_of_check {p : QPoly} {Γ : ℚ} {S : QPoly}
    {segs : List SegKind} {tailPos : Bool} {R bound : ℚ}
    (h : checkAbsBound p Γ S segs tailPos R bound = true) :
    ∫ x : ℝ, |gaussianFn p x| ≤ (bound : ℝ) := by
  simp only [checkAbsBound, Bool.and_eq_true] at h
  rcases h with ⟨hanti, hseg⟩
  cases hres : segUpperAbs p Γ S 0 segs tailPos R with
  | none => rw [hres] at hseg; simp at hseg
  | some ub =>
    rw [hres] at hseg
    simp only [decide_eq_true_eq] at hseg
    have hbound := segUpperAbs_sound hanti segs tailPos R le_rfl hres
    rw [integral_abs_gaussianFn_eq_two_mul_Ioi]
    have h0 : ((0 : ℚ) : ℝ) / Real.sqrt Real.pi = 0 := by simp
    rw [h0] at hbound
    have hub_le : (ub : ℝ) / (B : ℝ) ≤ (bound : ℝ) := by
      rw [div_le_iff₀ BR_pos]
      exact_mod_cast hseg
    exact le_trans hbound hub_le

/-- Top-level computable checker for `∫_{|t| ≥ 1} max (gaussianFn q t) 0 dt ≤ bound`. -/
def checkTailPosBound (q : QPoly) (Γ : ℚ) (S : QPoly)
    (segs : List SegKind) (tailPos : Bool) (R : ℚ) (bound : ℚ) : Bool :=
  antiderivCheck q Γ S &&
  match segUpperPosPart q Γ S zLoSqrtPi segs tailPos R with
  | some ub => decide ((ub : ℚ) ≤ bound * (B : ℚ))
  | none => false

theorem integral_posPart_tail_le_of_check {q : QPoly} {Γ : ℚ} {S : QPoly}
    {segs : List SegKind} {tailPos : Bool} {R bound : ℚ}
    (h : checkTailPosBound q Γ S segs tailPos R bound = true) :
    ∫ t in {t : ℝ | 1 ≤ |t|}, max (gaussianFn q t) 0 ≤ (bound : ℝ) := by
  simp only [checkTailPosBound, Bool.and_eq_true] at h
  rcases h with ⟨hanti, hseg⟩
  cases hres : segUpperPosPart q Γ S zLoSqrtPi segs tailPos R with
  | none => rw [hres] at hseg; simp at hseg
  | some ub =>
    rw [hres] at hseg
    simp only [decide_eq_true_eq] at hseg
    have hbound := segUpperPosPart_sound hanti segs tailPos R zLoSqrtPi_nonneg hres
    rw [integral_posPart_tail_gaussianFn_eq_two_mul_Ioi]
    have hmono := integral_Ioi_one_le_of_le_sqrt_pi (integrable_posPart_gaussianFn q)
      (fun t => le_max_right _ _) zLoSqrtPi_le_sqrt_pi
    have hub_le : (ub : ℝ) / (B : ℝ) ≤ (bound : ℝ) := by
      rw [div_le_iff₀ BR_pos]
      exact_mod_cast hseg
    linarith

/-- Master certificate theorem: given `p, q : QPoly` with `fourierPoly p = q`,
`0 < p(0)`, `∫ |F_p| ≤ L1_ub`, `∫_{|t|≥1} max(F_q, 0) ≤ tail_ub`, and `0 ≤ A`,
if `c * L1_ub < p(0) - A * tail_ub`, then `gaussianFn p` is an admissible test function
with `c < fourierRatio A (gaussianFn p)` and `(fourierRatio A (gaussianFn p))⁻¹ < c⁻¹`. -/
theorem world_record_of_cert {A L1_ub tail_ub c : ℚ} {p q : QPoly}
    (hA : 0 ≤ A) (hft : QPoly.polyEq (fourierPoly p) q = true)
    (hL1 : ∫ x : ℝ, |gaussianFn p x| ≤ (L1_ub : ℝ))
    (htail : ∫ t in {t : ℝ | 1 ≤ |t|}, max (gaussianFn q t) 0 ≤ (tail_ub : ℝ))
    (hp0 : 0 < QPoly.evalQ p 0)
    (hL1_pos : 0 < L1_ub)
    (hc_pos : 0 < c)
    (hmargin : c * L1_ub < QPoly.evalQ p 0 - A * tail_ub) :
    AdmissibleTestFn (gaussianFn p) ∧
    (c : ℝ) < fourierRatio (A : ℝ) (gaussianFn p) ∧
    (fourierRatio (A : ℝ) (gaussianFn p))⁻¹ < ((c : ℝ))⁻¹ := by
  have hp0R : (0 : ℝ) < QPoly.evalR p 0 := by
    have h := QPoly.evalR_ratCast p 0
    simp only [Rat.cast_zero] at h
    rw [h]
    exact_mod_cast hp0
  have hnorm_pos : 0 < ∫ x : ℝ, |gaussianFn p x| :=
    integral_abs_gaussianFn_pos_of_zero_ne (ne_of_gt hp0R)
  have hadm := gaussianFn_admissible p hnorm_pos
  have hAR : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hmarginR : (c : ℝ) * (L1_ub : ℝ) < QPoly.evalR p 0 - (A : ℝ) * (tail_ub : ℝ) := by
    have h := QPoly.evalR_ratCast p 0
    simp only [Rat.cast_zero] at h
    rw [h]
    exact_mod_cast hmargin
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hL1_posR : (0 : ℝ) < (L1_ub : ℝ) := by exact_mod_cast hL1_pos
  have hratio : (c : ℝ) < fourierRatio (A : ℝ) (gaussianFn p) := by
    rw [fourierRatio_gaussianFn hft, lt_div_iff₀ hnorm_pos]
    have h1 : (c : ℝ) * ∫ x : ℝ, |gaussianFn p x| ≤ (c : ℝ) * (L1_ub : ℝ) :=
      mul_le_mul_of_nonneg_left hL1 (le_of_lt hcR)
    have h2 : (A : ℝ) * ∫ t in {t : ℝ | 1 ≤ |t|}, max (gaussianFn q t) 0 ≤
        (A : ℝ) * (tail_ub : ℝ) :=
      mul_le_mul_of_nonneg_left htail hAR
    linarith
  have hinv : (fourierRatio (A : ℝ) (gaussianFn p))⁻¹ < ((c : ℝ))⁻¹ :=
    inv_strictAnti₀ hcR hratio
  exact ⟨hadm, hratio, hinv⟩

end Fourier
