module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! The real integral, measure, and persistence arguments in Breakthrough 20. -/

@[expose] public section

open MeasureTheory Set intervalIntegral Filter
open scoped ENNReal Topology

namespace LegendreConjecture.SubSelberg

private theorem freezing_split {L a : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) :
    (∫ x in (-1 : ℝ)..1, (min |x|⁻¹ L) ^ a) =
      2 * (L ^ (a - 1) + ∫ x in L⁻¹..1, x ^ (-a)) := by
  have hLp : 0 < L := by linarith
  have hb : (0 : ℝ) < L⁻¹ := inv_pos.mpr hLp
  have hb' : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  let f : ℝ → ℝ := fun x ↦ (min |x|⁻¹ L) ^ a
  change (∫ x in (-1 : ℝ)..1, f x) = _
  have lowEq : ∀ x ∈ Ioc (0 : ℝ) L⁻¹, f x = L ^ a := by
    intro x hx
    dsimp [f]
    rw [abs_of_pos hx.1, min_eq_right]
    simpa using inv_anti₀ hx.1 hx.2
  have highEq : ∀ x ∈ Ioc L⁻¹ (1 : ℝ), f x = x ^ (-a) := by
    intro x hx
    rw [show f x = (min |x|⁻¹ L) ^ a from rfl, abs_of_pos (hb.trans hx.1),
      min_eq_left, Real.inv_rpow (hb.trans hx.1).le, Real.rpow_neg (hb.trans hx.1).le]
    exact (inv_anti₀ hb hx.1.le).trans_eq (inv_inv L)
  have lowInt : IntervalIntegrable f volume 0 L⁻¹ := by
    apply (intervalIntegrable_const (c := L ^ a)).congr
    rw [uIoc_of_le hb.le]
    exact fun x hx ↦ (lowEq x hx).symm
  have low : (∫ x in (0 : ℝ)..L⁻¹, f x) = ∫ _ in (0 : ℝ)..L⁻¹, L ^ a := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hb.le]
    exact Eventually.of_forall lowEq
  have highInt : IntervalIntegrable (fun x : ℝ ↦ x ^ (-a)) volume L⁻¹ 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb']
    exact continuousOn_of_forall_continuousAt fun _ hx ↦
      Real.continuousAt_rpow_const _ _ (Or.inl (hb.trans_le hx.1).ne')
  have highInt' : IntervalIntegrable f volume L⁻¹ 1 :=
    highInt.congr (by rw [uIoc_of_le hb']; exact fun x hx ↦ (highEq x hx).symm)
  have posInt := lowInt.trans highInt'
  have negEq : (fun x ↦ f (-x)) = f := by ext x; simp [f]
  have negInt : IntervalIntegrable f volume (-1) 0 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      (volume.integrableOn_of_bounded (M := L ^ a) ?_ ?_ ?_)
    · simp [Real.volume_Ioc]
    · exact ((Real.continuous_rpow_const ha).measurable.comp
        ((measurable_inv.comp (measurable_norm : Measurable (norm : ℝ → ℝ))).min
          measurable_const)).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow (by positivity) (min_le_right _ _) ha
  have reflection : (∫ x in (-1 : ℝ)..0, f x) = ∫ x in (0 : ℝ)..1, f x := by
    simpa [negEq] using (integral_comp_neg (f := f) (a := 0) (b := 1)).symm
  have high : (∫ x in L⁻¹..1, f x) = ∫ x in L⁻¹..1, x ^ (-a) :=
    intervalIntegral.integral_congr_ae (by rw [uIoc_of_le hb']; exact Eventually.of_forall highEq)
  rw [← integral_add_adjacent_intervals negInt posInt, reflection,
    ← integral_add_adjacent_intervals lowInt highInt', low, high, intervalIntegral.integral_const]
  rw [show (L⁻¹ - 0) • L ^ a = L ^ (a - 1) by
    rw [sub_zero, smul_eq_mul, Real.rpow_sub hLp, Real.rpow_one, div_eq_mul_inv, mul_comm]]
  ring

private theorem freezing_power {L a : ℝ} (hL : 1 ≤ L) (ha : a ≠ 1) :
    (∫ x in L⁻¹..1, x ^ (-a)) = (1 - L ^ (a - 1)) / (1 - a) := by
  have hLp : 0 < L := by linarith
  have hb : (0 : ℝ) < L⁻¹ := inv_pos.mpr hLp
  have hb' : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  rw [integral_rpow (Or.inr ⟨fun h ↦ ha (by linarith), by
    rw [uIcc_of_le hb']
    exact fun h ↦ hb.not_ge h.1⟩), Real.one_rpow, Real.inv_rpow hLp.le,
    ← Real.rpow_neg hLp.le]
  rw [show -(-a + 1) = a - 1 by ring, show -a + 1 = 1 - a by ring]

theorem freezing_transition_subcritical {L s : ℝ} (hL : 1 ≤ L) (hs : 0 < s)
    (hs' : s < Real.sqrt 2) :
    (∫ x in (-1 : ℝ)..1, (min |x|⁻¹ L) ^ (s ^ 2 / 2)) ≤ 2 / (1 - s ^ 2 / 2) := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ha : s ^ 2 / 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hs') (add_pos hs
    (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))]
  rw [freezing_split hL (by positivity), freezing_power hL ha.ne]
  have hLp : 0 < L := by linarith
  have hpos := Real.rpow_pos_of_pos hLp (s ^ 2 / 2 - 1)
  set v := L ^ (s ^ 2 / 2 - 1)
  have hd : 0 < 1 - s ^ 2 / 2 := sub_pos.mpr ha
  have hdiv : ((1 - v) / (1 - s ^ 2 / 2)) * (1 - s ^ 2 / 2) = 1 - v :=
    div_mul_cancel₀ _ hd.ne'
  apply (le_div_iff₀ hd).2
  rw [mul_assoc, add_mul, hdiv]
  nlinarith [mul_nonneg hpos.le (sq_nonneg s)]

theorem freezing_transition_critical {L : ℝ} (hL : 1 ≤ L) :
    (∫ x in (-1 : ℝ)..1, (min |x|⁻¹ L) ^ ((Real.sqrt 2) ^ 2 / 2)) =
      2 + 2 * Real.log L := by
  have hLp : 0 < L := by linarith
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_self (by norm_num : (2 : ℝ) ≠ 0),
    freezing_split hL (by positivity), sub_self, Real.rpow_zero]
  simp only [Real.rpow_neg_one, integral_inv_of_pos (inv_pos.mpr hLp) zero_lt_one,
    one_div, inv_inv]
  ring

theorem freezing_transition_supercritical {L s : ℝ} (hL : 1 ≤ L)
    (hs : Real.sqrt 2 < s) :
    (∫ x in (-1 : ℝ)..1, (min |x|⁻¹ L) ^ (s ^ 2 / 2)) ≤
      (2 * s ^ 2 / (s ^ 2 - 2)) * L ^ (s ^ 2 / 2 - 1) := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  have ha : 1 < s ^ 2 / 2 := by nlinarith [mul_pos (sub_pos.mpr hs) (add_pos
    (hr.trans hs) hr)]
  rw [freezing_split hL (by positivity), freezing_power hL ha.ne']
  have hden : 0 < s ^ 2 - 2 := by linarith
  have he : 1 - s ^ 2 / 2 = -(s ^ 2 - 2) / 2 := by ring
  rw [he]
  apply (le_of_mul_le_mul_right ?_ hden)
  field_simp [hden.ne']
  ring_nf
  linarith

theorem subcritical_exponent_eq (s : ℝ) : 2 - 2 * s + s ^ 2 / 2 = 2 * (1 - s / 2) ^ 2 := by
  ring

theorem subcritical_beats_thm16 {s : ℝ} (hs : 0 < s) :
    2 * (1 - s / 2) ^ 2 < 1 + (1 - s) ^ 2 := by
  nlinarith [sq_pos_of_pos hs]

theorem subcritical_beats_sqrt_log_iff {s : ℝ} :
    2 * (1 - s / 2) ^ 2 < 1 ↔ 2 - Real.sqrt 2 < s ∧ s < 2 + Real.sqrt 2 := by
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  constructor
  · intro h
    constructor
    · by_contra! h'
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 2 + Real.sqrt 2 - s by linarith)]
    · by_contra! h'
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ s - (2 - Real.sqrt 2) by linarith)]
  · rintro ⟨h₁, h₂⟩
    nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]

theorem critical_exponent_lt : 3 - 2 * Real.sqrt 2 < (1716 : ℝ) / 10000 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  by_contra! hn
  nlinarith [mul_nonneg (show 0 ≤ 14142 / 10000 - Real.sqrt 2 by linarith)
    (show 0 ≤ 14142 / 10000 + Real.sqrt 2 by positivity)]

theorem critical_exponent_lt_one : 3 - 2 * Real.sqrt 2 < 1 :=
  critical_exponent_lt.trans (by norm_num)

theorem z_rough_exponent_beats_selberg {s β : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hβ : β < 1) : 2 - (1 - β) * (2 * s - s ^ 2 / 2) < 2 := by
  have h : 0 < 2 * s - s ^ 2 / 2 := by nlinarith [mul_pos hs (sub_pos.mpr hs')]
  linarith [mul_pos (sub_pos.mpr hβ) h]

theorem z_rough_exponent_beats_sqrt_log {s β : ℝ} (hs : 0 < s) (hs' : s < 1) :
    2 - (1 - β) * (2 * s - s ^ 2 / 2) < 1 ↔ β < 1 - 2 / (4 * s - s ^ 2) := by
  have h : 0 < 4 * s - s ^ 2 := by nlinarith [mul_pos hs (sub_pos.mpr hs')]
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ h]
  constructor <;> intro H <;> nlinarith

theorem pointwise_exponent_lt_one {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    (1 - s / 2) ^ 2 < 1 := by
  nlinarith [mul_pos h0 (sub_pos.mpr h1)]

theorem pointwise_exponent_gt_quarter {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    (1 / 4 : ℝ) < (1 - s / 2) ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 3 - s by linarith)]

theorem smooth_factor_exponent_lt_half {c : ℝ} (hc : 0 < c) (hc' : c < 2) :
    max 0 (1 - 1 / c) < (1 / 2 : ℝ) := by
  have h : (1 / 2 : ℝ) < 1 / c := (lt_div_iff₀ hc).2 (by linarith)
  exact max_lt (by norm_num) (by linarith)

theorem lower_tail_square_exponent : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num

theorem lower_tail_benchmark_order : (1 / 2 : ℝ) < 183 / 260 ∧ (183 / 260 : ℝ) < 3 / 4 := by
  norm_num

theorem lower_tail_piecewise_join : (3 : ℝ) - 6 * (2 / 5) = 1 - 2 / 5 := by norm_num

def exceptionalSet (V M : ℝ → ℝ) (X ε : ℝ) : Set ℝ :=
  {x ∈ Icc X (2 * X) | ε * M x < |V x - M x|}

private theorem exceptional_measure_markov {V M : ℝ → ℝ} {X ε m p : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hp : 0 < p) (hV : Measurable V) (hM : Measurable M)
    (hMain : ∀ x ∈ Icc X (2 * X), m ≤ M x)
    (hi : IntegrableOn (fun x ↦ |V x - M x| ^ p) (Icc X (2 * X))) :
    volume (exceptionalSet V M X ε) ≤
      ENNReal.ofReal ((∫ x in Icc X (2 * X), |V x - M x| ^ p) / (ε * m) ^ p) := by
  let μ : Measure ℝ := volume.restrict (Icc X (2 * X))
  let f : ℝ → ℝ := fun x ↦ |V x - M x| ^ p
  let e := ENNReal.ofReal ((ε * m) ^ p)
  have he : e ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos (mul_pos hε hm) _)
  have hAbs : Measurable (fun x ↦ |V x - M x|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (hV.sub hM : Measurable (fun x ↦ V x - M x)).norm
  have hf : Measurable f := (Real.continuous_rpow_const hp.le).measurable.comp hAbs
  have hset : MeasurableSet (exceptionalSet V M X ε) :=
    measurableSet_Icc.inter (measurableSet_lt (measurable_const.mul hM) hAbs)
  have hsub : exceptionalSet V M X ε ⊆ {x | e ≤ ENNReal.ofReal (f x)} := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow (mul_nonneg hε.le hm.le)
      ((mul_le_mul_of_nonneg_left (hMain x hx.1) hε.le).trans hx.2.le) hp.le
  calc
    volume (exceptionalSet V M X ε) = μ (exceptionalSet V M X ε) := by
      have hdom : exceptionalSet V M X ε ⊆ Icc X (2 * X) := fun _ hx ↦ hx.1
      rw [Measure.restrict_apply hset, inter_eq_left.mpr hdom]
    _ ≤ μ {x | e ≤ ENNReal.ofReal (f x)} := measure_mono hsub
    _ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ) / e :=
      meas_ge_le_lintegral_div hf.ennreal_ofReal.aemeasurable he ENNReal.ofReal_ne_top
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      exact (ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (mul_pos hε hm) _)).symm

private theorem measure_from_variance {V M : ℝ → ℝ} {X ε c C s a L : ℝ}
    (hX : 1 < X) (hε : 0 < ε) (hc : 0 < c) (hV : Measurable V) (hM : Measurable M)
    (hMain : ∀ x ∈ Icc X (2 * X), c * (2 * √X) * (Real.log X) ^ (s - 1) ≤ M x)
    (hi : IntegrableOn (fun x ↦ (V x - M x) ^ 2) (Icc X (2 * X)))
    (hv : (∫ x in Icc X (2 * X), (V x - M x) ^ 2) ≤
      C * X * (2 * √X) * (Real.log X) ^ a * L) :
    volume (exceptionalSet V M X ε) ≤
      ENNReal.ofReal
        (C / (2 * ε ^ 2 * c ^ 2) * √X * (Real.log X) ^ (a - 2 * (s - 1)) * L) := by
  have hx : 0 < X := by linarith
  have hl := Real.log_pos hX
  have hsqrt := Real.sqrt_pos.2 hx
  have hm : 0 < c * (2 * √X) * Real.log X ^ (s - 1) := by positivity
  have hp (x : ℝ) : |V x - M x| ^ (2 : ℝ) = (V x - M x) ^ 2 := by
    rw [Real.rpow_two, sq_abs]
  have hi' : IntegrableOn (fun x ↦ |V x - M x| ^ (2 : ℝ)) (Icc X (2 * X)) := by
    simpa only [hp] using hi
  refine (exceptional_measure_markov hε hm (by norm_num) hV hM hMain hi').trans ?_
  simp only [hp, Real.rpow_two]
  apply ENNReal.ofReal_le_ofReal
  refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_
  rw [Real.rpow_sub hl a (2 * (s - 1)), mul_comm (2 : ℝ) (s - 1),
    Real.rpow_mul hl.le, Real.rpow_two]
  have hs := Real.sq_sqrt hx.le
  field_simp [hε.ne', hc.ne', hsqrt.ne', (Real.rpow_pos_of_pos hl (s - 1)).ne']
  rw [hs]

theorem sub_selberg_measure_subcritical {V M : ℝ → ℝ} {X ε c C s : ℝ}
    (hX : 1 < X) (hε : 0 < ε) (hc : 0 < c) (_hs : 0 < s) (_hs' : s < √2)
    (hV : Measurable V) (hM : Measurable M)
    (hMain : ∀ x ∈ Icc X (2 * X), c * (2 * √X) * (Real.log X) ^ (s - 1) ≤ M x)
    (hi : IntegrableOn (fun x ↦ (V x - M x) ^ 2) (Icc X (2 * X)))
    (hv : (∫ x in Icc X (2 * X), (V x - M x) ^ 2) ≤
      C * X * (2 * √X) * (Real.log X) ^ (s ^ 2 / 2)) :
    volume (exceptionalSet V M X ε) ≤
      ENNReal.ofReal (C / (2 * ε ^ 2 * c ^ 2) * √X * (Real.log X) ^ (2 * (1 - s / 2) ^ 2)) := by
  have he : s ^ 2 / 2 - 2 * (s - 1) = 2 * (1 - s / 2) ^ 2 := by ring
  rw [← he]
  simpa only [mul_one] using
    measure_from_variance (a := s ^ 2 / 2) (L := 1) hX hε hc hV hM hMain hi
      (by simpa using hv)

theorem sub_selberg_measure_critical {V M : ℝ → ℝ} {X ε c C : ℝ}
    (hX : 1 < X) (hε : 0 < ε) (hc : 0 < c) (hV : Measurable V) (hM : Measurable M)
    (hMain : ∀ x ∈ Icc X (2 * X), c * (2 * √X) * (Real.log X) ^ (√2 - 1) ≤ M x)
    (hi : IntegrableOn (fun x ↦ (V x - M x) ^ 2) (Icc X (2 * X)))
    (hv : (∫ x in Icc X (2 * X), (V x - M x) ^ 2) ≤
      C * X * (2 * √X) * Real.log X * Real.log (Real.log X)) :
    volume (exceptionalSet V M X ε) ≤
      ENNReal.ofReal
        (C / (2 * ε ^ 2 * c ^ 2) * √X * (Real.log X) ^ (3 - 2 * √2) *
          Real.log (Real.log X)) := by
  have he : 1 - 2 * (√(2 : ℝ) - 1) = 3 - 2 * √(2 : ℝ) := by ring
  simpa only [he] using measure_from_variance (a := 1) hX hε hc hV hM hMain hi
    (by simpa only [Real.rpow_one] using hv)

theorem sub_selberg_measure_supercritical {V M : ℝ → ℝ} {X ε c C s : ℝ}
    (hX : 1 < X) (hε : 0 < ε) (hc : 0 < c) (_hs : √2 < s)
    (hV : Measurable V) (hM : Measurable M)
    (hMain : ∀ x ∈ Icc X (2 * X), c * (2 * √X) * (Real.log X) ^ (s - 1) ≤ M x)
    (hi : IntegrableOn (fun x ↦ (V x - M x) ^ 2) (Icc X (2 * X)))
    (hv : (∫ x in Icc X (2 * X), (V x - M x) ^ 2) ≤
      C * X * (2 * √X) * (Real.log X) ^ (s ^ 2 - 1)) :
    volume (exceptionalSet V M X ε) ≤
      ENNReal.ofReal (C / (2 * ε ^ 2 * c ^ 2) * √X * (Real.log X) ^ ((s - 1) ^ 2)) := by
  have he : s ^ 2 - 1 - 2 * (s - 1) = (s - 1) ^ 2 := by ring
  rw [← he]
  simpa only [mul_one] using
    measure_from_variance (a := s ^ 2 - 1) (L := 1) hX hε hc hV hM hMain hi
      (by simpa using hv)

theorem pointwise_zero_exception_sub_cramer (V M : ℝ → ℝ) {s ε C₁ C₂ c : ℝ}
    (hε : 0 < ε) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hc : 0 < c) :
    let δ := min (1 / 4) (ε / (2 * C₁))
    let C := 2 * C₂ * Real.log (2 / δ) / (ε * c)
    0 < C ∧ ∀ {x h : ℝ}, 1 < x → 1 / x ≤ δ →
      (∀ d ∈ Icc (1 / x) (1 / 4),
        |V x - M x| ≤ C₁ * d * M x + C₂ * √x * (Real.log x) ^ (s ^ 2 / 4) *
          Real.log (2 / d)) →
      c * h * (Real.log x) ^ (s - 1) ≤ M x →
      C * √x * (Real.log x) ^ ((1 - s / 2) ^ 2) ≤ h →
      |V x - M x| ≤ ε * M x := by
  dsimp only
  set δ : ℝ := min (1 / 4) (ε / (2 * C₁))
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd₄ : δ ≤ 1 / 4 := min_le_left _ _
  have hlog : 0 < Real.log (2 / δ) :=
    Real.log_pos ((lt_div_iff₀ hd).2 (by linarith))
  have hC : 0 < 2 * C₂ * Real.log (2 / δ) / (ε * c) := by positivity
  refine ⟨hC, ?_⟩
  intro x h hx hxd hEnvelope hMain hh
  have hl := Real.log_pos hx
  have hx' : 0 < x := by linarith
  have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hM : 0 ≤ M x := le_trans (by positivity) hMain
  have hdε : C₁ * δ ≤ ε / 2 := by
    have H := (le_div_iff₀ (show 0 < 2 * C₁ by positivity)).1
      (min_le_right (1 / 4 : ℝ) (ε / (2 * C₁)))
    nlinarith
  have he : (1 - s / 2) ^ 2 + (s - 1) = s ^ 2 / 4 := by ring
  have hpower := Real.rpow_add hl ((1 - s / 2) ^ 2) (s - 1)
  rw [he] at hpower
  have htail : C₂ * √x * Real.log x ^ (s ^ 2 / 4) * Real.log (2 / δ) ≤ ε / 2 * M x := by
    have H := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc.le)
        (Real.rpow_nonneg hl.le (s - 1))) (show 0 ≤ ε / 2 by positivity)
    have H' := H.trans (mul_le_mul_of_nonneg_left hMain (by positivity : 0 ≤ ε / 2))
    refine le_trans (le_of_eq ?_) H'
    rw [hpower]
    field_simp [hε.ne', hc.ne']
  calc
    |V x - M x| ≤ _ := hEnvelope δ ⟨hxd, hd₄⟩
    _ ≤ ε / 2 * M x + ε / 2 * M x :=
      add_le_add (mul_le_mul_of_nonneg_right hdε hM) htail
    _ = ε * M x := by ring

noncomputable def intervalSum (a : ℕ → ℝ) (x h : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n

private theorem floor_prefix_sub (a : ℕ → ℝ) {x y : ℝ} (hxy : x ≤ y) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, a n) =
      (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, a n) - ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n := by
  have hf : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  apply eq_sub_of_add_eq
  rw [add_comm, ← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hf]

theorem intervalSum_sub_le_boundary {a : ℕ → ℝ} {x y h Δ : ℝ}
    (ha : ∀ n, 0 ≤ a n) (_hx : 0 ≤ x) (hh : 0 < h) (hxy : x ≤ y) (hy : y ≤ x + Δ) :
    |intervalSum a y h - intervalSum a x h| ≤ intervalSum a x Δ + intervalSum a (x + h) Δ := by
  let S : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, a n
  have mono : Monotone S := fun u v huv ↦ by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ Finset.mem_Ioc.mpr
        ⟨(Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2.trans (Nat.floor_mono huv)⟩)
      (fun n _ _ ↦ ha n)
  have he (u v : ℝ) (huv : u ≤ u + v) : intervalSum a u v = S (u + v) - S u :=
    floor_prefix_sub a huv
  rw [he y h (by linarith), he x h (by linarith), he x Δ (hxy.trans hy),
    he (x + h) Δ (by linarith)]
  have h₁ := mono hxy
  have h₂ := mono hy
  have h₃ := mono (show x + h ≤ y + h by linarith)
  have h₄ := mono (show y + h ≤ x + h + Δ by linarith)
  apply abs_le.mpr
  constructor <;> linarith

private theorem persistent {V M : ℝ → ℝ} {X ε Δ m B K x y : ℝ}
    (hε : 0 < ε) (hMain : ∀ t ∈ Icc X (2 * X), m ≤ M t)
    (hV : ∀ u ∈ Icc X (2 * X), ∀ v ∈ Icc X (2 * X),
      |v - u| ≤ Δ → |V v - V u| ≤ B * Δ)
    (hM : ∀ u ∈ Icc X (2 * X), ∀ v ∈ Icc X (2 * X),
      |v - u| ≤ Δ → |M v - M u| ≤ K * Δ)
    (hbudget : (B + (1 + ε) * K) * Δ ≤ ε * m)
    (hx : x ∈ exceptionalSet V M X (2 * ε)) (hy : y ∈ Icc X (2 * X))
    (hnear : |y - x| ≤ Δ) : y ∈ exceptionalSet V M X ε := by
  refine ⟨hy, ?_⟩
  have hv := hV x hx.1 y hy hnear
  have hm := hM x hx.1 y hy hnear
  have hmove := (abs_le.mp hm).2
  have htri := abs_sub_le (V x - M x) (V y - M y) 0
  rw [sub_zero, sub_zero] at htri
  have he : V x - M x - (V y - M y) = -(V y - V x) + (M y - M x) := by ring
  rw [he] at htri
  have htri' := abs_add_le (-(V y - V x)) (M y - M x)
  rw [abs_neg] at htri'
  have H := hx.2
  have hεM := mul_le_mul_of_nonneg_left (hMain x hx.1) hε.le
  have hεMove := mul_le_mul_of_nonneg_left hmove hε.le
  nlinarith only [H, hεM, hεMove, htri, htri', hv, hm, hbudget]

private theorem persistent_interval {V M : ℝ → ℝ} {X ε Δ m B K x : ℝ}
    (hε : 0 < ε) (hΔ : 0 < Δ) (hwidth : Δ ≤ X)
    (hMain : ∀ t ∈ Icc X (2 * X), m ≤ M t)
    (hV : ∀ u ∈ Icc X (2 * X), ∀ v ∈ Icc X (2 * X),
      |v - u| ≤ Δ → |V v - V u| ≤ B * Δ)
    (hM : ∀ u ∈ Icc X (2 * X), ∀ v ∈ Icc X (2 * X),
      |v - u| ≤ Δ → |M v - M u| ≤ K * Δ)
    (hbudget : (B + (1 + ε) * K) * Δ ≤ ε * m)
    (hx : x ∈ exceptionalSet V M X (2 * ε)) :
    ∃ l : ℝ, Icc l (l + Δ) ⊆ exceptionalSet V M X ε := by
  let l := min x (2 * X - Δ)
  have hlo : X ≤ l := le_min hx.1.1 (by linarith)
  have hlo' : x - Δ ≤ l := le_min (by linarith) (by linarith [hx.1.2])
  have hhi : l ≤ 2 * X - Δ := min_le_right _ _
  have hhi' : l ≤ x := min_le_left _ _
  refine ⟨l, fun y hy ↦ persistent hε hMain hV hM hbudget hx ?_ ?_⟩
  · exact ⟨hlo.trans hy.1, by linarith [hy.2]⟩
  · exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

private theorem measure_of_persistence {V M : ℝ → ℝ} {X ε Δ m B K x : ℝ}
    (hε : 0 < ε) (hΔ : 0 < Δ) (hwidth : Δ ≤ X)
    (hMain : ∀ t ∈ Icc X (2 * X), m ≤ M t)
    (hV : ∀ u ∈ Icc X (2 * X), ∀ v ∈ Icc X (2 * X),
      |v - u| ≤ Δ → |V v - V u| ≤ B * Δ)
    (hM : ∀ u ∈ Icc X (2 * X), ∀ v ∈ Icc X (2 * X),
      |v - u| ≤ Δ → |M v - M u| ≤ K * Δ)
    (hbudget : (B + (1 + ε) * K) * Δ ≤ ε * m)
    (hx : x ∈ exceptionalSet V M X (2 * ε)) :
    ENNReal.ofReal Δ ≤ volume (exceptionalSet V M X ε) := by
  obtain ⟨l, hl⟩ := persistent_interval hε hΔ hwidth hMain hV hM hbudget hx
  simpa only [Real.volume_Icc, add_sub_cancel_left] using (measure_mono (μ := volume) hl)

theorem shiu_quantization_wall {a : ℕ → ℝ} {M : ℝ → ℝ}
    {X ε c h m B K x₀ : ℝ} (hX : 0 ≤ X) (hε : 0 < ε) (hc : 0 < c) (hh : 0 < h)
    (ha : ∀ n, 0 ≤ a n) (hwidth : c * ε * h ≤ X)
    (hMain : ∀ x ∈ Icc X (2 * X), m ≤ M x)
    (hStrips : ∀ x ∈ Icc X (2 * X),
      intervalSum a x (c * ε * h) + intervalSum a (x + h) (c * ε * h) ≤ B * (c * ε * h))
    (hM : ∀ u ∈ Icc X (2 * X), ∀ v ∈ Icc X (2 * X),
      |v - u| ≤ c * ε * h → |M v - M u| ≤ K * (c * ε * h))
    (hbudget : (B + (1 + ε) * K) * (c * ε * h) ≤ ε * m)
    (hx : x₀ ∈ exceptionalSet (fun x ↦ intervalSum a x h) M X (2 * ε)) :
    ENNReal.ofReal (c * ε * h) ≤
      volume (exceptionalSet (fun x ↦ intervalSum a x h) M X ε) := by
  refine measure_of_persistence hε (by positivity) hwidth hMain ?_ hM hbudget hx
  intro u hu v hv huv
  rcases le_total u v with h | h
  · exact (intervalSum_sub_le_boundary ha (hX.trans hu.1) hh h
      (by linarith [(abs_le.mp huv).2])).trans (hStrips u hu)
  · rw [abs_sub_comm]
    exact (intervalSum_sub_le_boundary ha (hX.trans hv.1) hh h
      (by linarith [(abs_le.mp huv).1])).trans (hStrips v hv)

theorem sub_h_measure_implies_empty {V M : ℝ → ℝ} {X ε Δ m B K : ℝ}
    (hε : 0 < ε) (hΔ : 0 < Δ) (hwidth : Δ ≤ X)
    (hMain : ∀ t ∈ Icc X (2 * X), m ≤ M t)
    (hV : ∀ u ∈ Icc X (2 * X), ∀ v ∈ Icc X (2 * X),
      |v - u| ≤ Δ → |V v - V u| ≤ B * Δ)
    (hM : ∀ u ∈ Icc X (2 * X), ∀ v ∈ Icc X (2 * X),
      |v - u| ≤ Δ → |M v - M u| ≤ K * Δ)
    (hbudget : (B + (1 + ε) * K) * Δ ≤ ε * m)
    (hSmall : volume (exceptionalSet V M X ε) < ENNReal.ofReal Δ) :
    exceptionalSet V M X (2 * ε) = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro x hx
  exact hSmall.not_ge (measure_of_persistence hε hΔ hwidth hMain hV hM hbudget hx)

noncomputable def badAnchors (V M : ℝ → ℝ) (N : ℕ) (ε : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.Ico N (2 * N)).filter fun n ↦ (n : ℝ) ^ 2 ∈ exceptionalSet V M ((N : ℝ) ^ 2) ε

theorem square_anchor_persistence {V M : ℝ → ℝ} {N : ℕ} {ε Δ m B K : ℝ}
    (hN : 16 ≤ N) (hε : 0 < ε) (hΔ : 0 < Δ) (hstep : Δ ≤ 2 * (N : ℝ))
    (hMain : ∀ t ∈ Icc ((N : ℝ) ^ 2) (2 * (N : ℝ) ^ 2), m ≤ M t)
    (hV : ∀ u ∈ Icc ((N : ℝ) ^ 2) (2 * (N : ℝ) ^ 2),
      ∀ v ∈ Icc ((N : ℝ) ^ 2) (2 * (N : ℝ) ^ 2),
      |v - u| ≤ Δ → |V v - V u| ≤ B * Δ)
    (hM : ∀ u ∈ Icc ((N : ℝ) ^ 2) (2 * (N : ℝ) ^ 2),
      ∀ v ∈ Icc ((N : ℝ) ^ 2) (2 * (N : ℝ) ^ 2),
      |v - u| ≤ Δ → |M v - M u| ≤ K * Δ)
    (hbudget : (B + (1 + ε) * K) * Δ ≤ ε * m) :
    ∃ l : ℕ → ℝ,
      (∀ n ∈ badAnchors V M N (2 * ε),
        Ico (l n) (l n + Δ) ⊆ exceptionalSet V M ((N : ℝ) ^ 2) ε) ∧
      (↑(badAnchors V M N (2 * ε)) : Set ℕ).PairwiseDisjoint
        (fun n ↦ Ico (l n) (l n + Δ)) ∧
      ((badAnchors V M N (2 * ε)).card : ℝ) * Δ ≤
        (volume (exceptionalSet V M ((N : ℝ) ^ 2) ε)).toReal := by
  classical
  let X := (N : ℝ) ^ 2
  let S := badAnchors V M N (2 * ε)
  let q := √(2 : ℝ) * N
  let l : ℕ → ℝ := fun n ↦ min ((n : ℝ) ^ 2) (2 * X - (q - n + 1) * Δ)
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : q ^ 2 = 2 * X := by
    dsimp [q, X]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hq' : 0 ≤ q := by dsimp [q]; positivity
  have hroot : √(2 : ℝ) ≤ 17 / 12 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hqN : q ≤ (17 / 12 : ℝ) * N := mul_le_mul_of_nonneg_right hroot (by positivity)
  have anchor (n : ℕ) (hn : n ∈ S) :
      (N : ℝ) ≤ n ∧ (n : ℝ) ^ 2 ∈ exceptionalSet V M X (2 * ε) := by
    have H : n ∈ Finset.Ico N (2 * N) ∧
        (n : ℝ) ^ 2 ∈ exceptionalSet V M X (2 * ε) := by
      simpa only [S, badAnchors, Finset.mem_filter] using hn
    exact ⟨by exact_mod_cast (Finset.mem_Ico.mp H.1).1, H.2⟩
  have subset (n : ℕ) (hn : n ∈ S) : Ico (l n) (l n + Δ) ⊆ exceptionalSet V M X ε := by
    obtain ⟨hnN, hnE⟩ := anchor n hn
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hnq : (n : ℝ) ≤ q := by nlinarith [hnE.1.2, hq]
    have hqn : q - n ≤ (N : ℝ) / 2 - 1 := by linarith
    have hΔX : (q - n + 1) * Δ ≤ X := by
      calc
        _ ≤ ((N : ℝ) / 2) * (2 * (N : ℝ)) :=
          mul_le_mul (by linarith) hstep hΔ.le (by positivity)
        _ = X := by dsimp [X]; ring
    have hdiff : (q - n) * Δ ≤ 2 * X - (n : ℝ) ^ 2 := by
      have hΔ' : Δ ≤ q + n := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hΔ' (sub_nonneg.mpr hnq)]
    have hlo : X ≤ l n := le_min hnE.1.1 (by linarith)
    have hhi : l n + Δ ≤ 2 * X := by
      have H : l n ≤ 2 * X - (q - n + 1) * Δ := min_le_right _ _
      nlinarith [mul_nonneg (sub_nonneg.mpr hnq) hΔ.le]
    have hnear : (n : ℝ) ^ 2 - Δ ≤ l n := le_min (by linarith) (by nlinarith)
    have hnear' : l n ≤ (n : ℝ) ^ 2 := min_le_left _ _
    intro x hx
    apply persistent hε hMain hV hM hbudget hnE
    · exact ⟨hlo.trans hx.1, hx.2.le.trans hhi⟩
    · exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have horder (i j : ℕ) (hi : i ∈ S) (hij : i < j) : l i + Δ ≤ l j := by
    have hNle := (anchor i hi).1
    have hgap : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hsum : 2 * (N : ℝ) ≤ i + (j : ℝ) := by linarith
    have h₁ : (i : ℝ) ^ 2 + Δ ≤ (j : ℝ) ^ 2 := by
      have H := mul_le_mul (show 1 ≤ (j : ℝ) - i by linarith) hsum
        (show 0 ≤ 2 * (N : ℝ) by positivity) (show 0 ≤ (j : ℝ) - i by linarith)
      nlinarith
    have h₂ : Δ ≤ ((j : ℝ) - i) * Δ := by nlinarith [mul_nonneg hΔ.le (by linarith :
      0 ≤ (j : ℝ) - i - 1)]
    change l i + Δ ≤ min ((j : ℝ) ^ 2) (2 * X - (q - j + 1) * Δ)
    apply le_min
    · have H : l i ≤ (i : ℝ) ^ 2 := min_le_left _ _
      linarith
    · have H : l i ≤ 2 * X - (q - i + 1) * Δ := min_le_right _ _
      nlinarith
  have hd : (↑S : Set ℕ).PairwiseDisjoint (fun n ↦ Ico (l n) (l n + Δ)) := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.disjoint_left.2 fun _ hx hy ↦ hx.2.not_ge ((horder i j hi h).trans hy.1)
    · exact Set.disjoint_left.2 fun _ hx hy ↦ hy.2.not_ge ((horder j i hj h).trans hx.1)
  refine ⟨l, subset, hd, ?_⟩
  have hm : volume (⋃ n ∈ S, Ico (l n) (l n + Δ)) ≤
      volume (exceptionalSet V M X ε) :=
    measure_mono (iUnion₂_subset subset)
  have hfin : volume (exceptionalSet V M X ε) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono (fun _ hx ↦ hx.1))
  have hs : volume (⋃ n ∈ S, Ico (l n) (l n + Δ)) = ENNReal.ofReal ((S.card : ℝ) * Δ) := by
    rw [measure_biUnion_finset hd (fun _ _ ↦ measurableSet_Ico)]
    simp only [Real.volume_Ico, add_sub_cancel_left, Finset.sum_const]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, nsmul_eq_mul]
  have H := ENNReal.toReal_mono hfin hm
  rwa [hs, ENNReal.toReal_ofReal (by positivity)] at H

/-- Uniform local control from the two short strips and the main term. -/
def PersistenceBounds (V M : ℝ → ℝ) (X ε Δ m : ℝ) : Prop :=
  ∃ B K : ℝ,
    (∀ x ∈ Icc X (2 * X), m ≤ M x) ∧
    (∀ u ∈ Icc X (2 * X), ∀ v ∈ Icc X (2 * X),
      |v - u| ≤ Δ → |V v - V u| ≤ B * Δ) ∧
    (∀ u ∈ Icc X (2 * X), ∀ v ∈ Icc X (2 * X),
      |v - u| ≤ Δ → |M v - M u| ≤ K * Δ) ∧
    (B + (1 + ε) * K) * Δ ≤ ε * m

private theorem lp_ratio_eventually_lt {p s C ε c d A r : ℝ}
    (_hp : 0 < p) (hC : 0 ≤ C) (hε : 0 < ε) (hc : 0 < c) (hd : 0 < d)
    (hgap : r < (p + 1) / 2) :
    ∀ᶠ X : ℝ in atTop, 1 < X ∧
      (C * X ^ r * (Real.log X) ^ A) /
        (ε * (c * (2 * √X) * (Real.log X) ^ (s - 1))) ^ p < d * (2 * √X) := by
  let k := (ε * c * 2) ^ p
  let g := (p + 1) / 2 - r
  let b := A - (s - 1) * p
  have hk : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  have hsmall := (isLittleO_log_rpow_rpow_atTop b (sub_pos.mpr hgap)).def
    (c := d * k / (C + 1)) (by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsmall] with X hX he
  have hx : 0 < X := by linarith
  have hl := Real.log_pos hX
  have hm : 0 < ε * (c * (2 * √X) * Real.log X ^ (s - 1)) := by positivity
  have hxg := Real.rpow_pos_of_pos hx g
  have hxl := Real.rpow_pos_of_pos hx r
  have hlp := Real.rpow_pos_of_pos hl ((s - 1) * p)
  have hlb := Real.rpow_pos_of_pos hl b
  rw [Real.norm_of_nonneg hlb.le, Real.norm_of_nonneg hxg.le] at he
  have he' : (C + 1) * Real.log X ^ b ≤ d * k * X ^ g := by
    calc
      _ ≤ (C + 1) * (d * k / (C + 1) * X ^ g) :=
        mul_le_mul_of_nonneg_left he (by linarith)
      _ = _ := by field_simp [show C + 1 ≠ 0 by linarith]
  have H := (mul_lt_mul_of_pos_right (show C < C + 1 by linarith) hlb).trans_le he'
  have Hp : (ε * (c * (2 * √X) * Real.log X ^ (s - 1))) ^ p =
      k * X ^ (p / 2) * Real.log X ^ ((s - 1) * p) := by
    rw [show ε * (c * (2 * √X) * Real.log X ^ (s - 1)) =
      (ε * c * 2) * √X * Real.log X ^ (s - 1) by ring,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_mul hl.le,
      show 1 / 2 * p = p / 2 by ring]
  refine ⟨hX, (div_lt_iff₀ (Real.rpow_pos_of_pos hm p)).2 ?_⟩
  have H' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right H hxl) hlp
  have hlog : Real.log X ^ b * Real.log X ^ ((s - 1) * p) = Real.log X ^ A := by
    rw [← Real.rpow_add hl, show b + (s - 1) * p = A by dsimp [b]; ring]
  have hpow : X ^ g * X ^ r = √X * X ^ (p / 2) := by
    rw [← Real.rpow_add hx, Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    congr 1
    dsimp [g]
    ring
  calc
    C * X ^ r * Real.log X ^ A =
        C * Real.log X ^ b * X ^ r * Real.log X ^ ((s - 1) * p) := by rw [← hlog]; ring
    _ < d * k * X ^ g * X ^ r * Real.log X ^ ((s - 1) * p) := H'
    _ = d * √X * (ε * (c * (2 * √X) * Real.log X ^ (s - 1))) ^ p := by
      rw [Hp]
      calc
        _ = d * k * (X ^ g * X ^ r) * Real.log X ^ ((s - 1) * p) := by ring
        _ = _ := by rw [hpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hd.le (Real.sqrt_nonneg X)])
      (Real.rpow_pos_of_pos hm p).le

theorem lp_shatter_forces_empty {V M : ℝ → ℝ → ℝ} {p s C ε c d A r : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C) (hε : 0 < ε) (hc : 0 < c) (hd : 0 < d)
    (hgap : r < (p + 1) / 2)
    (hControl : ∀ᶠ X in atTop, PersistenceBounds (V X) (M X) X ε
      (d * (2 * √X)) (c * (2 * √X) * (Real.log X) ^ (s - 1)))
    (hMoment : ∀ᶠ X in atTop, Measurable (V X) ∧ Measurable (M X) ∧
      IntegrableOn (fun x ↦ |V X x - M X x| ^ p) (Icc X (2 * X)) ∧
      (∫ x in Icc X (2 * X), |V X x - M X x| ^ p) ≤ C * X ^ r * (Real.log X) ^ A) :
    ∀ᶠ X in atTop, exceptionalSet (V X) (M X) X (2 * ε) = ∅ := by
  have hRatio := lp_ratio_eventually_lt (s := s) (A := A) hp hC hε hc hd hgap
  filter_upwards [hControl, hMoment, hRatio, eventually_gt_atTop ((2 * d) ^ 2)] with
    X hctrl hmom hratio hlarge
  obtain ⟨B, K, hm, hV, hM, hb⟩ := hctrl
  obtain ⟨hVm, hMm, hi, hv⟩ := hmom
  have hX : 0 < X := by linarith [hratio.1]
  have hsqrt := Real.sqrt_pos.2 hX
  have hm' : 0 < c * (2 * √X) * (Real.log X) ^ (s - 1) :=
    mul_pos (mul_pos hc (by positivity)) (Real.rpow_pos_of_pos (Real.log_pos hratio.1) _)
  have hwidth : d * (2 * √X) ≤ X := by
    have H := (Real.sq_sqrt hX.le)
    have H' : 2 * d ≤ √X := Real.le_sqrt_of_sq_le hlarge.le
    nlinarith [mul_le_mul_of_nonneg_right H' hsqrt.le]
  apply sub_h_measure_implies_empty hε (by positivity) hwidth hm hV hM hb
  refine (exceptional_measure_markov hε hm' hp hVm hMm hm hi).trans_lt ?_
  apply ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < d * (2 * √X)) |>.2
  exact (div_le_div_of_nonneg_right hv
    (Real.rpow_nonneg (mul_nonneg hε.le hm'.le) p)).trans_lt hratio.2

theorem l4_shatter_forces_empty {V M : ℝ → ℝ → ℝ} {s C ε c d η : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (hε : 0 < ε) (hc : 0 < c) (hd : 0 < d)
    (hControl : ∀ᶠ X in atTop, PersistenceBounds (V X) (M X) X ε
      (d * (2 * √X)) (c * (2 * √X) * (Real.log X) ^ (s - 1)))
    (hMoment : ∀ᶠ X in atTop, Measurable (V X) ∧ Measurable (M X) ∧
      IntegrableOn (fun x ↦ (V X x - M X x) ^ 4) (Icc X (2 * X)) ∧
      (∫ x in Icc X (2 * X), (V X x - M X x) ^ 4) ≤ C * X ^ (5 / 2 - η)) :
    ∀ᶠ X in atTop, exceptionalSet (V X) (M X) X (2 * ε) = ∅ := by
  refine lp_shatter_forces_empty (p := 4) (A := 0) (r := 5 / 2 - η)
    (by norm_num) hC hε hc hd (by linarith) hControl ?_
  have hpow (x : ℝ) : |x| ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [Real.rpow_ofNat]
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  simpa only [Real.rpow_zero, mul_one, hpow] using hMoment

theorem gaussian_lp_shatter_forces_empty {V M : ℝ → ℝ → ℝ} {p s C ε c d A : ℝ}
    (hp : 2 < p) (hC : 0 ≤ C) (hε : 0 < ε) (hc : 0 < c) (hd : 0 < d)
    (hControl : ∀ᶠ X in atTop, PersistenceBounds (V X) (M X) X ε
      (d * (2 * √X)) (c * (2 * √X) * (Real.log X) ^ (s - 1)))
    (hMoment : ∀ᶠ X in atTop, Measurable (V X) ∧ Measurable (M X) ∧
      IntegrableOn (fun x ↦ |V X x - M X x| ^ p) (Icc X (2 * X)) ∧
      (∫ x in Icc X (2 * X), |V X x - M X x| ^ p) / X ≤ C * X ^ (p / 4) * (Real.log X) ^ A) :
    ∀ᶠ X in atTop, exceptionalSet (V X) (M X) X (2 * ε) = ∅ := by
  refine lp_shatter_forces_empty (p := p) (A := A) (r := 1 + p / 4) (by linarith) hC hε hc hd
    (by linarith) hControl ?_
  filter_upwards [hMoment, eventually_gt_atTop (0 : ℝ)] with X h hx
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  have hv := (div_le_iff₀ hx).1 h.2.2.2
  rw [Real.rpow_add hx, Real.rpow_one]
  convert hv using 1
  ring

end LegendreConjecture.SubSelberg

end
