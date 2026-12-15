module

public import LegendreConjecture.CriticalBlocks
public import LegendreConjecture.EulerPackets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler factors on the closed critical half-plane and beyond

The estimates in the s variable are uniform in the twist. To the left of the
critical line we use a different estimate, in the log-prime variable, on pairs
at which the twist agrees.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Complex Finset Euler

def size (p : ℕ) := Real.exp (-(1 / 2 : ℝ) * Real.log p)

def factor (a : Twist) (p : ℕ) (s : ℂ) := log (1 + term a p s)

theorem size_pos (p : ℕ) : 0 < size p := Real.exp_pos _

theorem exp_square (N : ℕ) (hN : 0 < N) :
    size (N ^ 2) = 1 / (N : ℝ) := by
  unfold size
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  rw [show -(1 / 2 : ℝ) * (2 * Real.log N) = -Real.log N by ring, Real.exp_neg,
    Real.exp_log (by positivity), one_div]

theorem size_anti {p r : ℕ} (hp : 0 < p) (h : p ≤ r) : size r ≤ size p :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Real.log_le_log (by positivity) (by exact_mod_cast h)) (by norm_num))

theorem size_half {p : ℕ} (hp : 4 ≤ p) : size p ≤ 1 / 2 :=
  (size_anti (p := 2 ^ 2) (by decide) hp).trans (by rw [exp_square 2 (by decide)]; norm_num)

private theorem exp_lip {x y : ℂ} {c : ℝ} (hx : x.re ≤ c) (hy : y.re ≤ c) :
    ‖exp x - exp y‖ ≤ Real.exp c * ‖x - y‖ := by
  have h : Convex ℝ {z : ℂ | z.re ≤ c} := convex_halfSpace_le reLm.isLinear c
  refine h.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ (hasDerivAt_exp z).differentiableAt)
    (fun z hz ↦ ?_) hy hx
  rw [(hasDerivAt_exp z).deriv, norm_exp]
  exact Real.exp_le_exp.mpr hz

theorem log_lip {u v : ℂ} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    ‖log (1 + u) - log (1 + v)‖ ≤ 2 * ‖u - v‖ := by
  let S := Metric.closedBall (0 : ℂ) (1 / 2)
  have hd (z : ℂ) (hz : z ∈ S) :
      HasDerivAt (fun w : ℂ ↦ log (1 + w)) (1 / (1 + z)) z :=
    ((hasDerivAt_id' z).const_add 1).clog (mem_slitPlane_of_norm_lt_one
      ((show ‖z‖ ≤ 1 / 2 by simpa [S] using hz).trans_lt (by norm_num)))
  refine (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (f := fun w : ℂ ↦ log (1 + w)) (fun z hz ↦ (hd z hz).differentiableAt)
    (fun z hz ↦ ?_) (by simpa [S] using hv) (by simpa [S] using hu)
  rw [(hd z hz).deriv, norm_div, norm_one]
  have hz' : ‖z‖ ≤ 1 / 2 := by simpa [S] using hz
  have h1 : 1 / 2 ≤ ‖1 + z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  exact (div_le_iff₀ (by linarith : 0 < ‖1 + z‖)).mpr (by linarith)

theorem term_critical {a : Twist} (ha : unitBound a) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖term a p s‖ ≤ size p :=
  (term_bound ha hp s).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hs) (Real.log_natCast_nonneg _)))

theorem factor_bound {a : Twist} (ha : unitBound a) {p : ℕ} (hp : p.Prime)
    (hp4 : 4 ≤ p) {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖factor a p s‖ ≤ 2 * size p := by
  have he := term_critical ha hp hs
  exact (norm_log_one_add_half_le_self (he.trans (size_half hp4))).trans
    (mul_le_mul (by norm_num) he (norm_nonneg _) (by norm_num))

private theorem arg_bound {s : ℂ} {p : ℕ} {d : ℝ} (hs : d ≤ s.re) :
    (-s * (Real.log p : ℂ)).re ≤ -d * Real.log p := by
  simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hs) (Real.log_natCast_nonneg _)

theorem term_lip {a : Twist} (ha : unitBound a) {p : ℕ} (hp : p.Prime)
    {s t : ℂ} (hs : 1 / 2 ≤ s.re) (ht : 1 / 2 ≤ t.re) :
    ‖term a p s - term a p t‖ ≤ size p * (‖s - t‖ * Real.log p) := by
  rw [term, term, ← mul_sub, norm_mul, norm_neg]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ha _ hp)).trans ?_
  have h := exp_lip (arg_bound (p := p) hs) (arg_bound (p := p) ht)
  rw [← sub_mul, neg_sub_neg, norm_mul, norm_sub_rev t s, norm_real,
    Real.norm_of_nonneg (Real.log_natCast_nonneg _)] at h
  exact h

theorem factor_lip {a : Twist} (ha : unitBound a) {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p)
    {s t : ℂ} (hs : 1 / 2 ≤ s.re) (ht : 1 / 2 ≤ t.re) :
    ‖factor a p s - factor a p t‖ ≤ 2 * (size p * (‖s - t‖ * Real.log p)) :=
  (log_lip ((term_critical ha hp hs).trans (size_half hp4))
    ((term_critical ha hp ht).trans (size_half hp4))).trans
    (mul_le_mul_of_nonneg_left (term_lip ha hp hs ht) (by norm_num))

private theorem log_dist_one {p r N W : ℕ} (hN : 0 < N) (hp : 0 < p) (hr : N ^ 2 ≤ r)
    (he : p ≤ r + 4 * W * N) :
    Real.log p - Real.log r ≤ 4 * W / (N : ℝ) := by
  have hr' : (N : ℝ) ^ 2 ≤ r := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) hr'
  have h := Real.log_le_sub_one_of_pos (show 0 < (p : ℝ) / r by positivity)
  rw [Real.log_div (by positivity) hr0.ne'] at h
  have he' : (p : ℝ) ≤ r + 4 * W * N := by exact_mod_cast he
  refine h.trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hr0]
  have hn : 0 < (N : ℝ) := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) W),
    mul_le_mul_of_nonneg_right he' hn.le]

/-- Matching the twist turns a spacing estimate for the primes into a bound
that decays past the matching scale. -/
theorem paired_bound {p r N W : ℕ} (hN : 0 < N) (hp : p.Prime) (hr : r.Prime)
    (hl : N ^ 2 ≤ p) (hl' : N ^ 2 ≤ r)
    (hpr : p ≤ r + 4 * W * N) (hrp : r ≤ p + 4 * W * N)
    {a : Twist} (ha : unitBound a) (he : a p = a r)
    {s : ℂ} {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ s.re) (hsmall : 1 ≤ δ * Real.log N) :
    ‖factor a p s - factor a r s‖ ≤
      min 4 (8 * W * ‖s‖ / N) / (N : ℝ) ^ (2 * δ) := by
  let c := -(Real.log N * (2 * δ))
  have heq : Real.exp c = ((N : ℝ) ^ (2 * δ))⁻¹ := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_neg]
  have hc : Real.exp c ≤ 1 / 2 := by
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [← inv_eq_one_div, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg,
      Real.exp_le_exp]
    unfold c
    linarith
  have hlower {l : ℕ} (hh : N ^ 2 ≤ l) : -δ * Real.log l ≤ c := by
    have hlog := Real.log_le_log (show 0 < ((N ^ 2 : ℕ) : ℝ) by positivity) (Nat.cast_le.mpr hh)
    rw [Nat.cast_pow, Real.log_pow] at hlog
    push_cast at hlog
    unfold c
    linarith only [mul_le_mul_of_nonneg_left hlog hd.le]
  have hb {l : ℕ} (h : l.Prime) (hh : N ^ 2 ≤ l) : ‖term a l s‖ ≤ Real.exp c :=
    (term_bound ha h s).trans (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (neg_le_neg hs) (Real.log_natCast_nonneg l)).trans (hlower hh)))
  have hp' := hb hp hl
  have hr' := hb hr hl'
  refine (log_lip (hp'.trans hc) (hr'.trans hc)).trans ?_
  rw [div_eq_mul_inv, ← heq]
  rcases min_choice (4 : ℝ) (8 * W * ‖s‖ / N) with hmin | hmin <;> rw [hmin]
  · linarith only [norm_sub_le (term a p s) (term a r s), hp', hr']
  apply le_trans (b := 2 * (Real.exp c * (‖s‖ * (4 * W / N)))) _ (le_of_eq (by ring))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [term, term, he, ← mul_sub, norm_mul, norm_neg]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ha _ hr)).trans ?_
  have h := exp_lip ((arg_bound hs).trans (hlower hl)) ((arg_bound hs).trans (hlower hl'))
  rw [← mul_sub, norm_mul, norm_neg, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ?_) (norm_nonneg _)) (Real.exp_pos _).le)
  exact ⟨log_dist_one hN hp.pos hl' hpr, log_dist_one hN hr.pos hl hrp⟩

end LegendreConjecture.Critical
