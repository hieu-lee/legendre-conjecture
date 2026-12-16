module

public import LegendreConjecture.Erdos385ProfileMain
public import LegendreConjecture.Erdos385SquareCover
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Near-optimal prime-pair covers on whole square intervals

The margin can approach the upper bound by any fixed relative precision.
All implied constants and the starting index may depend on the precision.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Filter MeasureTheory Set
open scoped ENNReal

namespace NarrowWidth

variable (w : NarrowWidth)

/-- A one-sided neighborhood in the logarithmic coordinate. -/
def tube (N n : ℕ) : Set ℝ :=
  let v := Real.log ((n : ℝ) / (N : ℝ) ^ 2)
  Ioc (v - w.d / N) v

def margin (t : ℕ) : ℕ := ⌊(1 - 15 * w.d) * t⌋₊

private theorem tube_range {N n : ℕ} (hN : 1 ≤ N) (hl : N ^ 2 ≤ n)
    (hu : (n : ℝ) ≤ (1 + 3 * w.d) * (N : ℝ) ^ 2) {u : ℝ} (hx : u ∈ w.tube N n) :
    Real.exp u ∈ Icc (1 - w.d) (1 + 3 * w.d) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd := w.pos
  have hr : 1 ≤ (n : ℝ) / (N : ℝ) ^ 2 :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast hl)
  have hp : 0 < (n : ℝ) / (N : ℝ) ^ 2 := zero_lt_one.trans_le hr
  have hdN := div_le_self hd.le (show 1 ≤ (N : ℝ) by exact_mod_cast hN)
  have hlo := Real.exp_monotone hx.1.le
  have hhi := Real.exp_monotone hx.2
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hp] at hlo
  rw [Real.exp_log hp] at hhi
  refine ⟨le_trans ?_ hlo, hhi.trans ((div_le_iff₀ (by positivity)).mpr hu)⟩
  exact le_trans (by linarith [Real.add_one_le_exp (-(w.d / (N : ℝ)))])
    (le_mul_of_one_le_left (Real.exp_nonneg _) hr)

private theorem term_support {N n t p q : ℕ} (hN : 1 ≤ N)
    (ht : N ≤ t) (ht' : (t : ℝ) ≤ (1 + w.d) * N)
    (hl : N ^ 2 ≤ n) (hu : (n : ℝ) ≤ (1 + 3 * w.d) * (N : ℝ) ^ 2)
    {u : ℝ} (hx : u ∈ w.tube N n)
    (hp : p ∈ N.primesLE) (hq : q ∈ (4 * N).primesLE)
    (hne : w.profile.primeProductTerm N u p q ≠ 0) :
    p ∈ squarePairs t n (w.margin t) ∧ n / p = q := by
  obtain ⟨hpN, hpP⟩ := Nat.mem_primesLE.mp hp
  have hqP := (Nat.mem_primesLE.mp hq).2
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hpP.pos
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hqP.pos
  have hd := w.pos
  have hd' := w.small
  unfold ProductProfile.primeProductTerm at hne
  dsimp only [profile] at hne
  have hA : w.smallBump ((p : ℝ) / N) ≠ 0 := fun h => hne (by simp [h])
  have hW : w.shortBump ((N : ℝ) * (u - Real.log ((p : ℝ) / N) -
      Real.log ((q : ℝ) / N))) ≠ 0 := fun h => hne (by rw [h, mul_zero])
  have hpl := (lt_div_iff₀ hNp).mp (w.small_range hA).1
  obtain ⟨hw₁, hw₂⟩ := w.short_range hW
  let v := Real.log ((p : ℝ) / N) + Real.log ((q : ℝ) / N)
  have hv : v = Real.log ((p : ℝ) * q / (N : ℝ) ^ 2) := by
    dsimp [v]
    rw [← Real.log_mul (div_pos hp₀ hNp).ne' (div_pos hq₀ hNp).ne']
    congr 1
    field_simp
  have hv' : v < u := by
    have := (mul_pos_iff_of_pos_left hNp).mp hw₁
    dsimp [v]
    linarith
  have hu' : u - v < w.d / N := by
    apply (lt_div_iff₀ hNp).mpr
    dsimp [v]
    linarith
  have hn₀ : 0 < (n : ℝ) := by
    exact_mod_cast (by nlinarith : 0 < n)
  have hs : 0 < (N : ℝ) ^ 2 := by positivity
  have hrat := div_pos hn₀ hs
  have hpqrat := div_pos (mul_pos hp₀ hq₀) hs
  have hm : (p : ℝ) * q < n := by
    have h := hv'.trans_le hx.2
    rw [hv] at h
    exact (div_lt_div_iff_of_pos_right hs).mp ((Real.log_lt_log_iff hpqrat hrat).mp h)
  have hlow : (n : ℝ) * Real.exp (-(2 * w.d / N)) < (p : ℝ) * q := by
    have h₁ : Real.log ((n : ℝ) / (N : ℝ) ^ 2) + -(2 * w.d / N) < v := by
      rw [mul_div_assoc]
      have hx₁ : Real.log ((n : ℝ) / (N : ℝ)^2) - w.d / N < u := hx.1
      linarith only [hx₁, hu']
    have h₂ := Real.exp_lt_exp.mpr h₁
    rw [Real.exp_add, hv, Real.exp_log hrat, Real.exp_log hpqrat] at h₂
    apply (div_lt_div_iff_of_pos_right hs).mp
    convert h₂ using 1
    ring
  have hdiff : (n : ℝ) - (p : ℝ) * q < 4 * w.d * N := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2 * w.d / (N : ℝ)))) hn₀.le
    have hn₂ := hu.trans (mul_le_mul_of_nonneg_right
      (by linarith : 1 + 3 * w.d ≤ 2) hs.le)
    have h₂ : (n : ℝ) * (2 * w.d / N) ≤ 4 * w.d * N := by
      exact (mul_le_mul_of_nonneg_right hn₂ (by positivity : 0 ≤ 2 * w.d / (N : ℝ))).trans_eq
        (by field_simp; ring)
    linarith
  have hpq : p ≤ q := by
    by_contra! h
    have hbad : (p : ℝ) * q + N ≤ (n : ℝ) := by
      exact_mod_cast (show p * q + N ≤ n from
        (by nlinarith [Nat.mul_le_mul hpN (show q + 1 ≤ N by omega)]))
    have := mul_le_mul_of_nonneg_right hd' hNp.le
    linarith
  have hgood : n + w.margin t < p * q + p := by
    have hnf : 0 ≤ 1 - 15 * w.d := by linarith
    have hf := Nat.floor_le (mul_nonneg hnf (Nat.cast_nonneg t))
    have ht₁ := mul_le_mul_of_nonneg_left ht' hnf
    have ht₂ := mul_le_mul_of_nonneg_right (show
      (1 - 15 * w.d) * (1 + w.d) ≤ 1 - 14 * w.d by nlinarith [sq_nonneg w.d]) hNp.le
    unfold margin
    exact_mod_cast (by linarith :
      (n : ℝ) + ↑⌊(1 - 15 * w.d) * t⌋₊ < (p : ℝ) * q + p)
  have hm' : p * q < n := by exact_mod_cast hm
  have he : n / p = q := Nat.div_eq_of_lt_le (by rw [mul_comm]; omega)
    (by rw [Nat.add_mul, one_mul, mul_comm q p]; omega)
  rw [squarePairs, Finset.mem_filter, he]
  exact ⟨⟨Nat.mem_primesLE.mpr ⟨hpN.trans ht, hpP⟩, hqP, hpq, hm', hgood⟩, rfl⟩

/-- The explicit density of witnesses required at each endpoint, before
dividing by the squared logarithm. -/
def density : ℝ := w.d ^ 2 / 32

private def thin (X n : ℕ) : Prop :=
  (n : ℝ) ≤ (1 + 3 * w.d) * (X.sqrt : ℝ) ^ 2 ∧
  ∃ t : ℕ, X.sqrt ≤ t ∧ (t : ℝ) ≤ (1 + w.d) * X.sqrt ∧
    ((squarePairs t n (w.margin t)).card : ℝ) * (Real.log (4 * (t : ℝ))) ^ 2 ≤ w.density * t

private theorem thin_loss {X n : ℕ} (hN : 1 ≤ X.sqrt) (hn : n ∈ Finset.Icc X (2 * X))
    (ht : w.thin X n) (hm : ∀ u : ℝ, Real.exp u ∈ Icc (1 - w.d) (1 + 3 * w.d) →
      w.d ^ 2 / 8 * X.sqrt ≤ w.profile.smoothedPrimeMain X.sqrt u) :
    ENNReal.ofReal ((X.sqrt : ℝ) / (256 / w.d ^ 5)) ≤ ∫⁻ u in exceptionLogInterval X n,
      ENNReal.ofReal ((w.profile.smoothedPrimeProducts X.sqrt u -
        w.profile.smoothedPrimeMain X.sqrt u) ^ 2) := by
  let N := X.sqrt
  obtain ⟨hu, t, ht₁, ht₂, ht₃⟩ := ht
  have hl : N ^ 2 ≤ n := (Nat.sqrt_le' X).trans (Finset.mem_Icc.mp hn).1
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hd := w.pos
  have hd' := w.small
  have hsub : w.tube N n ⊆ exceptionLogInterval X n := by
    apply Ioc_subset_Ioc_left
    apply sub_le_sub_left
    change w.d / (N : ℝ) ≤ 1 / (400 * (N : ℝ))
    field_simp
    linarith
  have hgap (u : ℝ) (hx : u ∈ w.tube N n) :
      w.d ^ 2 / 16 * N ≤ w.profile.smoothedPrimeMain N u -
        w.profile.smoothedPrimeProducts N u := by
    have hmain := hm u (w.tube_range hN hl hu hx)
    have hlog : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg
      (by exact_mod_cast (show 1 ≤ 4 * N by unfold N; omega))
    have hlog' : Real.log (4 * (N : ℝ)) ≤ Real.log (4 * (t : ℝ)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have ht' : (t : ℝ) ≤ 2 * N := ht₂.trans
      (mul_le_mul_of_nonneg_right (by linarith) hNp.le)
    have hsm : w.profile.smoothedPrimeProducts N u ≤ w.d ^ 2 / 16 * N := by
      refine (w.profile.products_le_count (n := n) (squarePairs t n (w.margin t))
        (fun _ hp _ hq => w.term_support hN ht₁ ht₂ hl hu hx hp hq)).trans ?_
      refine le_trans ?_ (ht₃.trans ?_)
      · gcongr
      · exact (mul_le_mul_of_nonneg_left ht' (show 0 ≤ w.density by
          unfold density; positivity)).trans_eq (by unfold density; ring)
    change _ ≤ w.profile.smoothedPrimeMain N u at hmain
    change w.d ^ 2 / 8 * N ≤ _ at hmain
    linarith only [hsm, hmain]
  calc
    _ = ∫⁻ _u in w.tube N n, ENNReal.ofReal ((w.d ^ 2 / 16 * (N : ℝ)) ^ 2) := by
      rw [lintegral_const, Measure.restrict_apply_univ, tube, Real.volume_Ioc,
        sub_sub_cancel, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change (N : ℝ) / (256 / w.d ^ 5) = _
      field_simp
      ring
    _ ≤ _ := by
      refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hsub)
      rw [ae_restrict_iff' (by exact measurableSet_Ioc)]
      filter_upwards with u hu'
      rw [sub_sq_comm]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hgap u hu') 2)

private theorem thin_budget (rh : RiemannHypothesis) : SeparatedBudget 3 w.thin := by
  have hd := w.pos
  apply separatedBudget_of_energy (w.profile.energy_of_rh rh)
    (by positivity : 0 < 256 / w.d ^ 5)
  filter_upwards [tendsto_nat_sqrt_atTop.eventually w.main_lower,
    tendsto_nat_sqrt_atTop.eventually (eventually_ge_atTop 1)] with X hm hN n hn ht
  exact w.thin_loss hN hn ht hm

private theorem root_of_failure {N t : ℕ} (hl : N ≤ t)
    (hu : (t : ℝ) + 1 ≤ (1 + w.d) * N) (ht : ¬SquareSupply t (w.margin t) w.density) :
    t ∈ thinRoots w.thin (N ^ 2) := by
  classical
  unfold SquareSupply at ht
  push Not at ht
  obtain ⟨n, hn, hthin⟩ := ht
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
  have hs : n.sqrt = t := (Nat.eq_sqrt'.mpr ⟨hn₁, hn₂⟩).symm
  have hd := w.pos
  have hd' := w.small
  have hreal : (n : ℝ) ≤ (1 + 3 * w.d) * (N : ℝ) ^ 2 := by
    calc
      _ ≤ ((t : ℝ) + 1) ^ 2 := by exact_mod_cast hn₂.le
      _ ≤ ((1 + w.d) * (N : ℝ)) ^ 2 := by gcongr
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hhi : n ≤ 2 * N ^ 2 := by
    exact_mod_cast hreal.trans (mul_le_mul_of_nonneg_right
      (by linarith : 1 + 3 * w.d ≤ 2) (sq_nonneg _))
  refine Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(Nat.pow_le_pow_left hl 2).trans hn₁, hhi⟩, ?_⟩, hs⟩
  rw [thin, Nat.sqrt_eq']
  exact ⟨hreal, t, hl, by linarith, hthin⟩

theorem square_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ((sparseSquareIndices (fun t => SquareSupply t (w.margin t) w.density) T).card : ℝ) ≤
        C * (1 + Real.log T)^3 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / w.d)
  have hd := w.pos
  have hkp : 0 < (k : ℝ) := (by positivity : (0 : ℝ) < 1 / w.d).trans hk
  refine sparseSquareIndices_bound (w.thin_budget rh)
    (show 1 ≤ k from Nat.cast_pos.mp hkp) ?_
  intro N t _ hl hu ht
  apply w.root_of_failure hl _ ht
  have hu' : (k : ℝ) * (t + 1 : ℝ) ≤ (k + 1 : ℝ) * N := by exact_mod_cast hu
  have hk' := (div_lt_iff₀ hd).mp hk
  apply le_of_mul_le_mul_left _ hkp
  refine hu'.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ k * (1 + w.d))
    (Nat.cast_nonneg _)

end NarrowWidth

theorem SquareSupply.mono {t H h : ℕ} {κ : ℝ} (ht : SquareSupply t H κ) (hh : h ≤ H) :
    SquareSupply t h κ := by
  intro n hn
  have hs : squarePairs t n H ⊆ squarePairs t n h := by
    intro p hp
    obtain ⟨hp, hq, hpq, hl, hu⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, hq, hpq, hl, by omega⟩
  exact (ht n hn).trans_le
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs)) (sq_nonneg _))

/-- Any fixed coefficient below one is attainable throughout all but
polylogarithmically many square cells. This includes a quantitative matching
of witnesses at each endpoint and the corresponding surviving unit minors. -/
theorem nearOptimalSquares_of_rh (rh : RiemannHypothesis) {c : ℝ} (hc : c < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ((sparseSquareIndices (fun t => SquareSupply t ⌊c * t⌋₊ κ) T).card : ℝ) ≤
        C * (1 + Real.log T)^3 := by
  classical
  let w : NarrowWidth :=
    ⟨min (1 / 1000) ((1 - c) / 15), lt_min (by norm_num) (by linarith), min_le_left _ _⟩
  have hw : c ≤ 1 - 15 * w.d := by
    have := show w.d ≤ (1 - c) / 15 from min_le_right _ _
    linarith
  obtain ⟨C, hC, hb⟩ := w.square_bound rh
  have hd := w.pos
  refine ⟨w.density, by unfold NarrowWidth.density; positivity, C, hC, ?_⟩
  filter_upwards [hb] with T hT
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hT
  intro t ht
  obtain ⟨ht, hf⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨ht, fun h => hf (h.mono ?_)⟩
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg t))

/-- In terms of F alone, the relative error can be arbitrarily small on every
endpoint of each surviving square cell. The threshold depends on c. -/
theorem square_interval_gain_of_rh (rh : RiemannHypothesis) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∃ B ⊆ Finset.Ico T (2 * T),
      (B.card : ℝ) ≤ C * (1 + Real.log T)^3 ∧
      ∀ t ∈ Finset.Ico T (2 * T), t ∉ B → ∀ n ∈ Finset.Ico (t ^ 2) ((t + 1) ^ 2),
        (n : ℝ) + c * Real.sqrt n < F n := by
  classical
  obtain ⟨b, hcb, hb⟩ := exists_between hc'
  obtain ⟨κ, hk, C, hC, hbound⟩ := nearOptimalSquares_of_rh rh hb
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (c / (b - c))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop T₀] with T hT hT'
  refine ⟨_, Finset.filter_subset _ _, hT, ?_⟩
  intro t ht ht' n hn
  have hs : SquareSupply t ⌊b * t⌋₊ κ :=
    of_not_not fun h => ht' (Finset.mem_filter.mpr ⟨ht, h⟩)
  have hgain : (n : ℝ) + ↑⌊b * t⌋₊ + 1 ≤ F n := by
    exact_mod_cast Nat.succ_le_of_lt (hs.gain hk.le hn)
  have ht₀ : (T₀ : ℝ) ≤ t := by exact_mod_cast hT'.trans (Finset.mem_Ico.mp ht).1
  have hgap := (div_lt_iff₀ (sub_pos.mpr hcb)).mp (hT₀.trans_le ht₀)
  have hroot : Real.sqrt n ≤ (t : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast (Finset.mem_Ico.mp hn).2.le⟩
  linarith only [hgain, hgap, Nat.lt_floor_add_one (b * (t : ℝ)),
    mul_le_mul_of_nonneg_left hroot hc]

end LegendreConjecture.Erdos385
