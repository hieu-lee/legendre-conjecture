module

public import LegendreConjecture.Erdos385Bounds
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A narrow prime-product test near the diagonal

The smaller prime is within 10δ of the target in units of N. For the
main term it suffices to use primes between (1+5δ)N and (1+6δ)N.
The constants are allowed to depend on the positive fixed width.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Filter MeasureTheory Set

structure NarrowWidth where
  d : ℝ
  pos : 0 < d
  small : d ≤ 1 / 1000

namespace NarrowWidth

variable (w : NarrowWidth)

def smallBump : ContDiffBump (1 - 5 * w.d) :=
  ⟨4 * w.d, 5 * w.d, by linarith [w.pos], by linarith [w.pos]⟩

def shortBump : ContDiffBump (w.d / 2) :=
  ⟨w.d / 4, w.d / 2, by linarith [w.pos], by linarith [w.pos]⟩

theorem small_range {v : ℝ} (hv : w.smallBump v ≠ 0) :
    1 - 10 * w.d < v ∧ v < 1 := by
  have h : v ∈ Function.support w.smallBump := hv
  rw [w.smallBump.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
  change -(5 * w.d) < v - (1 - 5 * w.d) ∧ v - (1 - 5 * w.d) < 5 * w.d at h
  constructor <;> linarith

theorem short_range {v : ℝ} (hv : w.shortBump v ≠ 0) :
    0 < v ∧ v < w.d := by
  have h : v ∈ Function.support w.shortBump := hv
  rw [w.shortBump.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
  change -(w.d / 2) < v - w.d / 2 ∧ v - w.d / 2 < w.d / 2 at h
  constructor <;> linarith

def profile : ProductProfile where
  center := 1 - 5 * w.d
  small := w.smallBump
  small_support := fun _ h => ⟨by linarith [(w.small_range h).1, w.small], (w.small_range h).2⟩
  large := fun _ => 1
  large_nonneg := zero_le_one
  large_le := le_rfl
  position := w.d / 2
  window := w.shortBump
  window_support := fun _ h => ⟨(w.short_range h).1.le, by linarith [(w.short_range h).2, w.small]⟩

private theorem kernel_lower {N : ℕ} (hN : 1 ≤ N) {u : ℝ}
    (hu : Real.exp u ∈ Icc (1 - 7 * w.d) (1 - w.d)) :
    w.d / 4 ≤ ∫ r in Icc (0 : ℝ) (1 / 100),
      Real.exp (u - r / N) * w.smallBump (Real.exp (u - r / N)) * w.shortBump r := by
  let f : ℝ → ℝ := fun r ↦
    Real.exp (u - r / N) * w.smallBump (Real.exp (u - r / N)) * w.shortBump r
  have he : Continuous (fun r : ℝ ↦ Real.exp (u - r / N)) := by fun_prop
  have hf : Continuous f :=
    (he.mul (w.smallBump.continuous.comp he)).mul w.shortBump.continuous
  have hd := w.pos
  have hd' := w.small
  have hsub : Icc (w.d / 4) (3 * w.d / 4) ⊆ Icc (0 : ℝ) (1 / 100) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := by linarith
  calc
    w.d / 4 = ∫ _ in Icc (w.d / 4) (3 * w.d / 4), (1 / 2 : ℝ) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      simp only [smul_eq_mul]
      ring
    _ ≤ ∫ r in Icc (w.d / 4) (3 * w.d / 4), f r := by
      apply setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
        (hf.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
      intro r hr
      have hr₁ := (hsub hr).1
      have hR₁ : 0 ≤ r / (N : ℝ) := div_nonneg hr₁ hNp.le
      have hR₂ : r / (N : ℝ) ≤ w.d := (div_le_iff₀ hNp).mpr
        ((show r ≤ w.d by linarith [hr.2]).trans (le_mul_of_one_le_right hd.le hN'))
      have he₁ : 1 - w.d ≤ Real.exp (-(r / (N : ℝ))) := by
        linarith [Real.add_one_le_exp (-(r / (N : ℝ)))]
      have he₂ : Real.exp (-(r / (N : ℝ))) ≤ 1 := by
        simpa using Real.exp_monotone (neg_nonpos.mpr hR₁)
      have hlo : 1 - 8 * w.d ≤ Real.exp (u - r / N) := by
        rw [sub_eq_add_neg u, Real.exp_add]
        exact le_trans (by nlinarith [sq_nonneg w.d])
          (mul_le_mul hu.1 he₁ (by linarith) (Real.exp_nonneg _))
      have hhi : Real.exp (u - r / N) ≤ 1 - w.d := by
        rw [sub_eq_add_neg u, Real.exp_add]
        exact (mul_le_of_le_one_right (Real.exp_nonneg _) he₂).trans hu.2
      have hA : w.smallBump (Real.exp (u - r / N)) = 1 := by
        apply w.smallBump.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact abs_le.mpr (show -(4 * w.d) ≤ _ ∧ _ ≤ 4 * w.d from ⟨by linarith, by linarith⟩)
      have hW : w.shortBump r = 1 := by
        apply w.shortBump.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact abs_le.mpr (show -(w.d / 4) ≤ _ ∧ _ ≤ w.d / 4 from
          ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      dsimp only [f]
      rw [hA, hW, mul_one, mul_one]
      linarith
    _ ≤ _ := setIntegral_mono_set (hf.continuousOn.integrableOn_compact isCompact_Icc)
      (ae_of_all _ fun _ ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _) w.smallBump.nonneg)
        w.shortBump.nonneg) (ae_of_all _ hsub)

private theorem scaled_theta {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => Chebyshev.theta (c * N) / N) atTop (nhds c) := by
  have ht := Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have h := ht.mul_const c
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  simp only [Function.comp_apply]
  field_simp

private theorem eventually_theta :
    ∀ᶠ N : ℕ in atTop, w.d / 2 * N ≤
      Chebyshev.theta ((1 + 6 * w.d) * N) - Chebyshev.theta ((1 + 5 * w.d) * N) := by
  have h := (scaled_theta (show 0 < 1 + 6 * w.d by linarith [w.pos])).sub
    (scaled_theta (show 0 < 1 + 5 * w.d by linarith [w.pos]))
  filter_upwards [(tendsto_order.mp h).1 (w.d / 2) (by linarith [w.pos]),
    eventually_gt_atTop (0 : ℕ)] with N hN hpos
  rw [← sub_div] at hN
  exact ((lt_div_iff₀ (by positivity : 0 < (N : ℝ))).mp hN).le

/-- Positive mass in a fixed narrow band near the square. -/
theorem main_lower : ∀ᶠ N : ℕ in atTop, ∀ u : ℝ,
    Real.exp u ∈ Icc (1 - w.d) (1 + 3 * w.d) →
    w.d^2 / 8 * N ≤ w.profile.smoothedPrimeMain N u := by
  filter_upwards [w.eventually_theta, eventually_ge_atTop (1 : ℕ)] with N htheta hN
  intro u hu
  let a : ℝ := (1 + 5 * w.d) * N
  let b : ℝ := (1 + 6 * w.d) * N
  have hd := w.pos
  have hd' := w.small
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (by linarith) hNpos.le
  have hb4 : b ≤ (4 * N : ℕ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hNpos.le
  let P := (⌊b⌋₊.primesLE) \ (⌊a⌋₊.primesLE)
  have hP : P ⊆ (4 * N).primesLE :=
    Finset.sdiff_subset.trans (Nat.primesLE_mono (Nat.floor_le_of_le hb4))
  have hmass : ∑ q ∈ P, Real.log (q : ℝ) = Chebyshev.theta b - Chebyshev.theta a := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    exact Finset.sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hab))
  unfold ProductProfile.smoothedPrimeMain
  simp only [profile, mul_one]
  calc
    _ ≤ ∑ q ∈ P, Real.log (q : ℝ) * (w.d / 4) := by
      rw [← Finset.sum_mul, hmass]
      exact le_trans (by ring_nf; exact le_rfl)
        (mul_le_mul_of_nonneg_right htheta (by positivity : 0 ≤ w.d / 4))
    _ ≤ _ := by
      refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hP ?_)
      · intro q hq
        obtain ⟨hqB, hqA⟩ := Finset.mem_sdiff.mp hq
        obtain ⟨hqle, hp⟩ := Nat.mem_primesLE.mp hqB
        have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hp.pos
        have hlo : a < (q : ℝ) := by
          by_contra! hle
          exact hqA (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' hp.ne_zero).mpr hle, hp⟩)
        have hhi := (Nat.le_floor_iff' hp.ne_zero).mp hqle
        have hq' : 1 + 5 * w.d ≤ (q : ℝ) / N := (le_div_iff₀ hNpos).mpr hlo.le
        have hq'' : (q : ℝ) / N ≤ 1 + 6 * w.d := (div_le_iff₀ hNpos).mpr hhi
        have hAu : Real.exp (u - Real.log ((q : ℝ) / N)) ∈
            Icc (1 - 7 * w.d) (1 - w.d) := by
          rw [Real.exp_sub, Real.exp_log (div_pos hq₀ hNpos)]
          constructor
          · apply (le_div_iff₀ (div_pos hq₀ hNpos)).mpr
            exact (mul_le_mul_of_nonneg_left hq'' (by linarith : 0 ≤ 1 - 7 * w.d)).trans
              (by nlinarith [hu.1, sq_nonneg w.d])
          · apply (div_le_iff₀ (div_pos hq₀ hNpos)).mpr
            exact le_trans (by nlinarith [hu.2]) (mul_le_mul_of_nonneg_left hq'
              (by linarith : 0 ≤ 1 - w.d))
        exact mul_le_mul_of_nonneg_left (w.kernel_lower hN hAu)
          (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
      · intro q hq _
        have hp := (Nat.mem_primesLE.mp hq).2
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
          (integral_nonneg fun _ => mul_nonneg
            (mul_nonneg (Real.exp_nonneg _) w.smallBump.nonneg) w.shortBump.nonneg)

end NarrowWidth
end LegendreConjecture.Erdos385
