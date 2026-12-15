module

public import LegendreConjecture.CriticalTaylor
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An inverse theorem for real Dirichlet series supported on primes

The rectangles may be very far apart. There is no growth condition in the
intervening gaps and no hypothesis of uniform almost periodicity.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Complex Finset Filter Metric
open scoped Topology

def Windows (F : ℂ → ℂ) (σ : ℝ) : Prop :=
  ∃ B : ℝ, ∀ H : ℝ, 0 < H → ∃ u : ℝ, ∀ z : ℂ, σ < z.re → z.re < 4 →
    z.im ∈ Set.Icc u (u + H) → (F z).re ≤ B

variable {F : ℂ → ℂ} {a : ℕ → ℝ} {σ : ℝ}

private theorem coords {t R : ℝ} {z : ℂ} (h : z ∈ closedBall (centre t) R) :
    |z.re - 2| ≤ R ∧ |z.im - t| ≤ R := by
  rw [mem_closedBall, dist_eq_norm] at h
  simpa using And.intro ((abs_re_le_norm _).trans h) ((abs_im_le_norm _).trans h)

private theorem truncate_right (hs : ∀ z : ℂ, 1 < z.re → HasSum (fun p ↦ monomial a p z) (F z))
    {η : ℝ} (hη : 0 < η) (U : Finset ℕ) :
    ∃ K : ℕ, U ⊆ range K ∧ ∀ z : ℂ, 3 / 2 ≤ z.re →
      ‖F z - ∑ p ∈ range K, monomial a p z‖ ≤ η := by
  obtain ⟨K, hK, hb⟩ := ((eventually_gt_atTop (U.sup id)).and
    ((tendsto_sum_nat_add (mass a (3 / 2))).eventually (ge_mem_nhds hη))).exists
  have hg : Summable (mass a (3 / 2)) := by
    simpa only [norm_monomial, show (3 / 2 : ℂ).re = 3 / 2 by norm_num] using
      (hs (3 / 2) (by norm_num)).summable.norm
  refine ⟨K, fun p hp ↦ mem_range.mpr ((show p ≤ U.sup id from le_sup (f := id) hp).trans_lt
    hK), fun z hz ↦ ?_⟩
  have he := hs z (by linarith)
  rw [← he.tsum_eq, ← he.summable.sum_add_tsum_nat_add K, add_sub_cancel_left]
  refine le_trans (((summable_nat_add_iff K).mpr he.summable).hasSum.norm_le_of_bounded
    ((summable_nat_add_iff K).mpr hg).hasSum ?_) hb
  intro p
  rw [norm_monomial, mass, mass]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hz) (Real.log_natCast_nonneg _))) (abs_nonneg _)

private theorem approximate (hσ : σ ≤ 1)
    (hf : DifferentiableOn ℂ F {z | σ < z.re})
    (hs : ∀ z : ℂ, 1 < z.re → HasSum (fun p ↦ monomial a p z) (F z))
    {r : ℝ} (hr : 0 ≤ r) (d : ℕ) (U : Finset ℕ) :
    ∃ K : ℕ, U ⊆ range K ∧ ∀ t : ℝ, ‖poly d r F (centre t) -
      poly d r (fun z ↦ ∑ p ∈ range K, monomial a p z) (centre t)‖ ≤ 1 := by
  obtain ⟨η, hη, ha⟩ := poly_small hr d
  obtain ⟨K, hK, hb⟩ := truncate_right hs hη U
  let g (z : ℂ) := ∑ p ∈ range K, monomial a p z
  have hg : Differentiable ℂ g := by unfold g monomial; fun_prop
  refine ⟨K, hK, fun t ↦ ?_⟩
  have hsub (z : ℂ) (hz : z ∈ closedBall (centre t) (1 / 2)) : 3 / 2 ≤ z.re := by
    linarith only [(abs_le.mp (coords hz).1).1]
  have hfc := hf.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds
    (show σ < (centre t).re by rw [centre_re]; linarith))
  have hgc := hg.analyticAt (centre t)
  have he := ha (centre t) (fun z ↦ F z - g z) ((hf.mono (fun z hz ↦ show σ < z.re by
    linarith only [hσ, hsub z hz])).sub hg.differentiableOn) (fun _ hz ↦ hb _ (hsub _ hz))
  unfold poly at *
  simp_rw [iteratedDeriv_fun_sub hfc.contDiffAt hgc.contDiffAt, mul_sub, sum_sub_distrib] at he
  exact he

private theorem align_range (ha : ∀ p, a p ≠ 0 → p.Prime) (K d : ℕ) (r : ℝ) :
    ∃ H > 0, ∀ u : ℝ, ∃ t ∈ Set.Icc u (u + H),
      3 / 4 * (∑ p ∈ range K, |truncated a r d p|) ≤
        (poly d r (fun z ↦ ∑ p ∈ range K, monomial a p z) (centre t)).re := by
  let P := (range K).filter (fun p ↦ a p ≠ 0)
  obtain ⟨H, hH, bh⟩ := signed_alignment P
    (fun p hp ↦ ha _ (mem_filter.mp hp).2) (truncated a r d)
  refine ⟨H, hH, fun u ↦ ?_⟩
  obtain ⟨t, ht, hl⟩ := bh u
  refine ⟨t, ht, ?_⟩
  rw [poly_sum]
  have hs (f : ℕ → ℝ) (hf : ∀ p, a p = 0 → f p = 0) :
      ∑ p ∈ P, f p = ∑ p ∈ range K, f p :=
    sum_filter_of_ne (fun p _ h he ↦ h (hf _ he))
  rw [hs (fun p ↦ |truncated a r d p|) (by intro p hp; simp [truncated, hp]),
    hs (fun p ↦ truncated a r d p * Real.cos (Real.log p * t))
      (by intro p hp; simp [truncated, hp])] at hl
  exact hl

private theorem disc_bound {c : ℂ} {R S M A : ℝ} (hR : 0 < R) (hRS : R < S)
    (hM : 0 < M) (hA : ‖F c‖ ≤ A) (hf : DifferentiableOn ℂ F (closedBall c S))
    (hu : ∀ z ∈ closedBall c S, (F z).re ≤ M) (z : ℂ) (hz : z ∈ closedBall c R) :
    ‖F z‖ ≤ 2 * M * R / (S - R) + A * (S + R) / (S - R) := by
  have htr : Set.MapsTo (fun u : ℂ ↦ u + c) (ball 0 S) (closedBall c S) := by
    intro u h
    apply ball_subset_closedBall
    simpa [mem_ball_iff_norm] using h
  have ht := hf.comp (show DifferentiableOn ℂ (fun u ↦ u + c) (ball 0 S) by fun_prop) htr
  have hl := mem_closedBall_iff_norm.mp hz
  have h := borelCaratheodory hM ht (fun _ h ↦ hu _ (htr h)) (hR.trans hRS)
    (mem_ball_zero_iff.mpr (hl.trans_lt hRS))
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at h
  have ha := (norm_nonneg _).trans hA
  have hs := sub_pos.mpr hRS
  have hs' := hR.trans hRS
  refine h.trans ?_
  gcongr

/-- A one-sided bound on a continuation on arbitrarily tall rectangles suffices for
absolute convergence right up to their left edge. -/
theorem Windows.prime_series (hw : Windows F σ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (ha : ∀ p, a p ≠ 0 → p.Prime) (hf : DifferentiableOn ℂ F {z | σ < z.re})
    (hs : ∀ z : ℂ, 1 < z.re → HasSum (fun p ↦ monomial a p z) (F z)) :
    Summable (mass a σ) := by
  have ht2 : Summable (mass a 2) := by
    simpa only [norm_monomial, show (2 : ℂ).re = 2 by norm_num] using
      (hs 2 (by norm_num)).summable.norm
  let A := ∑' p, mass a 2 p
  have hA (t : ℝ) : ‖F (centre t)‖ ≤ A :=
    (hs (centre t) (by simp)).norm_le_of_bounded ht2.hasSum
      (fun p ↦ by rw [norm_monomial, centre_re])
  obtain ⟨B, hb⟩ := hw
  refine summable_of_sum_le (c := 2 * (|B| + 3)) (fun _ ↦ by unfold mass; positivity) ?_
  intro U
  have interior (x : ℝ) (hx : σ < x) (hx' : x < 2) :
      ∑ p ∈ U, mass a x p ≤ 2 * (|B| + 3) := by
    let r := 2 - x
    have hr : 0 ≤ r := sub_nonneg.mpr hx'.le
    obtain ⟨R, hrR, hR⟩ := exists_between (show r < 2 - σ by unfold r; linarith)
    obtain ⟨S, hRS, hS⟩ := exists_between hR
    let M := |B| + 1
    let D := 2 * M * R / (S - R) + A * (S + R) / (S - R)
    have hBM : B ≤ M := le_trans (le_abs_self _) (by unfold M; linarith)
    have ht := tendsto_finsetSum U (fun p _ ↦ partial_limit a r p)
    rw [show 2 - r = x by unfold r; ring] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [poly_bound hr hrR D] with d hd
    obtain ⟨K, hK, he⟩ := approximate h1 hf hs hr d U
    obtain ⟨H, hH, hl⟩ := align_range ha K d r
    obtain ⟨u, hu⟩ := hb (H + 4) (by linarith)
    obtain ⟨t, ⟨ht1, ht2⟩, hc⟩ := hl (u + 2)
    have sub (z : ℂ) (hz : z ∈ closedBall (centre t) S) : σ < z.re := by
      linarith only [hS, (abs_le.mp (coords hz).1).1]
    have bound (z : ℂ) (hz : z ∈ closedBall (centre t) S) : (F z).re ≤ M := by
      refine (hu z (sub z hz) ?_ ?_).trans hBM
      · linarith only [h0, hS, (abs_le.mp (coords hz).1).2]
      obtain ⟨hl, hr⟩ := abs_le.mp (coords hz).2
      constructor <;> linarith
    have hd' : DifferentiableOn ℂ F (closedBall (centre t) S) := hf.mono sub
    have htail := hd (centre t) F (hd'.mono (closedBall_subset_closedBall hRS.le))
      (disc_bound (hr.trans_lt hrR) hRS (by unfold M; positivity) (hA t) hd' bound)
    have hx := bound (centre t - r) (by
      rw [mem_closedBall_iff_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr]
      exact (hrR.trans hRS).le)
    have htop := (abs_le.mp ((abs_re_le_norm _).trans htail)).1
    rw [sub_re] at htop
    have low := sum_le_sum_of_subset_of_nonneg (f := fun p ↦ |truncated a r d p|) hK
      (fun _ _ _ ↦ abs_nonneg _)
    have high := (abs_le.mp ((abs_re_le_norm _).trans (he t))).1
    rw [sub_re] at high
    linarith only [low, hc, high, htop, hx, show M = |B| + 1 from rfl, abs_nonneg B]
  have ht : Continuous (fun x ↦ ∑ p ∈ U, mass a x p) := by unfold mass; fun_prop
  refine le_of_tendsto (ht.continuousWithinAt (s := Set.Ioi σ) (x := σ)) ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds
    (show σ < 2 by linarith)).filter_mono nhdsWithin_le_nhds] with x hx hx'
  exact interior x hx hx'

end LegendreConjecture.Critical
