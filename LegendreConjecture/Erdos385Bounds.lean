module

public import LegendreConjecture.Erdos385Count
public import LegendreConjecture.Erdos385Rosser
public import LegendreConjecture.Erdos385Localization
public import LegendreConjecture.Erdos385PrimeFourier
import LegendreConjecture.Erdos385MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting endpoints with small reach in Erdős problem 385 -/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Filter Real Finset

/-- The local power bound, with a single constant for all margins and locations. -/
theorem uniformCount {α : ℝ} (ha : 4 / 5 < α) (ha' : α < 1) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ UniformCount α ((1 - α) / β) :=
  uniformCount_of_sieveSupply (sieveSupply_of_lower_linear_sieve rosserLowerLinearSieve)
    (divisorVariance_of_largeSieve fareyLargeSieve) ha ha'

/-- Uniformly in the starting point, the number of exceptions at a fixed margin
in an interval of length `Y` starting at or above `Y` is `O(Y^(4/5 + ε))`. -/
theorem interval_exception_bound (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y a : ℕ, Y ≤ a →
      ((intervalExceptions a Y h).card : ℝ) ≤ C * (Y : ℝ)^(4/5 + ε) := by
  obtain ⟨α, ha, ha'⟩ := exists_between (show (4 : ℝ)/5 < min 1 (4/5 + ε) from
    lt_min (by norm_num) (by linarith))
  obtain ⟨β, _, _, C, hC, hcount⟩ := uniformCount ha (lt_min_iff.mp ha').1
  refine ⟨C * ((h : ℝ) + 1)^((1-α)/β), by positivity, fun Y a haY => ?_⟩
  rcases Y.eq_zero_or_pos with rfl | hY
  · simp only [intervalExceptions, add_zero, Ico_self, filter_empty, card_empty, Nat.cast_zero]
    positivity
  exact (hcount h Y a haY).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hY) (lt_min_iff.mp ha').2.le) (by positivity))

/-- The separated set estimate turns any local upper bound at the covering scale
into a count over the full dyadic block. -/
private theorem count_in_clusters (hc : ClusterBudget) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 4 * h ≤ X.sqrt →
      ∀ B : ℝ, 0 ≤ B →
        (∀ m : ℕ, X ≤ m → ((intervalExceptions m (X.sqrt / 100 + 1) h).card : ℝ) ≤ B) →
        ((dyadicExceptions X h).card : ℝ) ≤ C * (1 + log X)^5 * B := by
  obtain ⟨C, hC, hsel⟩ := hc
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsel] with X hX h hh B hB hb
  obtain ⟨T, hT, hsep, hcov⟩ :=
    separated_cover (dyadicExceptions X h) (show 0 < X.sqrt / 100 + 1 by omega)
  refine (count_from_cover (fun _ hn => (mem_filter.mp hn).2) hcov (B := B)
    (fun m hm => hb m (mem_Icc.mp (mem_filter.mp (hT hm)).1).1)).trans ?_
  exact mul_le_mul_of_nonneg_right (hX h hh T hT hsep) hB

/-- A separated set bound at scale `√X/100` halves the local exponent.
The threshold here may depend on the fixed margin. -/
theorem dyadic_exception_bound_of_clusters (hcluster : ClusterBudget)
    (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((dyadicExceptions X h).card : ℝ) ≤ (X : ℝ)^(2/5 + ε) := by
  obtain ⟨C, hC, hc⟩ := count_in_clusters hcluster
  obtain ⟨A, hA, ha⟩ := interval_exception_bound h hε
  have hα : 0 < 4/5 + ε := by linarith
  have hgap : 1/2 * (4/5 + ε) < 2/5 + ε := by linarith
  filter_upwards [hc, eventually_ge_atTop ((4*h+1)^2),
    eventually_absorb_log hgap (mul_pos hC hA) 5] with X hsel hX hlog
  have hs := Nat.le_sqrt'.mpr hX
  let H := X.sqrt / 100 + 1
  have hH : H ≤ X.sqrt := by unfold H; omega
  have hr : (H : ℝ) ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (Nat.pow_le_pow_left hH 2).trans (Nat.sqrt_le' X))
  calc
    _ ≤ C * (1 + log X)^5 * (A * (Real.sqrt X)^(4/5 + ε)) := by
      refine hsel h (by omega) _ (by positivity) fun m hm => ?_
      exact (ha H m (hH.trans ((Nat.sqrt_le_self X).trans hm))).trans (by gcongr)
    _ = C * A * (1 + log X)^5 * (X : ℝ)^(1/2 * (4/5 + ε)) := by
      rw [Real.sqrt_eq_rpow, rpow_mul (Nat.cast_nonneg X)]
      ring
    _ ≤ _ := hlog

theorem ProductProfile.energy_of_rh (φ : ProductProfile) (rh : RiemannHypothesis) :
    φ.PrimeProductEnergyBound 3 := by
  refine φ.primeProductEnergyBound_of_fourier (by decide : 1 ≤ 2) ?_
    (φ.largePrimeMeanValueBound_of_dirichlet logDirichletMeanValue)
  unfold ProductProfile.SmallPrimeFourierBound
  simp only [pow_one]
  exact halfPrimeFourierBound_of_rh rh φ.small φ.small.contDiff φ.small_support
    (fun _ => φ.small.nonneg) (fun _ => φ.small.le_one)

/-- Supply the Fourier energy estimate from RH before choosing the exceptional set. -/
theorem primeProductEnergyBound_of_rh (rh : RiemannHypothesis) : PrimeProductEnergyBound := by
  refine primeProductEnergyBound_of_fourier ?_
    (largePrimeMeanValueBound_of_dirichlet logDirichletMeanValue)
  refine smallPrimeFourierBound_of_rh rh smallPrimeCutoff smallPrimeCutoff.contDiff ?_
    (fun _ => smallPrimeCutoff.nonneg) (fun _ => smallPrimeCutoff.le_one)
  intro x hx
  rw [smallPrimeCutoff.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  change -(1 / 20) < x - 13 / 20 ∧ x - 13 / 20 < 1 / 20 at hx
  constructor <;> linarith

/-- Under RH there are only polylogarithmically many separated exceptions,
uniformly up to the margin `⌊√X/4⌋`. -/
theorem clusterBudget_of_rh (rh : RiemannHypothesis) : ClusterBudget :=
  clusterBudget_of_primeProductEnergy (primeProductEnergyBound_of_rh rh)

/-- At the growing margin in `overshootDiverges_of_dyadic_exception_count`,
the RH bound still loses a factor of order `(1 + log X)^5` against the desired threshold. -/
theorem dyadic_growing_margin_bound_of_rh (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((dyadicExceptions X (X.sqrt / 4)).card : ℝ) ≤ C * (1 + log X)^5 * X.sqrt := by
  obtain ⟨C, hC, hc⟩ := count_in_clusters (clusterBudget_of_rh rh)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with X hsel hX
  have hs : 1 ≤ X.sqrt := Nat.le_sqrt'.mpr (by simpa using hX)
  refine hsel _ (by omega) _ (by positivity) fun m _ => Nat.cast_le.mpr ?_
  unfold intervalExceptions
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [Nat.card_Ico]
  omega

/-- For each fixed margin, under RH the dyadic count is eventually at most
`X^(2/5 + ε)`. This still allows infinitely many exceptional endpoints. -/
theorem dyadic_exception_bound_of_rh (rh : RiemannHypothesis) (h : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((dyadicExceptions X h).card : ℝ) ≤ (X : ℝ)^(2/5 + ε) :=
  dyadic_exception_bound_of_clusters (clusterBudget_of_rh rh) h hε

end LegendreConjecture.Erdos385
