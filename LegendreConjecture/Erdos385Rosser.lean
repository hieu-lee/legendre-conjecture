module

public import LegendreConjecture.Erdos385Weights
import IwaniecLinearSieve.LinearSieve.TheoremFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The dimension-one lower sieve for the Erdős 385 weights

At fixed `2 < s < 3`, Iwaniec's Theorem 4 bounds the deficit from the Mertens product.
Lemma 5 gives a strictly positive gap between the leading coefficients. The error after
multiplication by `log z` tends to zero uniformly in the recursion depth.
-/

namespace LegendreConjecture.Erdos385

open IwaniecLinearSieve Finset Real Filter
open scoped ArithmeticFunction.Moebius Topology

private theorem rosser_mass {s : ℝ} (hs : 2 < s) (hs' : s < 3) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ z : ℝ in atTop, a ≤ rosserMain true (z ^ s) z * log z := by
  obtain ⟨c, hc, E, hE⟩ := R_asymp
  obtain ⟨C, hC, h4⟩ := theorem4 hc hE
  have hs₁ : 1 < s := by linarith
  have hs₀ : 0 < s := by linarith
  have hls := Real.log_pos hs₁
  let M := c * (1 - fSieve s / s)
  have hM : 0 < M := by
    have h := Real.log_pos (show 1 < s - 1 by linarith)
    exact mul_pos hc (lt_of_lt_of_le (by positivity)
      (one_sub_fSieve_div_ge s ⟨hs.le, by linarith⟩))
  let D := (1 + s^2 * log s^5) ^ (5 * s)
  have hD : 0 < D := by unfold D; positivity
  let B := c * (C * 1 * D * 2) / s^2
  have he : Tendsto (fun z => E * pntE z) atTop (𝓝 0) := by
    simpa using tendsto_pntE.const_mul E
  refine ⟨M / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (B / (M / 4))),
    (tendsto_xi.comp (tendsto_rpow_atTop hs₀)).eventually (eventually_ge_atTop s),
    he.eventually (gt_mem_nhds (show 0 < M / 4 by positivity))] with z hz hl hb hxi he'
  have hz₁ : 1 < z := by linarith
  have hz₀ : 0 < z := by linarith
  have hl₀ : 0 < log z := by linarith
  have hδ : delta s (z ^ s) ≤ D := by
    have hly : 1 ≤ log (z ^ s) := by rw [Real.log_rpow hz₀]; nlinarith
    unfold delta D
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact add_le_add_right (div_le_self (by positivity) (one_le_pow₀ hly)) _
  let r := #(primesLT z) + 1
  have hr : (r : ℝ) / (r + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have h := h4 r true (z^s) s (Real.one_lt_rpow hz₁ hs₀) hs.le hxi
  rw [← Real.rpow_mul hz₀.le, mul_one_div_cancel hs₀.ne', Real.rpow_one,
    (fail_eq_of_card_lt (z := z) (r := r) (Nat.lt_succ_self _) (z ^ s)).1,
    mainMaj_true, Real.log_rpow hz₀] at h
  have herr := errMaj_pos true s
  have hd := delta_pos hs₁.le (z ^ s)
  have hbound : (R z - rosserMain true (z ^ s) z) * log z ≤ c * (fSieve s / s) + M / 4 := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right h hl₀.le
      _ ≤ c * (fSieve s / (s * log z) + C * 1 * D * 2 / (s * log z)^2) * log z := by
        gcongr
        exact errMaj_le_two true s
      _ = c * (fSieve s / s) + B / log z := by unfold B; field_simp
      _ ≤ _ := add_le_add_right ((div_le_iff₀ hl₀).mpr (by
        rw [div_le_iff₀ (by positivity)] at hb
        linarith only [hb])) _
  have hprod := (abs_le.mp (hE z hz)).1
  dsimp only [M] at *
  linarith only [hprod, hbound, he']

private theorem rosser_support {H : ℕ} (hH : 1 ≤ H) {y : ℝ} (hy : ((4 * H : ℕ) : ℝ) ≤ y) :
    rosserSet true y (↑(4 * H : ℕ)) ⊆ lowerDivisors H ⌊y⌋₊ := by
  intro d hd
  have hp : primorialLT (↑(4 * H : ℕ)) = primorial (4 * H - 1) := by
    rw [primorialLT, primesLT, Nat.ceil_natCast, primorial_eq_prod_primesLE,
      Nat.primesLE, Nat.sub_add_cancel (by omega)]
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pos_of_mem_rosserSet hd, Nat.le_floor ?_⟩,
    hp ▸ dvd_primorialLT_of_mem_rosserSet hd⟩
  by_cases hω : 2 ≤ #d.primeFactors
  · exact (lt_of_mem_rosserSet hd hω).le
  have hle : d ≤ (4 * H) ^ #d.primeFactors := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree (squarefree_of_mem_rosserSet hd)]
    exact prod_le_pow_card _ _ _ fun _ hq =>
      (Nat.cast_lt.mp (lt_of_mem_primesLT (primeFactors_subset_of_mem_rosserSet hd hq))).le
  have hd' : d ≤ 4 * H := hle.trans (by
    simpa using Nat.pow_le_pow_right (show 0 < 4 * H by omega) (show #d.primeFactors ≤ 1 by omega))
  exact (Nat.cast_le.mpr hd').trans hy

/-- Rosser's lower weights at level `⌊(4H)^s⌋`, extended by zero to all allowed divisors. -/
public theorem rosserLowerLinearSieve : RosserLowerLinearSieve := by
  intro s hs hs'
  obtain ⟨a, ha, hmass⟩ := rosser_mass hs hs'
  have ht : Tendsto (fun H : ℕ => ((4 * H : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun H => Nat.cast_le.mpr (show H ≤ 4 * H by omega))
      tendsto_natCast_atTop_atTop
  refine ⟨a / 2, by positivity, ?_⟩
  filter_upwards [ht.eventually hmass, eventually_ge_atTop 4] with H hm hH
  let z : ℝ := ↑(4 * H : ℕ)
  let y := z ^ s
  let S := rosserSet true y z
  let w : ℕ → ℝ := fun d => if d ∈ S then (μ d : ℝ) else 0
  have hz : z = 4 * (H : ℝ) := by unfold z; push_cast; rfl
  have hH' : (4 : ℝ) ≤ H := by exact_mod_cast hH
  have hz₁ : 1 < z := by rw [hz]; linarith
  have hy : z ≤ y := Real.self_le_rpow_of_one_le hz₁.le (by linarith)
  have hsupp : S ⊆ lowerDivisors H ⌊y⌋₊ := rosser_support (by omega) hy
  refine ⟨⌊y⌋₊, w, Nat.le_floor (by push_cast; exact hz₁.le.trans hy),
    (Nat.floor_le (zero_le_one.trans (hz₁.le.trans hy))).trans_eq (by unfold y; rw [hz]),
    ?_, ?_, ?_⟩
  · intro d _
    unfold w
    split
    · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    · simp
  · have hsum : (∑ d ∈ lowerDivisors H ⌊y⌋₊, w d / (d : ℝ)) = rosserMain true y z := by
      rw [← sum_subset hsupp (fun d _ hd => by simp [w, hd])]
      exact sum_congr rfl fun d hd => by simp [w, S, hd]
    rw [hsum]
    change a ≤ rosserMain true y z * log z at hm
    have hl := Real.log_pos hz₁
    have hlog : log z ≤ 2 * log H := by
      rw [hz, Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_le_log (by norm_num) hH']
    have hpos : 0 < rosserMain true y z := pos_of_mul_pos_left (ha.trans_le hm) hl.le
    rw [div_le_iff₀ (Real.log_pos (by linarith : (1 : ℝ) < H))]
    linarith [mul_le_mul_of_nonneg_left hlog hpos.le]
  · intro m _
    have hcop : (∀ p ∈ primesLT z, ¬p ∣ m) ↔ m.Coprime (primorial (4 * H - 1)) := by
      rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
      push Not
      constructor
      · rintro ⟨p, hp, hpm⟩
        have hlt : p < 4 * H := Nat.cast_lt.mp (lt_of_mem_primesLT hp)
        have hpr := prime_of_mem_primesLT hp
        exact ⟨p, hpr, hpm, hpr.dvd_primorial_iff.mpr (by omega)⟩
      · rintro ⟨p, hp, hpm, hpd⟩
        have := hp.dvd_primorial_iff.mp hpd
        exact ⟨p, mem_primesLT.mpr ⟨hp, Nat.cast_lt.mpr (by omega)⟩, hpm⟩
    have h := sum_moebius_rosserSet_true_le y z m
    simp only [hcop, sum_filter] at h
    rw [← sum_subset hsupp (fun d _ hd => by simp [w, hd])]
    refine le_trans (sum_le_sum (g := fun d => if d ∣ m then (μ d : ℝ) else 0)
      (fun d hd => by simp [w, hd])) ?_
    exact_mod_cast h

end LegendreConjecture.Erdos385
