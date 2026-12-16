module

public import LegendreConjecture.Erdos385
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Diagonal arithmetic tensor comparisons for Erdős 385

For a diagonal matrix with a shared index, the local functional at a prime is a
logarithm of a sum of powers of the local absolute values. See the matrix example
following Theorem 1.3 of *Simultaneous adelic comparison and arithmetic tensor
geometry* (OpenAI, December 2026).
https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265

Here the index is the offset in a finite window. We keep the valuation at a prime
only when that prime would prevent a strict overshoot. We compare summing over
the offset before and after combining the primes.
-/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Finset

/-- Prime orders that can disqualify a composite at offset `j`. -/
def blockingOrder (n h j p : ℕ) : ℕ :=
  if p ≤ j + h then (n - j).factorization p else 0

/-- Logarithmic loss for two sites at distance one and scale `s`. -/
noncomputable def diagonalLoss (n H h p : ℕ) (s : ℝ) : ℝ :=
  Real.log H - Real.log (∑ j ∈ Icc 1 H,
    Real.exp (-(s * blockingOrder n h j p * Real.log p)))

/-- Keep the offset fixed when multiplying the contributions of the primes. -/
noncomputable def jointWeight (n H h j : ℕ) : ℝ :=
  ∏ p ∈ (H + h).primesLE, ((p : ℝ)⁻¹) ^ (H * blockingOrder n h j p)

/-- Only composites can witness an overshoot. -/
def compositeOffsets (n H : ℕ) : Finset ℕ :=
  (Icc 1 H).filter fun j => 1 < n - j ∧ ¬(n - j).Prime

private theorem jointWeight_bounds {n H h j : ℕ} (hj : j ∈ Icc 1 H) (hm : 1 < n - j) :
    0 ≤ jointWeight n H h j ∧
    (j + h < (n - j).minFac → jointWeight n H h j = 1) ∧
    ((n - j).minFac ≤ j + h → jointWeight n H h j ≤ ((2 : ℝ)⁻¹)^H) := by
  let A := (H + h).primesLE
  let w := fun p : ℕ => ((p : ℝ)⁻¹) ^ (H * blockingOrder n h j p)
  have hw : ∀ p ∈ A, w p ≤ 1 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1)
  refine ⟨prod_nonneg fun _ _ => by positivity, ?_, ?_⟩
  · intro hmin
    apply prod_eq_one
    intro p hp
    have h0 : blockingOrder n h j p = 0 := by
      unfold blockingOrder
      split
      · by_contra hne
        have := Nat.minFac_le_of_dvd (Nat.mem_primesLE.mp hp).2.two_le
          (Nat.dvd_of_factorization_pos hne)
        omega
      · rfl
    simp [h0]
  · intro hmin
    let q := (n - j).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hmem : q ∈ A := Nat.mem_primesLE.mpr
      ⟨hmin.trans (Nat.add_le_add_right (mem_Icc.mp hj).2 _), hq⟩
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    have ho : 1 ≤ blockingOrder n h j q := by
      rw [blockingOrder, ite_eq_left hmin]
      exact (hq.dvd_iff_one_le_factorization (by omega)).mp (Nat.minFac_dvd _)
    change (∏ p ∈ A, w p) ≤ _
    rw [← mul_prod_erase A w hmem]
    refine (mul_le_of_le_one_right (by unfold w; positivity)
      (prod_le_one₀ (fun _ _ => by unfold w; positivity)
        (fun p hp => hw p (mem_of_mem_erase hp)))).trans ?_
    have hq1 : (1 : ℝ) ≤ q := by linarith
    exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq1)
      (Nat.le_mul_of_pos_right H ho)).trans
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hq2) H)

private theorem jointWeight_sum_le_of_blocked {n H h : ℕ}
    (hbad : ∀ j ∈ compositeOffsets n H, (n - j).minFac ≤ j + h) :
    (∑ j ∈ compositeOffsets n H, jointWeight n H h j) ≤ (H : ℝ) / 2^H := by
  have hcard : (compositeOffsets n H).card ≤ H :=
    (card_le_card (filter_subset _ _)).trans (by simp)
  calc
    _ ≤ ∑ _j ∈ compositeOffsets n H, ((2 : ℝ)⁻¹)^H := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hi, hm, _⟩ := mem_filter.mp hj
      exact (jointWeight_bounds hi hm).2.2 (hbad j hj)
    _ = ((compositeOffsets n H).card : ℝ) / 2^H := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

/-- A threshold of one detects a strict witness, with no asymptotic error.
The exponent `H` makes the combined weight of all blocked rows strictly less than one. -/
theorem jointWeight_criterion {n H h : ℕ} :
    1 ≤ ∑ j ∈ compositeOffsets n H, jointWeight n H h j ↔
      ∃ j ∈ compositeOffsets n H, j + h < (n - j).minFac := by
  constructor
  · intro hs
    by_contra! h
    have ht : (H : ℝ) < 2^H := by exact_mod_cast (Nat.lt_two_pow_self (n := H))
    exact ((jointWeight_sum_le_of_blocked h).trans_lt
      ((div_lt_one (by positivity)).mpr ht)).not_ge hs
  · rintro ⟨j, hj, hmin⟩
    obtain ⟨hi, hm, _⟩ := mem_filter.mp hj
    rw [← (jointWeight_bounds hi hm).2.1 hmin]
    exact single_le_sum (fun i hi' => (jointWeight_bounds (mem_filter.mp hi').1
      (mem_filter.mp hi').2.1).1) hj

/-- The full square-root window makes the criterion exact for the original maximum. -/
theorem gain_iff_jointWeight {n h : ℕ} :
    n + h < F n ↔
      1 ≤ ∑ j ∈ compositeOffsets n (n - 1).sqrt, jointWeight n (n - 1).sqrt h j := by
  rw [jointWeight_criterion]
  constructor
  · intro hg
    obtain ⟨m, hm, hmn, hc, hr, hs⟩ := window_of_gain hg
    have he : n - (n - m) = m := by omega
    have hle : m.minFac ≤ (n - 1).sqrt := Nat.le_sqrt'.mpr (by omega)
    exact ⟨n - m, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      by rw [he]; exact ⟨hm, hc⟩⟩, by rwa [he]⟩
  · rintro ⟨j, hj, hmin⟩
    obtain ⟨hi, hm, hc⟩ := mem_filter.mp hj
    have := (mem_Icc.mp hi).1
    exact lt_F_iff.mpr ⟨n - j, hm, by omega, hc, by omega⟩

/-- Logarithm of the diagonal entry formed by keeping only the blocking primes. -/
noncomputable def rowLog (n H h j : ℕ) : ℝ :=
  ∑ p ∈ (H + h).primesLE, (blockingOrder n h j p : ℝ) * Real.log p

/-- Logarithm of the Frobenius norm of the resulting diagonal matrix. -/
noncomputable def diagonalHeight (n H h : ℕ) : ℝ :=
  Real.log (∑ j ∈ Icc 1 H, Real.exp (2 * rowLog n H h j)) / 2

theorem jointWeight_eq_exp (n H h j : ℕ) :
    jointWeight n H h j = Real.exp (-(H : ℝ) * rowLog n H h j) := by
  unfold rowLog jointWeight
  rw [mul_sum, Real.exp_sum]
  refine prod_congr rfl fun p hp => ?_
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  rw [show -(H : ℝ) * (blockingOrder n h j p * Real.log p) =
    ↑(H * blockingOrder n h j p) * (-Real.log p) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_neg, Real.exp_log hp']

private theorem log_mean_exp_bound {H : ℕ} (hH : 0 < H) (f : ℕ → ℝ) :
    (∑ i ∈ Icc 1 H, f i) ≤
      H * (Real.log (∑ i ∈ Icc 1 H, Real.exp (f i)) - Real.log H) := by
  let S := Icc 1 H
  let A := ∑ i ∈ S, Real.exp (f i)
  have hp : 0 < A := sum_pos (fun _ _ => Real.exp_pos _) ⟨1, mem_Icc.mpr ⟨le_rfl, hH⟩⟩
  have hh : 0 < (H : ℝ) := by positivity
  have hs : S.card = H := by simp [S]
  let L := Real.log A - Real.log H
  have he : ∑ i ∈ S, Real.exp (f i - L) = (H : ℝ) := by
    simp only [Real.exp_sub, L, Real.exp_log hp, Real.exp_log hh,
      div_eq_mul_inv, ← sum_mul]
    change A * (A * (H : ℝ)⁻¹)⁻¹ = _
    field_simp
  have h := sum_le_sum (s := S) fun i _ => Real.add_one_le_exp (f i - L)
  rw [he, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, hs] at h
  change (∑ i ∈ S, f i) ≤ H * L
  linarith only [h]

/-- For diagonal tensors the simultaneous comparison has slack at least
`s log H / 2`. This follows from two arithmetic-geometric mean inequalities
and is independent of how the prime factors on different rows overlap. -/
theorem diagonalLoss_le_height (n H h : ℕ) (hH : 0 < H) (s : ℝ) (hs : 0 ≤ s) :
    (∑ p ∈ (H + h).primesLE, diagonalLoss n H h p s) + s * Real.log H / 2 ≤
      s * diagonalHeight n H h := by
  have hlocal : (H : ℝ) * (∑ p ∈ (H + h).primesLE, diagonalLoss n H h p s) ≤
      s * ∑ j ∈ Icc 1 H, rowLog n H h j := by
    unfold rowLog
    rw [sum_comm (s := Icc 1 H), mul_sum, mul_sum]
    apply sum_le_sum
    intro p _
    have hl := log_mean_exp_bound hH
      (fun j => -(s * blockingOrder n h j p * Real.log p))
    simp only [mul_assoc, sum_neg_distrib, ← mul_sum] at hl
    unfold diagonalLoss
    simp only [mul_assoc]
    linarith only [hl]
  have hg := log_mean_exp_bound hH (fun j => 2 * rowLog n H h j)
  rw [← mul_sum] at hg
  unfold diagonalHeight
  apply (mul_le_mul_iff_right₀ (show 0 < (H : ℝ) by positivity)).mp
  linarith only [hlocal, mul_le_mul_of_nonneg_left hg hs]

private theorem count_blocked_by_prime {n H h p : ℕ} (hn : H ≤ n) (hp : p.Prime) :
    ((Icc 1 H).filter fun j => blockingOrder n h j p ≠ 0).card ≤ (H + h) / p := by
  let S := (Icc 1 H).filter fun j => blockingOrder n h j p ≠ 0
  have hmem : ∀ j ∈ S, p ≤ j + h ∧ j ≤ H ∧ j + h ≡ n + h [MOD p] := by
    intro j hj
    obtain ⟨hi, hne⟩ := mem_filter.mp hj
    have hjH := (mem_Icc.mp hi).2
    have hle : p ≤ j + h := by
      by_contra hlt
      exact hne (ite_eq_right hlt)
    rw [blockingOrder, ite_eq_left hle] at hne
    exact ⟨hle, hjH, ((Nat.modEq_iff_dvd' (hjH.trans hn)).mpr
      (Nat.dvd_of_factorization_pos hne)).add_right h⟩
  suffices S.card ≤ (Icc 1 ((H + h) / p)).card by simpa using this
  apply card_le_card_of_injOn (fun j => (j + h)/p)
  · intro j hj
    obtain ⟨hle, hjH, _⟩ := hmem j hj
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp.pos).mpr (by simpa),
      Nat.div_le_div_right (Nat.add_le_add_right hjH _)⟩
  · intro i hi j hj he
    have hmod : (i + h) % p = (j + h) % p := (hmem i hi).2.2.trans (hmem j hj).2.2.symm
    change (i + h)/p = (j + h)/p at he
    have hi' := Nat.div_add_mod (i + h) p
    rw [he, hmod, Nat.div_add_mod] at hi'
    omega

/-- At each prime at most `⌊(H + h)/p⌋` offsets can carry a nonzero valuation.
Thus the sum of the losses grows at most logarithmically, uniformly in scale,
even when all the composite offsets are blocked. -/
theorem diagonalLoss_sum_bound {n H h : ℕ} (hn : H ≤ n) (hh : 2 * h ≤ H)
    (hH : 0 < H) (s : ℝ) :
    (∑ p ∈ (H + h).primesLE, diagonalLoss n H h p s) ≤ 2 * Real.log (H + h : ℕ) := by
  let f := fun k : ℕ => 2 * Real.log (k - 1 : ℕ)
  have hsub : (H + h).primesLE ⊆ Ico 2 (H + h + 1) := by
    intro p hp
    obtain ⟨hpH, hpr⟩ := Nat.mem_primesLE.mp hp
    exact mem_Ico.mpr ⟨hpr.two_le, by omega⟩
  calc
    _ ≤ ∑ p ∈ (H + h).primesLE, (f (p + 1) - f p) := by
      apply sum_le_sum
      intro p hp
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hp2 := hpr.two_le
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hp1 : 0 < (p : ℝ) - 1 := by linarith
      have hp0 : 0 < (p : ℝ) := by linarith
      have hpos : 0 < (H : ℝ) := by positivity
      let z := fun j => Real.exp (-(s * blockingOrder n h j p * Real.log p))
      let S := (Icc 1 H).filter fun j => blockingOrder n h j p ≠ 0
      have hc : (S.card : ℝ) * p ≤ H + (h : ℝ) := by
        exact_mod_cast (Nat.le_div_iff_mul_le hpr.pos).mp (count_blocked_by_prime (h := h) hn hpr)
      have hs : S ⊆ Icc 1 H := filter_subset _ _
      have hsc : S.card ≤ H := by simpa using card_le_card hs
      have hsave : (H : ℝ) - S.card ≤ ∑ i ∈ Icc 1 H, z i := by
        calc
          _ = ∑ _i ∈ Icc 1 H \ S, (1 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset hs,
              show (Icc 1 H).card = H by simp, Nat.cast_sub hsc]
          _ ≤ ∑ i ∈ Icc 1 H \ S, z i := by
            apply sum_le_sum
            intro i hi
            have ho : blockingOrder n h i p = 0 := by
              by_contra hne
              exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hne⟩)
            simp [z, ho]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => (Real.exp_pos _).le
      have hratio : (H : ℝ) * (((p : ℝ) - 1) / p)^2 ≤ (H : ℝ) - S.card := by
        have hh' : 2 * (h : ℝ) ≤ H := by exact_mod_cast hh
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right hc hp0.le,
          mul_le_mul_of_nonneg_right hh' hp0.le, mul_le_mul_of_nonneg_left hp' hpos.le]
      have ht := Real.log_le_log (by positivity) (hratio.trans hsave)
      rw [Real.log_mul hpos.ne' (by positivity), Real.log_pow,
        Real.log_div hp1.ne' hp0.ne', Nat.cast_ofNat] at ht
      change Real.log H - Real.log (∑ i ∈ Icc 1 H, z i) ≤ _
      simp only [f, Nat.add_sub_cancel, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      linarith only [ht]
    _ ≤ ∑ p ∈ Ico 2 (H + h + 1), (f (p + 1) - f p) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have h2 := (mem_Ico.mp hp).1
      simp only [f, Nat.add_sub_cancel]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log
        (by exact_mod_cast (show 0 < p - 1 by omega)) (Nat.cast_le.mpr (by omega))) (by norm_num))
    _ = _ := by
      rw [sum_Ico_sub f (by omega)]
      simp [f]

/-- Multiply the local averages. Each prime averages over the whole window,
including prime entries, so this is a comparison quantity and need not count witnesses. -/
noncomputable def separateWeight (n H h : ℕ) : ℝ :=
  Real.exp (-(∑ p ∈ (H + h).primesLE, diagonalLoss n H h p H))

theorem separateWeight_bounds {n H h : ℕ} (hn : H ≤ n) (hh : 2 * h ≤ H)
    (hH : 0 < H) :
    1 / ((H + h : ℕ) : ℝ)^2 ≤ separateWeight n H h ∧ separateWeight n H h ≤ 1 := by
  have hpos : (0 : ℝ) < ↑(H + h : ℕ) := by positivity
  unfold separateWeight
  constructor
  · have hs := Real.exp_le_exp.mpr (neg_le_neg (diagonalLoss_sum_bound hn hh hH H))
    rwa [← show Real.log (↑(H + h : ℕ) ^ 2 : ℝ) = 2 * Real.log (H + h : ℕ) by
      rw [Real.log_pow, Nat.cast_ofNat], Real.exp_neg, Real.exp_log (by positivity),
      ← one_div] at hs
  · apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    apply sum_nonneg
    intro p _
    unfold diagonalLoss
    have hl := Real.log_natCast_nonneg p
    apply sub_nonneg.mpr
    refine Real.log_le_log (sum_pos (fun _ _ => Real.exp_pos _)
      ⟨1, mem_Icc.mpr ⟨le_rfl, hH⟩⟩) ?_
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ =>
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans ?_
    simp

open Filter in
private theorem eventually_separated {r : ℝ} (hr : 1 / 2 < r) (h : ℕ) :
    ∀ᶠ n : ℕ in atTop, let H := (n - 1).sqrt
      (H : ℝ) / 2^H < r^H * separateWeight n H h := by
  have hr0 : 0 < r := by linarith
  have hu : 1 / (2 * r) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one 3 (by positivity) hu
  have ht : Tendsto (fun n : ℕ => (n - 1).sqrt) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (k^2 + 1)] with n hn
    exact Nat.le_sqrt'.mpr (by omega)
  filter_upwards [ht.eventually (hlim.eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))),
    ht.eventually (eventually_ge_atTop (2 * h + 1))] with n hsmall hsize
  let H := (n - 1).sqrt
  change (H : ℝ)^3 * (1 / (2 * r))^H < 1 / 4 at hsmall
  change 2 * h + 1 ≤ H at hsize
  have hH : 0 < H := by omega
  have hn : H ≤ n := (Nat.sqrt_le_self _).trans (Nat.sub_le _ _)
  have hH' : (0 : ℝ) < H := by positivity
  have hsub : ((H + h : ℕ) : ℝ) ≤ 2 * H := by exact_mod_cast (show H + h ≤ 2 * H by omega)
  have haux : (H : ℝ) / 2^H < r^H * (1 / (2 * H : ℝ)^2) := by
    rw [div_pow, one_pow, mul_pow] at hsmall
    field_simp at hsmall ⊢
    linarith only [hsmall]
  refine haux.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) hsub 2)).trans
    (separateWeight_bounds hn (by omega) hH).1

/-- For every endpoint the first four rows already give the base `1/2` at
margin zero. If the predecessor is prime, exactly one factor of two survives in
the blocking part of row two or row four. -/
theorem jointWeight_lower_zero {n H : ℕ} (hn : 8 ≤ n) (hH : 4 ≤ H) :
    (1 / 2 : ℝ)^H ≤ ∑ j ∈ compositeOffsets n H, jointWeight n H 0 j := by
  by_cases hpred : (n - 1).Prime
  · have heven : 2 ∣ n := by
      have := hpred.eq_two_or_odd.resolve_left (by omega)
      omega
    have h3 : ¬3 ∣ n - 1 := fun hd => Nat.not_prime_of_dvd_of_lt hd (by omega)
      (by omega) hpred
    let j := if 4 ∣ n then 2 else 4
    have hj : j = 2 ∨ j = 4 := by unfold j; split <;> simp
    have hd : 2 ∣ n - j := by omega
    have h4 : ¬2^2 ∣ n - j := by
      change ¬4 ∣ n - j
      unfold j
      split <;> omega
    have hm : 1 < n - j := by omega
    have hmem : j ∈ compositeOffsets n H := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hm, Nat.not_prime_of_dvd_of_lt hd le_rfl (by omega)⟩
    have hval : blockingOrder n 0 j 2 = 1 := by
      rw [blockingOrder, ite_eq_left (by omega : 2 ≤ j + 0)]
      have hlo := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : n - j ≠ 0)).mp hd
      have hhi := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n - j ≠ 0)).mpr h4
      omega
    have hw : jointWeight n H 0 j = (1 / 2 : ℝ)^H := by
      unfold jointWeight
      rw [prod_eq_single_of_mem 2 (Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩)]
      · simp [hval, one_div]
      · intro p hp hne
        have hpr := (Nat.mem_primesLE.mp hp).2
        have hb : blockingOrder n 0 j p = 0 := by
          unfold blockingOrder
          split
          · by_contra h'
            have hdp := Nat.dvd_of_factorization_pos h'
            have ho := hpr.eq_two_or_odd.resolve_left hne
            have : p = 3 := by have := hpr.two_le; omega
            subst p
            omega
          · rfl
        simp [hb]
    rw [← hw]
    exact single_le_sum (fun _ hi => (jointWeight_bounds (mem_filter.mp hi).1
      (mem_filter.mp hi).2.1).1) hmem
  · have hmin := (Nat.minFac_prime (by omega : n - 1 ≠ 1)).two_le
    exact (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := H)).trans
      (jointWeight_criterion.mpr ⟨1, mem_filter.mpr
        ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, hpred⟩, hmin⟩)

open Filter in
theorem eventually_gain_iff_relativeWeight (h : ℕ) :
    (∀ᶠ n : ℕ in atTop, n + h < F n) ↔ ∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧
      ∀ᶠ n : ℕ in atTop, let H := (n - 1).sqrt
        r^H * separateWeight n H h ≤ ∑ j ∈ compositeOffsets n H, jointWeight n H h j := by
  constructor
  · intro hgain
    refine ⟨3 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [hgain, eventually_ge_atTop ((2 * h + 1)^2 + 1)] with n hg hn
    let H := (n - 1).sqrt
    have hsize : 2 * h + 1 ≤ H := Nat.le_sqrt'.mpr (by omega)
    have hHn : H ≤ n := (Nat.sqrt_le_self _).trans (Nat.sub_le _ _)
    refine le_trans ?_ (gain_iff_jointWeight.mp hg)
    refine (mul_le_of_le_one_left (Real.exp_pos _).le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    exact (separateWeight_bounds hHn (by omega) (by omega)).2
  · intro hcomp
    obtain ⟨r, hr, _, hl⟩ := hcomp
    filter_upwards [hl, eventually_separated hr h] with n hlow hsep
    rw [gain_iff_jointWeight, jointWeight_criterion]
    by_contra! hbad
    exact (hsep.trans_le hlow).not_ge (jointWeight_sum_le_of_blocked hbad)

open Filter in
/-- Any fixed improvement in the exponential base beyond `1/2` at margin zero
would settle the first assertion. -/
theorem eventuallyPositive_iff_relativeWeight :
    EventuallyPositive ↔ ∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧
      ∀ᶠ n : ℕ in atTop, let H := (n - 1).sqrt
        r^H * separateWeight n H 0 ≤ ∑ j ∈ compositeOffsets n H, jointWeight n H 0 j := by
  simpa only [EventuallyPositive, Nat.add_zero] using eventually_gain_iff_relativeWeight 0

open Filter in
/-- At each fixed margin the same comparison is enough for divergence.
Proving the right side remains open. -/
theorem overshootDiverges_iff_relativeWeight :
    OvershootDiverges ↔ ∀ h : ℕ, ∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧
      ∀ᶠ n : ℕ in atTop, let H := (n - 1).sqrt
        r^H * separateWeight n H h ≤ ∑ j ∈ compositeOffsets n H, jointWeight n H h j := by
  rw [overshootDiverges_iff]
  exact forall_congr' eventually_gain_iff_relativeWeight

private theorem order_eq_of_congruence {p K x t : ℕ} (hp : p.Prime)
    (hx : 0 < x) (ht : 0 < t) (hlt : t < p ^ K)
    (he : p ^ K ∣ x + t ∨ x ≡ t [MOD p ^ K]) :
    x.factorization p = t.factorization p := by
  have hiff : ∀ e ≤ K, e ≤ x.factorization p ↔ e ≤ t.factorization p := by
    intro e heK
    rw [← hp.pow_dvd_iff_le_factorization hx.ne', ← hp.pow_dvd_iff_le_factorization ht.ne']
    have hd := pow_dvd_pow p heK
    rcases he with h | h
    · have := hd.trans h
      exact ⟨fun h' => (Nat.dvd_add_iff_right h').mpr this,
        fun h' => (Nat.dvd_add_iff_left h').mpr this⟩
    · exact h.dvd_iff hd
  have hk : t.factorization p < K := by
    by_contra! h
    exact hlt.not_ge (Nat.le_of_dvd ht ((hp.pow_dvd_iff_le_factorization ht.ne').mpr h))
  have hxk : x.factorization p < K := lt_of_not_ge fun h => hk.not_ge ((hiff K le_rfl).mp h)
  exact le_antisymm ((hiff _ hxk.le).mp le_rfl) ((hiff _ hk.le).mpr le_rfl)

/-- Switch exactly the prime divisors of `h+1` to the reflected order of the offsets.
The modulus at each prime exceeds every shifted distance. -/
private theorem exists_switch (H h Z : ℕ) :
    ∃ d : ℕ, H + h + 1 < d ∧ ∀ p ∈ Z.primesLE,
      d ≡ (if p ∣ h + 1 then H + 2 * h + 1 else 0) [MOD p ^ (Z + 1)] := by
  let f := fun p : ℕ => if p ∣ h + 1 then H + 2 * h + 1 else 0
  let m := fun p : ℕ => p ^ (Z + 1)
  have hm : ∀ p ∈ Z.primesLE, 0 < m p := fun _ hp =>
    pow_pos (Nat.mem_primesLE.mp hp).2.pos _
  obtain ⟨d, hd⟩ := Nat.chineseRemainderOfFinset f m Z.primesLE
    (fun p hp => (hm p hp).ne') (by
      intro p hp q hq hne
      exact ((Nat.coprime_primes (Nat.mem_primesLE.mp hp).2
        (Nat.mem_primesLE.mp hq).2).mpr hne).pow _ _)
  let B := ∏ p ∈ Z.primesLE, m p
  have hB : 0 < B := prod_pos hm
  refine ⟨d + (H + h + 2) * B, ?_, fun p hp => ?_⟩
  · have := Nat.le_mul_of_pos_right (H + h + 2) hB
    omega
  · have hdiv : m p ∣ (H + h + 2) * B := dvd_mul_of_dvd_right (dvd_prod_of_mem m hp) _
    exact (Nat.add_modEq_left_iff.mpr hdiv).trans (hd p hp)

/-- Two windows made entirely of composites, with the same local prime orders up to
permutations that can depend on the prime. The first is blocked at every offset.
In the second even the immediate predecessor has no prime factor up to `Z`. -/
theorem switched_windows {H h Z : ℕ} (hH : 0 < H) (hh : 0 < h) (hhH : h + 1 ∣ H)
    (hZ : H + h ≤ Z) (N : ℕ) :
    ∃ a b : ℕ, N < a ∧ a < b ∧ H < a ∧
      compositeOffsets a H = Icc 1 H ∧ compositeOffsets b H = Icc 1 H ∧
      (∀ j ∈ Icc 1 H, (a - j).minFac ≤ j + h) ∧ Z < (b - 1).minFac ∧
      ∀ p ∈ Z.primesLE, ∀ j ∈ Icc 1 H,
        (b - j).factorization p =
          (a - (if p ∣ h + 1 then H + 1 - j else j)).factorization p := by
  obtain ⟨d, hd, hsw⟩ := exists_switch H h Z
  let K := Z + 1
  let B := Z ^ K + N + 2 * d + 4
  let L := B.factorial
  have hL : B < L := Nat.lt_factorial_self (by unfold B; omega)
  have hdL : N + 2 * d < L := by unfold B at hL; omega
  let a := L - h
  let b := a + d
  have ha : a + h = L := by unfold a; omega
  have hb : b = a + d := rfl
  have hI : ∀ j ∈ Icc 1 H, 1 ≤ j ∧ j ≤ H := fun _ hj => mem_Icc.mp hj
  have hdiv : ∀ j ∈ Icc 1 H, j + h ∣ a - j := by
    intro j hj
    obtain ⟨_, _⟩ := hI j hj
    have := Nat.dvd_factorial (show 0 < j + h by omega) (show j + h ≤ B by unfold B; omega)
    rw [show a - j = B.factorial - (j + h) by change a - j = L - (j + h); omega]
    exact Nat.dvd_sub this (dvd_refl _)
  have hcom : compositeOffsets b H = Icc 1 H := by
    apply filter_eq_self.mpr
    intro j hj
    obtain ⟨_, _⟩ := hI j hj
    have hdm : d - (j + h) ∣ b - j := by
      have hdl : d - (j + h) ∣ L :=
        Nat.dvd_factorial (by omega) (by unfold B; omega)
      rw [show b - j = L + (d - (j + h)) by omega]
      exact Nat.dvd_add hdl (dvd_refl _)
    exact ⟨by omega, Nat.not_prime_of_dvd_of_lt hdm (by omega) (by omega)⟩
  have hbase : ∀ p ∈ Z.primesLE, ∀ j ∈ Icc 1 H,
      (a - j).factorization p = (j + h).factorization p := by
    intro p hp j hj
    obtain ⟨hpz, hpr⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨_, _⟩ := hI j hj
    have hpl : p ^ K ∣ L := Nat.dvd_factorial (pow_pos hpr.pos _)
      ((Nat.pow_le_pow_left hpz K).trans (by unfold B; omega))
    have hlim := (Nat.lt_two_pow_self (n := K)).trans_le (Nat.pow_le_pow_left hpr.two_le K)
    exact order_eq_of_congruence (K := K) hpr (by omega) (by omega)
      (by unfold K at *; omega) (.inl (by rw [show a - j + (j + h) = L by omega]; exact hpl))
  have hpair : ∀ p ∈ Z.primesLE, ∀ j ∈ Icc 1 H, (b - j).factorization p =
      (a - (if p ∣ h + 1 then H + 1 - j else j)).factorization p := by
    intro p hp j hj
    obtain ⟨hpz, hpr⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨_, _⟩ := hI j hj
    have hpl : p ^ K ∣ L := Nat.dvd_factorial (pow_pos hpr.pos _)
      ((Nat.pow_le_pow_left hpz K).trans (by unfold B; omega))
    have hlim := (Nat.lt_two_pow_self (n := K)).trans_le (Nat.pow_le_pow_left hpr.two_le K)
    have hu : Z < p ^ K := by unfold K at *; omega
    have hmod := (Nat.modEq_zero_iff_dvd.mpr hpl).add (hsw p hp)
    rw [Nat.zero_add, show L + d = b + h by omega] at hmod
    split <;> rename_i htest
    · have hr : H + 1 - j ∈ Icc 1 H := mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hbase p hp _ hr]
      rw [ite_eq_left htest] at hmod
      apply order_eq_of_congruence (K := K) hpr (by omega) (by omega) (by omega)
      right
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (j + h))
      rwa [show b - j + (j + h) = b + h by omega,
        show H + 1 - j + h + (j + h) = H + 2 * h + 1 by omega]
    · rw [hbase p hp _ hj]
      rw [ite_eq_right htest] at hmod
      apply order_eq_of_congruence (K := K) hpr (by omega) (by omega) (by omega)
      left
      rw [show b - j + (j + h) = b + h by omega]
      exact Nat.modEq_zero_iff_dvd.mp hmod
  refine ⟨a, b, by omega, by omega, by omega, ?_, hcom, ?_, ?_, hpair⟩
  · apply filter_eq_self.mpr
    intro j hj
    obtain ⟨_, _⟩ := hI j hj
    exact ⟨by omega, Nat.not_prime_of_dvd_of_lt (hdiv j hj) (by omega) (by omega)⟩
  · intro j hj
    exact Nat.minFac_le_of_dvd (by have := hI j hj; omega) (hdiv j hj)
  · by_contra! hle
    let p := (b - 1).minFac
    have hpr : p.Prime := Nat.minFac_prime (by omega)
    have hp : p ∈ Z.primesLE := Nat.mem_primesLE.mpr ⟨hle, hpr⟩
    have hval := (hpr.dvd_iff_one_le_factorization (by omega : b - 1 ≠ 0)).mp
      (Nat.minFac_dvd (b - 1))
    rw [hpair p hp 1 (mem_Icc.mpr ⟨le_rfl, hH⟩)] at hval
    by_cases hdv : p ∣ h + 1
    · simp only [hdv, ↓reduceIte, Nat.add_sub_cancel] at hval
      rw [hbase p hp H (mem_Icc.mpr ⟨hH, le_rfl⟩)] at hval
      have ht := (hpr.dvd_iff_one_le_factorization (by omega : H + h ≠ 0)).mpr hval
      have hh' := (Nat.dvd_add_iff_right (hdv.trans hhH)).mpr ht
      exact hpr.not_dvd_one ((Nat.dvd_add_iff_right hh').mpr hdv)
    · simp only [hdv, ↓reduceIte] at hval
      rw [hbase p hp 1 (mem_Icc.mpr ⟨le_rfl, hH⟩), Nat.add_comm] at hval
      exact hdv ((hpr.dvd_iff_one_le_factorization (by omega : h + 1 ≠ 0)).mpr hval)

/-- Equal local diagonal losses at every prime and every positive scale are
compatible with opposite answers for the joint test on an entire composite window. -/
theorem diagonalLoss_collision {H h : ℕ} (hH : 0 < H) (hh : 0 < h)
    (hhH : h + 1 ∣ H) (N : ℕ) :
    ∃ a b : ℕ, N < a ∧ a < b ∧
      compositeOffsets a H = Icc 1 H ∧ compositeOffsets b H = Icc 1 H ∧
      (∀ p : ℕ, p.Prime → ∀ s : ℝ, 0 < s → diagonalLoss a H h p s = diagonalLoss b H h p s) ∧
      (∑ j ∈ compositeOffsets a H, jointWeight a H h j) < 1 ∧
      1 ≤ ∑ j ∈ compositeOffsets b H, jointWeight b H h j := by
  obtain ⟨a, b, ha, hab, _, hca, hcb, hstop, hgain, hval⟩ :=
    switched_windows hH hh hhH (le_refl (H + h)) N
  refine ⟨a, b, ha, hab, hca, hcb, ?_, ?_, ?_⟩
  · intro p hp s _
    unfold diagonalLoss
    congr 2
    by_cases hbound : p ≤ H + h
    · have hmatch := hval p (Nat.mem_primesLE.mpr ⟨hbound, hp⟩)
      symm
      by_cases hdv : p ∣ h + 1
      · have hmem : ∀ i ∈ Icc 1 H, H + 1 - i ∈ Icc 1 H := by
          intro i hi
          rw [mem_Icc] at hi ⊢
          omega
        have hinv : ∀ i ∈ Icc 1 H, H + 1 - (H + 1 - i) = i :=
          fun _ hi => by rw [mem_Icc] at hi; omega
        refine sum_nbij' (H + 1 - ·) (H + 1 - ·) hmem hmem hinv hinv ?_
        intro i hi
        have hi' := mem_Icc.mp hi
        have hp' := Nat.le_of_dvd (by omega : 0 < h + 1) hdv
        simp only [blockingOrder, ite_eq_left (show p ≤ i + h by omega),
          ite_eq_left (show p ≤ H + 1 - i + h by omega), hmatch i hi, ite_eq_left hdv]
      · refine sum_congr rfl fun i hi => ?_
        simp only [blockingOrder, hmatch i hi, ite_eq_right hdv]
    · refine sum_congr rfl fun i hi => ?_
      have := (mem_Icc.mp hi).2
      simp only [blockingOrder, ite_eq_right (show ¬p ≤ i + h by omega)]
  · rw [← not_le, jointWeight_criterion, hca]
    exact fun ⟨j, hj, hr⟩ => (hstop j hj).not_gt hr
  · rw [jointWeight_criterion, hcb]
    exact ⟨1, mem_Icc.mpr ⟨le_rfl, hH⟩, by omega⟩

private theorem prime_predecessor_of_multiple {M : ℕ} (hM : 0 < M) (N : ℕ) :
    ∃ a > N, M ∣ a ∧ (a - 1).Prime := by
  have heq : M - 1 + 1 = M := by omega
  have hc : (M - 1).Coprime M := by
    have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (M - 1))
    rwa [heq] at h
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq N hM.ne' hc
  have hh := hmod.add_right 1
  rw [heq] at hh
  exact ⟨p + 1, by omega, Nat.modEq_zero_iff_dvd.mp
    (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl M))), by simpa using hp⟩

/-- Even with all labels fixed, looking at a fixed finite list of primes cannot
distinguish a prime predecessor from a composite with no small factors.
The distance `d` between endpoints is independent of how far out we search.
This includes margin zero. -/
theorem labelled_windows {H h Z : ℕ} (hH : 0 < H) (hZ : H + h ≤ Z) :
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∃ a > N, H < a ∧ (a - 1).Prime ∧
      compositeOffsets (a + d) H = Icc 1 H ∧ Z < (a + d - 1).minFac ∧
      (∀ p ∈ Z.primesLE, ∀ j ∈ Icc 1 H,
        (a - j).factorization p = (a + d - j).factorization p) ∧
      (∑ j ∈ compositeOffsets a H, jointWeight a H h j) < 1 ∧
      1 ≤ ∑ j ∈ compositeOffsets (a + d) H, jointWeight (a + d) H h j := by
  let K := Z + 1
  let d := (Z + 3).factorial ^ K
  have hf := Nat.lt_factorial_self (show 3 ≤ Z + 3 by omega)
  have hd : Z + 3 < d := hf.trans_le (Nat.le_self_pow (by unfold K; omega) _)
  have hpow : ∀ p ∈ Z.primesLE, p ^ K ∣ d := fun p hp =>
    pow_dvd_pow_of_dvd (Nat.dvd_factorial (Nat.mem_primesLE.mp hp).2.pos
      ((Nat.mem_primesLE.mp hp).1.trans (by omega))) K
  refine ⟨d, by omega, ?_⟩
  intro N
  obtain ⟨a, ha, hdvd, hp⟩ := prime_predecessor_of_multiple
    (show 0 < d * (d - 1) by exact Nat.mul_pos (by omega) (by omega)) (N + 2 * d)
  have hda := (dvd_mul_right d (d - 1)).trans hdvd
  have hb : d ∣ a + d := Nat.dvd_add hda (dvd_refl _)
  have hval : ∀ x : ℕ, H < x → d ∣ x → ∀ p ∈ Z.primesLE, ∀ j ∈ Icc 1 H,
      (x - j).factorization p = j.factorization p := by
    intro x hx hx' p hmem j hj
    obtain ⟨hj₁, hjH⟩ := mem_Icc.mp hj
    have hpr := (Nat.mem_primesLE.mp hmem).2
    have hlim := (Nat.lt_two_pow_self (n := K)).trans_le (Nat.pow_le_pow_left hpr.two_le K)
    refine order_eq_of_congruence (K := K) hpr (by omega) hj₁
      (by unfold K at *; omega) (.inl ?_)
    rw [Nat.sub_add_cancel (hjH.trans hx.le)]
    exact (hpow p hmem).trans hx'
  have hjd : ∀ j ∈ Icc 1 H, j ∣ d := by
    intro j hj
    obtain ⟨hj₁, hjH⟩ := mem_Icc.mp hj
    exact (Nat.dvd_factorial hj₁ (by omega : j ≤ Z + 3)).trans
      (dvd_pow_self _ (by unfold K; omega))
  have hc : compositeOffsets (a + d) H = Icc 1 H := by
    apply filter_eq_self.mpr
    intro j hj
    obtain ⟨hj₁, hjH⟩ := mem_Icc.mp hj
    refine ⟨by omega, ?_⟩
    by_cases h : j = 1
    · subst j
      have hd₁ : d - 1 ∣ a := (dvd_mul_left (d - 1) d).trans hdvd
      rw [show a + d - 1 = a + (d - 1) by omega]
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_add hd₁ (dvd_refl _)) (by omega) (by omega)
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_sub ((hjd j hj).trans hb) (dvd_refl _))
      (by omega) (by omega)
  have hmin : Z < (a + d - 1).minFac := by
    by_contra! hle
    let p := (a + d - 1).minFac
    have hpr : p.Prime := Nat.minFac_prime (by omega)
    have hpz : p ∈ Z.primesLE := Nat.mem_primesLE.mpr ⟨hle, hpr⟩
    have hdp : p ∣ a + d := (dvd_pow_self p (by unfold K; omega)).trans ((hpow p hpz).trans hb)
    have hs := Nat.dvd_sub hdp (Nat.minFac_dvd (a + d - 1))
    rw [show a + d - (a + d - 1) = 1 by omega] at hs
    exact hpr.not_dvd_one hs
  refine ⟨a, by omega, by omega, hp, hc, hmin, fun p hmem j hj =>
    (hval a (by omega) hda p hmem j hj).trans
      (hval (a + d) (by omega) hb p hmem j hj).symm, ?_, ?_⟩
  · rw [← not_le, jointWeight_criterion]
    rintro ⟨j, hj, hg⟩
    obtain ⟨hi, _, hnp⟩ := mem_filter.mp hj
    have h₁ : 1 < j := by
      have := (mem_Icc.mp hi).1
      by_contra! he
      exact hnp (by rwa [show j = 1 by omega])
    have := Nat.minFac_le_of_dvd h₁ (Nat.dvd_sub ((hjd j hi).trans hda) (dvd_refl j))
    omega
  · rw [jointWeight_criterion, hc]
    exact ⟨1, mem_Icc.mpr ⟨le_rfl, hH⟩, by omega⟩

end LegendreConjecture.Erdos385
