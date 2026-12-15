module

public import LegendreConjecture.Erdos385
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # Lower sieve weights for Erdős problem 385 -/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Filter Finset

/-- Primes in the band `(4H, 8H]`. -/
def primeBand (H : ℕ) : Finset ℕ :=
  (8 * H).primesLE \ (4 * H).primesLE

theorem mem_primeBand {H p : ℕ} : p ∈ primeBand H ↔ (4 * H < p ∧ p ≤ 8 * H) ∧ p.Prime := by
  rw [primeBand, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hp8, hp⟩, hn⟩
    exact ⟨⟨lt_of_not_ge fun hp4 => hn ⟨hp4, hp⟩, hp8⟩, hp⟩
  · rintro ⟨⟨hp4, hp8⟩, hp⟩
    exact ⟨⟨hp8, hp⟩, fun h => hp4.not_ge h.1⟩

/-- The possible support of the Rosser lower weights, for sieving primes strictly below `4H`. -/
def lowerDivisors (H D : ℕ) : Finset ℕ :=
  (Icc 1 D).filter fun d => d ∣ primorial (4 * H - 1)

/-- The dimension-one Rosser lower linear sieve at density `1 / p`, with cutoff `4H`
and level at most `(4H)^s` (Friedlander–Iwaniec, *Opera de Cribro*, Chapters 6 and 12).
The input includes the pointwise lower bound and the reciprocal mass bound `a / log H`.
The mass bound uses positivity of the lower sieve function for `s > 2` and Mertens' product
estimate. -/
def RosserLowerLinearSieve : Prop :=
  ∀ s : ℝ, 2 < s → s < 3 → ∃ a : ℝ, 0 < a ∧
    ∀ᶠ H : ℕ in atTop, ∃ (D : ℕ) (lam : ℕ → ℝ),
      1 ≤ D ∧ (D : ℝ) ≤ (4 * (H : ℝ)) ^ s ∧
      (∀ d ∈ lowerDivisors H D, |lam d| ≤ 1) ∧
      a / Real.log H ≤ ∑ d ∈ lowerDivisors H D, lam d / (d : ℝ) ∧
      ∀ m : ℕ, 0 < m →
        (∑ d ∈ lowerDivisors H D, if d ∣ m then lam d else 0) ≤
          if m.Coprime (primorial (4 * H - 1)) then 1 else 0

/-- A bounded divisor weight with positive reciprocal mass and a nonpositive sum on
each window whose reach is at most `t + 2H`. -/
def SieveSupply : Prop :=
  ∀ s : ℝ, 2 < s → s < 3 → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ H : ℕ in atTop, ∃ (R : ℕ) (w : ℕ → ℝ),
      1 ≤ R ∧ (R : ℝ) ≤ 8 * H * ((4 * (H : ℝ)) ^ s) ∧
      (∀ r ∈ Icc 1 R, |w r| ≤ 1) ∧
      c / Real.log H ^ 2 ≤ ∑ r ∈ Icc 1 R, w r / (r : ℝ) ∧
      ∀ t : ℕ, 9 * H < t → F t ≤ t + 2 * H →
        (∑ j ∈ Icc 1 H, ∑ r ∈ Icc 1 R, if r ∣ t - j then w r else 0) ≤ 0

private theorem sum_log_primeBand (H : ℕ) :
    (∑ p ∈ primeBand H, Real.log p) =
      Chebyshev.theta (↑(8 * H : ℕ)) - Chebyshev.theta (↑(4 * H : ℕ)) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    primeBand, ← sum_sdiff (Nat.primesLE_mono (show 4 * H ≤ 8 * H by omega))]
  ring

/-- The prime number theorem gives reciprocal mass of order at least `1 / log H`
in the prime band. -/
theorem eventually_primeBand_mass : ∀ᶠ H : ℕ in atTop,
    (1 / 16 : ℝ) / Real.log H ≤ ∑ p ∈ primeBand H, 1 / (p : ℝ) := by
  have h8 := (Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8))).eventually_const_lt
      (by norm_num : (3 / 4 : ℝ) < 1)
  have h4 := (Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).eventually_lt_const
      (by norm_num : (1 : ℝ) < 5 / 4)
  filter_upwards [h8, h4, eventually_ge_atTop (8 : ℕ)] with H h8 h4 hH
  have hH' : (8 : ℝ) ≤ H := by exact_mod_cast hH
  have hHpos : (0 : ℝ) < H := by linarith
  have hlogpos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  change (3 / 4 : ℝ) < Chebyshev.theta (8 * (H : ℝ)) / (8 * H) at h8
  change Chebyshev.theta (4 * (H : ℝ)) / (4 * H) < 5 / 4 at h4
  have htheta : (H : ℝ) ≤ ∑ p ∈ primeBand H, Real.log p := by
    rw [sum_log_primeBand]
    push_cast
    linarith only [(lt_div_iff₀ (by positivity)).mp h8, (div_lt_iff₀ (by positivity)).mp h4]
  have hsum : (∑ p ∈ primeBand H, Real.log p) ≤
      (16 * (H : ℝ) * Real.log H) * ∑ p ∈ primeBand H, 1 / (p : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨⟨_, hp8⟩, hprime⟩ := mem_primeBand.mp hp
    have hp8' : (p : ℝ) ≤ 8 * H := by exact_mod_cast hp8
    have hppos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hlog : Real.log (p : ℝ) ≤ 2 * Real.log H := by
      calc
        Real.log (p : ℝ) ≤ Real.log (8 * H) := Real.log_le_log hppos hp8'
        _ = Real.log 8 + Real.log H := Real.log_mul (by norm_num) hHpos.ne'
        _ ≤ 2 * Real.log H := by linarith only [Real.log_le_log (by norm_num) hH']
    rw [mul_one_div, le_div_iff₀ hppos]
    calc
      Real.log (p : ℝ) * (p : ℝ) ≤ (2 * Real.log H) * (8 * H) :=
        mul_le_mul hlog hp8' (by positivity) (by positivity)
      _ = _ := by ring
  apply (div_le_iff₀ hlogpos).mpr
  apply (mul_le_mul_iff_right₀ hHpos).mp
  nlinarith only [htheta.trans hsum]

private theorem coprime_of_mem_lowerDivisors {H D p d : ℕ} (hp : p ∈ primeBand H)
    (hd : d ∈ lowerDivisors H D) : p.Coprime d := by
  obtain ⟨⟨hp4, _⟩, hprime⟩ := mem_primeBand.mp hp
  refine hprime.coprime_iff_not_dvd.mpr fun h => ?_
  have := hprime.dvd_primorial_iff.mp (h.trans (mem_filter.mp hd).2)
  omega

private theorem prime_mul_divisor_injOn (H D : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ↑(primeBand H ×ˢ lowerDivisors H D) := by
  intro ⟨p, d⟩ hx ⟨q, e⟩ hy h
  change p * d = q * e at h
  obtain ⟨hp, _⟩ := mem_product.mp hx
  obtain ⟨hq, he⟩ := mem_product.mp hy
  have hpp := (mem_primeBand.mp hp).2
  have hdiv : p ∣ q * e := h ▸ dvd_mul_right p d
  have hpq : p = q := ((Nat.dvd_prime (mem_primeBand.mp hq).2).mp
    ((hpp.dvd_mul.mp hdiv).resolve_right (hpp.coprime_iff_not_dvd.mp
      (coprime_of_mem_lowerDivisors hp he)))).resolve_left hpp.ne_one
  subst q
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hpp.pos h)

private noncomputable def compressedWeight (H D : ℕ) (lam : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ x ∈ primeBand H ×ˢ lowerDivisors H D, if x.1 * x.2 = r then lam x.2 else 0

private theorem abs_compressedWeight_le_one {H D : ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ d ∈ lowerDivisors H D, |lam d| ≤ 1) (r : ℕ) :
    |compressedWeight H D lam r| ≤ 1 := by
  classical
  by_cases hr : ∃ x ∈ primeBand H ×ˢ lowerDivisors H D, x.1 * x.2 = r
  · obtain ⟨x, hx, heq⟩ := hr
    rw [compressedWeight, sum_eq_single_of_mem x hx, ite_eq_left heq]
    · exact hlam _ (mem_product.mp hx).2
    · intro y hy hyx
      apply ite_eq_right
      exact fun h => hyx (prime_mul_divisor_injOn H D hy hx (h.trans heq.symm))
  · push Not at hr
    have hz : compressedWeight H D lam r = 0 :=
      sum_eq_zero fun x hx => ite_eq_right (hr x hx)
    rw [hz, abs_zero]
    exact zero_le_one

private theorem sum_compressedWeight_mul (H D : ℕ) (lam : ℕ → ℝ) (g : ℕ → ℝ) :
    (∑ r ∈ Icc 1 (8 * H * D), compressedWeight H D lam r * g r) =
      ∑ p ∈ primeBand H, ∑ d ∈ lowerDivisors H D, lam d * g (p * d) := by
  simp only [compressedWeight, sum_mul, ite_mul, zero_mul]
  rw [sum_comm, ← sum_product' (primeBand H) (lowerDivisors H D)]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hp, hd⟩ := mem_product.mp hx
  have hp' := mem_primeBand.mp hp
  have hd' := mem_Icc.mp (mem_filter.mp hd).1
  have hxI : x.1 * x.2 ∈ Icc 1 (8 * H * D) :=
    mem_Icc.mpr ⟨Nat.mul_pos hp'.2.pos hd'.1, Nat.mul_le_mul hp'.1.2 hd'.2⟩
  rw [sum_eq_single_of_mem (x.1 * x.2) hxI]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]

private theorem compressedWeight_mass (H D : ℕ) (lam : ℕ → ℝ) :
    (∑ r ∈ Icc 1 (8 * H * D), compressedWeight H D lam r / (r : ℝ)) =
      (∑ p ∈ primeBand H, 1 / (p : ℝ)) *
        ∑ d ∈ lowerDivisors H D, lam d / (d : ℝ) := by
  simp only [div_eq_mul_inv]
  rw [sum_compressedWeight_mul, sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  simp [Nat.cast_mul, mul_inv_rev, mul_left_comm, mul_comm]

private theorem compressedWeight_divisor_sum (H D : ℕ) (lam : ℕ → ℝ) (m : ℕ) :
    (∑ r ∈ Icc 1 (8 * H * D), if r ∣ m then compressedWeight H D lam r else 0) =
      ∑ p ∈ primeBand H, if p ∣ m then
        (∑ d ∈ lowerDivisors H D, if d ∣ m then lam d else 0) else 0 := by
  calc
    _ = ∑ r ∈ Icc 1 (8 * H * D), compressedWeight H D lam r *
        (if r ∣ m then 1 else 0) := by
          apply sum_congr rfl
          intro r _
          split <;> simp_all
    _ = _ := by
      rw [sum_compressedWeight_mul]
      apply sum_congr rfl
      intro p hp
      by_cases hpm : p ∣ m
      · rw [ite_eq_left hpm]
        apply sum_congr rfl
        intro d hd
        have hiff : p * d ∣ m ↔ d ∣ m :=
          ⟨fun h => (dvd_mul_left d p).trans h,
            (coprime_of_mem_lowerDivisors hp hd).mul_dvd_of_dvd_of_dvd hpm⟩
        simp [hiff, mul_ite]
      · rw [ite_eq_right hpm]
        apply sum_eq_zero
        intro d _
        have hn : ¬ p * d ∣ m := fun h => hpm ((dvd_mul_right p d).trans h)
        simp [hn]

private theorem compressedWeight_window_nonpos {H D t : ℕ} {lam : ℕ → ℝ}
    (hH : 1 ≤ H) (ht : 9 * H < t) (hF : F t ≤ t + 2 * H)
    (hlower : ∀ m : ℕ, 0 < m →
      (∑ d ∈ lowerDivisors H D, if d ∣ m then lam d else 0) ≤
        if m.Coprime (primorial (4 * H - 1)) then 1 else 0) :
    (∑ j ∈ Icc 1 H, ∑ r ∈ Icc 1 (8 * H * D),
      if r ∣ t - j then compressedWeight H D lam r else 0) ≤ 0 := by
  apply sum_nonpos
  intro j hj
  rw [compressedWeight_divisor_sum]
  apply sum_nonpos
  intro p hp
  split_ifs with hpm
  · have hj' := mem_Icc.mp hj
    have hm : 1 < t - j := by omega
    obtain ⟨⟨_, hp8⟩, hprime⟩ := mem_primeBand.mp hp
    have hc : ¬ (t - j).Prime := by
      intro h
      have := ((Nat.dvd_prime h).mp hpm).resolve_left hprime.ne_one
      omega
    have hsmall : (t - j).minFac < 4 * H := by
      have := reach_le_F hm (show t - j < t by omega) hc
      omega
    have hmin := Nat.minFac_prime (ne_of_gt hm)
    have hd := hmin.dvd_primorial_iff.mpr (show (t - j).minFac ≤ 4 * H - 1 by omega)
    have hnc : ¬ (t - j).Coprime (primorial (4 * H - 1)) := by
      intro h
      exact hmin.ne_one (Nat.gcd_eq_one_iff.mp h.gcd_eq_one _ (Nat.minFac_dvd _) hd)
    simpa only [ite_eq_right hnc] using hlower (t - j) (by omega)
  · exact le_rfl

/-- The Rosser lower weights supply the exceptional-window divisor weight.
The reciprocal mass of the prime band is supplied by Mathlib's prime number theorem. -/
theorem sieveSupply_of_lower_linear_sieve (hsieve : RosserLowerLinearSieve) : SieveSupply := by
  intro s hs₂ hs₃
  obtain ⟨a, ha, hweights⟩ := hsieve s hs₂ hs₃
  refine ⟨a * (1 / 16), by positivity, ?_⟩
  filter_upwards [hweights, eventually_primeBand_mass, eventually_gt_atTop (1 : ℕ)] with H hw hp hH
  obtain ⟨D, lam, hD, hsize, hlam, hmass, hlower⟩ := hw
  refine ⟨8 * H * D, compressedWeight H D lam, ?_, ?_,
    fun r _ => abs_compressedWeight_le_one hlam r, ?_,
    fun t ht hF => compressedWeight_window_nonpos (by omega) ht hF hlower⟩
  · exact Nat.mul_pos (by omega) hD
  · push_cast
    exact mul_le_mul_of_nonneg_left hsize (by positivity)
  · rw [compressedWeight_mass]
    have hlog : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast hH)
    calc
      a * (1 / 16) / Real.log H ^ 2 = (1 / 16 / Real.log H) * (a / Real.log H) := by
        rw [div_mul_div_comm, pow_two, mul_comm a]
      _ ≤ _ := mul_le_mul hp hmass (div_nonneg ha.le hlog.le)
        ((div_nonneg (by norm_num) hlog.le).trans hp)

end LegendreConjecture.Erdos385
