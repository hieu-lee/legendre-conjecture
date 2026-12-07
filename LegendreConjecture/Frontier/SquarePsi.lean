module

public import LegendreConjecture.Frontier.PrimeGaps
public import LegendreConjecture.PrimePowers
import Mathlib.Tactic

/-! A positive linear lower bound for the Chebyshev ψ increment implies eventual Legendre. -/

@[expose] public section

namespace LegendreConjecture

open Filter Finset Asymptotics
open scoped Asymptotics

/-- The upper bound from the distinct odd prime exponents of proper prime powers. -/
noncomputable def squarePrimePowerBudget (n : ℕ) : ℝ :=
  let B := n ^ 2 + 2 * n
  ∑ r ∈ (Nat.log 2 B).primesLE.erase 2, Real.log B / r

/-- The upper bound for the weight of proper prime powers is sublinear in the square index. -/
theorem squarePrimePowerBudget_isLittleO :
    squarePrimePowerBudget =o[atTop] fun n => (n : ℝ) := by
  calc
    squarePrimePowerBudget =O[atTop] (fun n => Real.log (n : ℝ) ^ 2) := by
      apply IsBigO.of_bound (9 / Real.log 2)
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      let B := n ^ 2 + 2 * n
      let L := Nat.log 2 B
      let S := L.primesLE.erase 2
      have hB : 0 < B := by dsimp [B]; positivity
      have hlogB := Real.log_natCast_nonneg B
      have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hcard : S.card ≤ L := by
        have hsubset : S ⊆ Icc 1 L := by
          intro r hr
          obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.1 (mem_erase.1 hr).2
          exact mem_Icc.2 ⟨hprime.one_lt.le, hle⟩
        simpa using card_le_card hsubset
      have hL : (L : ℝ) ≤ Real.log B / Real.log 2 := by
        rw [le_div_iff₀ htwo, ← Real.log_pow]
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.pow_log_le_self 2 hB.ne'
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg _
      have hBpow : (B : ℝ) ≤ (n : ℝ) ^ 3 := by
        dsimp [B]
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (Nat.cast_nonneg (α := ℝ) n),
          mul_nonneg (sub_nonneg.mpr hnR) (sq_nonneg (n : ℝ))]
      have hlog : Real.log B ≤ 3 * Real.log (n : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hB) hBpow
      change ‖∑ r ∈ S, Real.log B / r‖ ≤ _
      rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => div_nonneg hlogB (by positivity)),
        Real.norm_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ ∑ _r ∈ S, Real.log B := by
          apply sum_le_sum
          intro r hr
          have hr₁ : (1 : ℝ) ≤ r := by
            exact_mod_cast (Nat.mem_primesLE.1 (mem_erase.1 hr).2).2.one_lt.le
          exact div_le_self hlogB hr₁
        _ = (S.card : ℝ) * Real.log B := by simp
        _ ≤ (Real.log B / Real.log 2) * Real.log B := by
          exact mul_le_mul_of_nonneg_right ((by exact_mod_cast hcard :
            (S.card : ℝ) ≤ L).trans hL) hlogB
        _ ≤ (9 / Real.log 2) * Real.log (n : ℝ) ^ 2 := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ htwo.le
          nlinarith [mul_le_mul hlog hlog hlogB (by positivity : 0 ≤ 3 * Real.log (n : ℝ))]
    _ =o[atTop] (fun n => (n : ℝ)) := by
      simpa only [Function.comp_def, Real.rpow_two, Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).comp_tendsto
          (tendsto_natCast_atTop_atTop :
            Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

/-- Any positive linear lower bound for the ψ increment in every sufficiently large square
interval implies eventual Legendre. The right endpoint is the last integer before the next
square. -/
theorem eventually_legendre_of_psi_increment_ge_linear {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop,
      c * n ≤ Chebyshev.psi (n ^ 2 + 2 * n : ℕ) - Chebyshev.psi (n ^ 2 : ℕ)) :
    EventuallyLegendre := by
  have hbudget := squarePrimePowerBudget_isLittleO.def (show 0 < c / 2 by positivity)
  filter_upwards [h, hbudget, eventually_ge_atTop (1 : ℕ)] with n hinc hb hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_of_nonneg hnR.le] at hb
  apply exists_prime_between_squares_of_psi_sub_gt
  change squarePrimePowerBudget n < _
  exact ((le_abs_self _).trans hb).trans_lt
    ((mul_lt_mul_of_pos_right (by linarith : c / 2 < c) hnR).trans_le hinc)

end LegendreConjecture

/-- info: 'LegendreConjecture.eventually_legendre_of_psi_increment_ge_linear' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.eventually_legendre_of_psi_increment_ge_linear
