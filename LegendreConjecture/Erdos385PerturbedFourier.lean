module

public import LegendreConjecture.Erdos385LinearTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous perturbations at every real frequency -/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Finset

private def meshPrice (k : ℕ) : ℝ := Real.log (16 * (k + 1 : ℝ) * (k + 2))

private theorem meshPrice_pos (k : ℕ) : 0 < meshPrice k := by
  apply Real.log_pos
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem meshPrice_sum (T : Finset ℕ) : ∑ k ∈ T, Real.exp (-meshPrice k) ≤ 1 / 16 := by
  let f (k : ℕ) := 1 / (16 * (k + 1 : ℝ))
  let n := T.sup id + 1
  have hT : T ⊆ range n := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk))
  calc
    _ ≤ ∑ k ∈ range n, Real.exp (-meshPrice k) :=
      sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => (Real.exp_pos _).le)
    _ = ∑ k ∈ range n, (f k - f (k + 1)) := by
      refine sum_congr rfl fun k _ => ?_
      unfold f meshPrice
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      push_cast
      field_simp
      ring
    _ ≤ 1 / 16 := by
      rw [sum_range_sub']
      have hn : 0 ≤ f n := by unfold f; positivity
      have hz : f 0 = 1 / 16 := by simp [f]
      linarith

private theorem signed_mesh_sum (T : Finset (ℕ × Bool)) :
    ∑ i ∈ T, Real.exp (-meshPrice i.1) ≤ 1 / 8 := by
  have hsub : T ⊆ (T.image Prod.fst) ×ˢ (univ : Finset Bool) := by
    intro i hi
    exact mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
  rw [sum_product]
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
  linarith only [meshPrice_sum (T.image Prod.fst)]

private def meshPoint (y : ℝ) (i : ℕ × Bool) : ℝ :=
  if i.2 then (i.1 : ℝ) / y^3 else -((i.1 : ℝ) / y^3)

private theorem exists_meshPoint {y : ℝ} (hy : 16 ≤ y) (t : ℝ) :
    ∃ i, |t - meshPoint y i| ≤ 1 / y^3 ∧ meshPrice i.1 ≤ 10 * Real.log (y + |t|) := by
  have hy₀ : 0 < y := by linarith
  let k := ⌊|t| * y^3⌋₊
  have hk : (k : ℝ) ≤ |t| * y^3 := Nat.floor_le (by positivity)
  have hk' : |t| * y^3 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : |(|t|) - (k : ℝ) / y^3| ≤ 1 / y^3 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr hk)),
      sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    linarith
  have hL : meshPrice k ≤ 10 * Real.log (y + |t|) := by
    let z := y + |t|
    have hz : 16 ≤ z := by unfold z; linarith [abs_nonneg t]
    have hz₀ : 0 < z := by linarith
    have ht : |t| + 2 ≤ z := by unfold z; linarith
    have h₃ : y^3 ≤ z^3 := pow_le_pow_left₀ hy₀.le (le_add_of_nonneg_right (abs_nonneg _)) _
    have h₄ : 1 ≤ z^3 := one_le_pow₀ (by linarith)
    have h₅ : (k : ℝ) + 2 ≤ z^4 := by
      rw [show z^4 = z * z^3 by ring]
      nlinarith [mul_le_mul_of_nonneg_left h₃ (abs_nonneg t),
        mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ z^3)]
    have hm : 16 * ((k : ℝ) + 1) * (k + 2) ≤ z^10 := by
      have hd : 16 ≤ z^2 := by nlinarith
      rw [show z^10 = z^2 * z^4 * z^4 by ring]
      exact mul_le_mul (mul_le_mul hd (by linarith) (by positivity) (sq_nonneg _))
        h₅ (by positivity) (by positivity)
    simpa only [meshPrice, z, Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity) hm
  by_cases ht : 0 ≤ t
  · refine ⟨(k, true), ?_, hL⟩
    simpa only [meshPoint, ite_true, abs_of_nonneg ht] using hs
  · refine ⟨(k, false), ?_, hL⟩
    rw [abs_of_neg (not_le.mp ht), ← abs_neg, neg_sub, sub_neg_eq_add] at hs
    simpa only [meshPoint, Bool.false_eq_true, ite_false, sub_neg_eq_add, add_comm] using hs

/-- A fixed smooth cutoff or character can be included in the coefficients.
The choice of the perturbation is independent of the frequency. -/
def primeWave (c : ℕ → ℂ) (t : ℝ) (p : ℕ) : ℂ :=
  c p * Complex.exp (((t * Real.log p : ℝ) : ℂ) * Complex.I)

private theorem phase_difference (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ 2 * |x - y| := by
  have hz : ‖((x - y : ℝ) : ℂ) * Complex.I‖ = |x - y| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : |x - y| ≤ 1
  · have hm := Complex.norm_exp_sub_one_le (hz.trans_le h)
    rw [hz] at hm
    have he : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
        (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) * Complex.exp (y * Complex.I) := by
      rw [sub_mul, ← Complex.exp_add, one_mul, Complex.ofReal_sub, sub_mul, sub_add_cancel]
    rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hm
  · refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    linarith

private theorem primeWave_round {X a : ℕ} {e : ℕ → ℝ} (he : PairPerturbation X a e)
    (hN : 100 ≤ X.sqrt) {c : ℕ → ℂ}
    (hc : ∀ p ∈ (4 * X.sqrt).primesLE, ‖c p‖ ≤ Real.log p)
    {s t : ℝ} (hst : |t - s| ≤ 1 / (4 * (X.sqrt : ℝ)) ^ 3) :
    ‖(∑ p ∈ (4 * X.sqrt).primesLE, (e p : ℂ) * primeWave c t p) -
      ∑ p ∈ (4 * X.sqrt).primesLE, (e p : ℂ) * primeWave c s p‖ ≤ 4 := by
  let y := 4 * (X.sqrt : ℝ)
  have hy : 1 ≤ y := by unfold y; exact_mod_cast (show 1 ≤ 4 * X.sqrt by omega)
  have hy₀ : 0 < y := by linarith
  have hb : ((4 * X.sqrt).primesLE.card : ℝ) ≤ 2 * y := by
    have h := card_le_card (filter_subset Nat.Prime (range (4 * X.sqrt + 1)))
    rw [card_range] at h
    unfold y
    exact_mod_cast (show (4 * X.sqrt).primesLE.card ≤ 2 * (4 * X.sqrt) from h.trans (by omega))
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ (4 * X.sqrt).primesLE.card • (y * (2 * (1 / y^3 * y))) := by
      apply sum_le_card_nsmul
      intro p hp
      obtain ⟨hpN, hpr⟩ := Nat.mem_primesLE.mp hp
      have hl := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hpr.one_lt.le)
      have hl' : Real.log p ≤ y := (Real.log_le_self (by positivity : 0 ≤ (p : ℝ))).trans
        (by unfold y; exact_mod_cast hpN)
      have he' : ‖(e p : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        rcases he.values p with h | h | h <;> simp [h]
      rw [← mul_sub, primeWave, primeWave, ← mul_sub, norm_mul, norm_mul]
      refine (mul_le_of_le_one_left (by positivity) he').trans ?_
      refine mul_le_mul ((hc p hp).trans hl') ((phase_difference _ _).trans ?_)
        (norm_nonneg _) hy₀.le
      rw [← sub_mul, abs_mul, abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hst hl' hl (by positivity)) (by norm_num)
    _ ≤ 2 * y * (y * (2 * (1 / y^3 * y))) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp; ring

theorem exists_pairPerturbation_all_frequencies {X a : ℕ}
    (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt) (c : ℕ → ℂ)
    (hc : ∀ p ∈ (4 * X.sqrt).primesLE, ‖c p‖ ≤ Real.log p) :
    ∃ e, PairPerturbation X a e ∧ ∀ t : ℝ,
      ‖∑ p ∈ (4 * X.sqrt).primesLE, (e p : ℂ) * primeWave c t p‖ ≤
        4 + 4 * √(10 * Real.log (4 * X.sqrt + |t|)) * √(testVariance X.sqrt) := by
  let y := 4 * (X.sqrt : ℝ)
  have hf (i : ℕ × Bool) (p : ℕ) (hp : p ∈ (4 * X.sqrt).primesLE) :
      ‖primeWave c (meshPoint y i) p‖ ≤ Real.log p := by
    rw [primeWave, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hc _ hp
  obtain ⟨e, he, h⟩ := exists_pairPerturbation_linear ha hN
    (fun i => primeWave c (meshPoint y i)) (fun i => meshPrice i.1)
    (fun _ => meshPrice_pos _) hf signed_mesh_sum
  refine ⟨e, he, fun t => ?_⟩
  obtain ⟨i, hi, hL⟩ := exists_meshPoint
    (show 16 ≤ y by unfold y; exact_mod_cast (show 16 ≤ 4 * X.sqrt by omega)) t
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (primeWave_round he hN hc hi)
    ((h i).le.trans ?_))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL) (by norm_num)) (Real.sqrt_nonneg _)

end LegendreConjecture.Erdos385
