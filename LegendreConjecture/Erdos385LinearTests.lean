module

public import LegendreConjecture.Erdos385PairWeights
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear tests of the two prime measures

The opposite orientations can be chosen concurrently for every complex
test in a family whose exponential costs sum to at most one eighth.
A polynomial number of tests costs a single logarithm in the final bound.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Finset

def testVariance (N : ℕ) : ℝ := 9 * Real.log (4 * (N : ℝ)) * (Real.log 4 * N)

private theorem testVariance_pos {N : ℕ} (hn : 100 ≤ N) : 0 < testVariance N := by
  have h₁ := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
  have h₂ := Real.log_pos (show (1 : ℝ) < 4 * N by exact_mod_cast (show 1 < 4 * N by omega))
  unfold testVariance
  have h₃ : 0 < N := by omega
  positivity

theorem nearPool_variation {X a : ℕ} (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    {f : ℕ → ℝ} (hf : ∀ p ∈ (4 * X.sqrt).primesLE, |f p| ≤ Real.log p) :
    (∑ p ∈ nearPool X a, (f p - f (gridMate X a p))^2) ≤ testVariance X.sqrt := by
  have hsub : nearPool X a ⊆ X.sqrt.primesLE :=
    fun p hp => (nearPool_pair ha hN hp).1
  have ht := Chebyshev.theta_le_log4_mul_x (x := (X.sqrt : ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at ht
  have hL := Real.log_nonneg
    (show (1 : ℝ) ≤ 4 * X.sqrt by exact_mod_cast (show 1 ≤ 4 * X.sqrt by omega))
  calc
    _ ≤ ∑ p ∈ nearPool X a, 9 * Real.log (4 * (X.sqrt : ℝ)) * Real.log p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp', hq', _⟩ := nearPool_pair ha hN hp
      obtain ⟨hpN, hpr⟩ := Nat.mem_primesLE.mp hp'
      have hpm := Nat.mem_primesLE.mpr ⟨show p ≤ 4 * X.sqrt by omega, hpr⟩
      have h₁ := (Nat.mem_primesLE.mp hq').1
      have h₂ : 3 * X.sqrt < 5 * p := by
        obtain ⟨b, _, hb⟩ := mem_biUnion.mp hp
        exact (mem_nearPrimes.mp hb).2.2.2.1
      have h₃ : (gridMate X a p : ℝ) ≤ (p : ℝ)^2 := by
        exact_mod_cast (show gridMate X a p ≤ p ^ 2 by nlinarith)
      have hq0 := (Nat.mem_primesLE.mp hq').2.pos
      have hq := Real.log_le_log (by exact_mod_cast hq0) h₃
      rw [Real.log_pow, Nat.cast_ofNat] at hq
      have hl := Real.log_le_log (by exact_mod_cast hpr.pos : 0 < (p : ℝ))
        (show (p : ℝ) ≤ 4 * X.sqrt by exact_mod_cast (show p ≤ 4 * X.sqrt by omega))
      have hp₀ := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hpr.one_lt.le)
      have hd : |f p - f (gridMate X a p)| ≤ 3 * Real.log p :=
        (abs_sub _ _).trans (by linarith only [hf p hpm, hf _ hq', hq])
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right hl hp₀]
    _ = 9 * Real.log (4 * (X.sqrt : ℝ)) * ∑ p ∈ nearPool X a, Real.log p := by
      rw [mul_sum]
    _ ≤ _ := by
      unfold testVariance
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ ht
      exact sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)

/-- A complex test can include a cutoff, a character or a Fourier phase.
The same perturbation also has the exact prefix and product properties. -/
theorem exists_pairPerturbation_linear {ι : Type*} {X a : ℕ} (ha : a ∈ innerStarts X)
    (hN : 100 ≤ X.sqrt) (f : ι → ℕ → ℂ) (L : ι → ℝ)
    (hL : ∀ i, 0 < L i)
    (hf : ∀ i, ∀ p ∈ (4 * X.sqrt).primesLE, ‖f i p‖ ≤ Real.log p)
    (hc : ∀ T : Finset ι, ∑ i ∈ T, Real.exp (-L i) ≤ 1 / 8) :
    ∃ e, PairPerturbation X a e ∧ ∀ i,
      ‖∑ p ∈ (4 * X.sqrt).primesLE, (e p : ℂ) * f i p‖ <
        4 * √(L i) * √(testVariance X.sqrt) := by
  classical
  let g (i : ι × Bool) (p : ℕ) := if i.2 then (f i.1 p).re else (f i.1 p).im
  have hv (i : ι × Bool) : (∑ p ∈ nearPool X a, (g i p - g i (gridMate X a p))^2) ≤
      testVariance X.sqrt := by
    apply nearPool_variation ha hN
    intro p hp
    unfold g
    split
    · exact (Complex.abs_re_le_norm _).trans (hf _ p hp)
    · exact (Complex.abs_im_le_norm _).trans (hf _ p hp)
  have hb (T : Finset (ι × Bool)) : (∑ i ∈ T, Real.exp (-L i.1)) ≤ 1 / 4 := by
    have hsub : T ⊆ (T.image Prod.fst) ×ˢ (univ : Finset Bool) := by
      intro i hi
      exact mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
    rw [sum_product]
    simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
    linarith only [hc (T.image Prod.fst)]
  obtain ⟨e, he, hs⟩ := exists_pairPerturbation ha hN g (fun _ => testVariance X.sqrt)
    (fun i => L i.1) (fun _ => testVariance_pos hN) (fun i => hL i.1) hv hb
  refine ⟨e, he, fun i => (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  have hh := add_lt_add (hs (i, true)) (hs (i, false))
  simp only [g, ite_true, Bool.false_eq_true, ite_false, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero] at hh ⊢
  linarith only [hh]

end LegendreConjecture.Erdos385
