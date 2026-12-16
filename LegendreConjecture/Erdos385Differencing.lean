module

public import LegendreConjecture.Erdos385Reciprocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Van der Corput differencing with spaced shifts

The correlation is summed over all rows before taking its norm. This
allows the same estimate for a single reciprocal sum and for the inner
sums after Cauchy–Schwarz in a bilinear form.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Reciprocal

open Finset

theorem norm_sum_square {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖f i‖)

private theorem translate {A d : ℕ} (hd : d ≤ A) (f : ℕ → ℂ)
    (hf : ∀ k ∉ Ico A (2 * A), f k = 0) :
    (∑ k ∈ Ico 0 (2 * A), f (k + d)) = ∑ k ∈ Ico A (2 * A), f k := by
  rw [sum_Ico_add']
  exact (sum_subset (Ico_subset_Ico (by omega) (by omega)) fun k _ hk => hf k hk).symm

private theorem gram {ι κ : Type*} (T : Finset ι) (K : Finset κ)
    (H : ℕ) (w : ι → κ → ℕ → ℂ) :
    (∑ t ∈ T, ∑ k ∈ K, ‖∑ i ∈ range H, w t k i‖ ^ 2) ≤
      ∑ i ∈ range H, ∑ j ∈ range H,
        ‖∑ t ∈ T, ∑ k ∈ K, w t k i * star (w t k j)‖ := by
  have hg : ((∑ t ∈ T, ∑ k ∈ K, ‖∑ i ∈ range H, w t k i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ range H, ∑ j ∈ range H,
        ∑ t ∈ T, ∑ k ∈ K, w t k i * star (w t k j) := by
    push_cast
    simp_rw [← Complex.mul_conj', Complex.star_def, map_sum, sum_mul, mul_sum]
    let F (p : ι × κ) (q : ℕ × ℕ) :=
      w p.1 p.2 q.1 * (starRingEnd ℂ) (w p.1 p.2 q.2)
    have he : (∑ p ∈ T ×ˢ K, ∑ q ∈ range H ×ˢ range H, F p q) =
        ∑ q ∈ range H ×ˢ range H, ∑ p ∈ T ×ˢ K, F p q := sum_comm
    simpa only [sum_product, F] using he
  have hn := Complex.norm_of_nonneg
    (show 0 ≤ (∑ t ∈ T, ∑ k ∈ K, ‖∑ i ∈ range H, w t k i‖ ^ 2 : ℝ) by positivity)
  rw [← hn]
  rw [hg]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)

theorem spaced_shifts {ι : Type*} (T : Finset ι) (v : ι → ℕ → ℂ)
    {A H R : ℕ} (hHR : H * R ≤ A) (hv : ∀ t ∈ T, ∀ k ∉ Ico A (2 * A), v t k = 0)
    {D C : ℝ} (hC : 0 ≤ C)
    (hd : ‖∑ t ∈ T, ∑ k ∈ Ico A (2 * A), v t k * star (v t k)‖ ≤ D)
    (hoff : ∀ r ∈ Icc R (H * R),
      ‖∑ t ∈ T, ∑ k ∈ Ico A (2 * A), v t (k + r) * star (v t k)‖ ≤ C) :
    (H : ℝ)^2 * (∑ t ∈ T, ‖∑ k ∈ Ico A (2 * A), v t k‖ ^ 2) ≤
      2 * A * ((H : ℝ) * D + (H : ℝ)^2 * C) := by
  let K := Ico 0 (2 * A)
  let w (t : ι) (k i : ℕ) := v t (k + i * R)
  have hshift (i : ℕ) (hi : i ∈ range H) : i * R ≤ A :=
    (Nat.mul_le_mul_right R (mem_range.mp hi).le).trans hHR
  have hsum (t : ι) (ht : t ∈ T) :
      (∑ k ∈ K, ∑ i ∈ range H, w t k i) =
        (H : ℂ) * (∑ k ∈ Ico A (2 * A), v t k) := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ range H, ∑ k ∈ Ico A (2 * A), v t k :=
        sum_congr rfl fun i hi => translate (hshift i hi) _ (hv t ht)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  let G (i j : ℕ) := ∑ t ∈ T, ∑ k ∈ K, w t k i * star (w t k j)
  have heq (i j : ℕ) (hj : j ∈ range H) (hij : j ≤ i) :
      G i j = ∑ t ∈ T, ∑ k ∈ Ico A (2 * A), v t (k + (i - j) * R) * star (v t k) := by
    refine sum_congr rfl fun t ht => ?_
    let f (k : ℕ) := v t (k + (i - j) * R) * star (v t k)
    have hf (k) (hk : k ∉ Ico A (2 * A)) : f k = 0 := by simp [f, hv t ht k hk]
    rw [← translate (hshift j hj) f hf]
    refine sum_congr rfl fun k _ => ?_
    have ha : k + j * R + (i - j) * R = k + i * R := by
      rw [add_assoc, ← add_mul, Nat.add_sub_of_le hij]
    simp only [f, w, ha]
  have hs (i j : ℕ) : ‖G i j‖ = ‖G j i‖ := by
    have he : G i j = star (G j i) := by
      unfold G
      simp only [Complex.star_def, map_sum, map_mul]
      refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_
      rw [starRingEnd_apply, starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]
    rw [he, Complex.star_def, Complex.norm_conj]
  have hlt {i j : ℕ} (hi : i ∈ range H) (hj : j ∈ range H) (h : j < i) : ‖G i j‖ ≤ C := by
    rw [heq _ _ hj h.le]
    refine hoff _ (mem_Icc.mpr ⟨?_, ?_⟩)
    · exact (Nat.le_mul_of_pos_left R (by omega : 0 < i - j))
    · exact Nat.mul_le_mul_right R ((Nat.sub_le _ _).trans (mem_range.mp hi).le)
  have hrow (i : ℕ) (hi : i ∈ range H) :
      (∑ j ∈ range H, ‖G i j‖) ≤ D + H * C := by
    calc
      _ ≤ ∑ j ∈ range H, ((if i = j then D else 0) + C) := by
        refine sum_le_sum fun j hj => ?_
        rcases lt_trichotomy i j with h | rfl | h
        · rw [ite_eq_right h.ne, zero_add, hs]
          exact hlt hj hi h
        · rw [ite_eq_left rfl, heq _ _ hi le_rfl, Nat.sub_self, zero_mul]
          simp only [add_zero]
          exact hd.trans (le_add_of_nonneg_right hC)
        · rw [ite_eq_right h.ne', zero_add]
          exact hlt hi hj h
      _ = _ := by rw [sum_add_distrib, sum_ite_eq, ite_eq_left hi, sum_const,
        card_range, nsmul_eq_mul]
  calc
    _ ≤ 2 * (A : ℝ) * ∑ t ∈ T, ∑ k ∈ K, ‖∑ i ∈ range H, w t k i‖ ^ 2 := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun t ht => ?_
      have h := norm_sum_square K (fun k => ∑ i ∈ range H, w t k i)
      rw [hsum t ht, norm_mul, Complex.norm_natCast, mul_pow] at h
      simpa only [K, Nat.card_Ico, Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat] using h
    _ ≤ 2 * (A : ℝ) * ∑ i ∈ range H, (D + H * C) :=
      mul_le_mul_of_nonneg_left ((gram T K H w).trans (sum_le_sum hrow)) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end LegendreConjecture.Erdos385.Reciprocal
