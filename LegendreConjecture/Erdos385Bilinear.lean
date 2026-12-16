module

public import LegendreConjecture.Erdos385ReciprocalSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bilinear sums with reciprocal phase

The longer variable can lie in a different subinterval of [M,2M)
for every value of the shorter variable. In particular this includes
a cutoff on their product.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Reciprocal

open Finset

private def entry (K : ℕ) (x : ℝ) (lo hi : ℕ → ℕ) (b : ℕ → ℂ) (m k : ℕ) : ℂ :=
  if k ∈ Ico K (2 * K) ∧ m ∈ Ico (lo k) (hi k) then
    b k * wave (x / (m * (k : ℝ))) else 0

private theorem entry_norm {K : ℕ} {B : ℝ} (x : ℝ) (lo hi : ℕ → ℕ)
    {b : ℕ → ℂ} (hB : 0 ≤ B) (hb : ∀ k ∈ Ico K (2 * K), ‖b k‖ ≤ B) (m k : ℕ) :
    ‖entry K x lo hi b m k‖ ≤ B := by
  unfold entry
  split
  · rename_i h
    rw [norm_mul, norm_wave, mul_one]
    exact hb _ h.1
  · rwa [norm_zero]

private theorem inner_norm {M J a b : ℕ} (hJ : 0 < J)
    (hM : 8 * (J : ℝ) ^ 2 ≤ M) (ha : M ≤ a) (hb : b ≤ 2 * M) {y : ℝ}
    (hl : 2 * M * (J : ℝ) ^ 2 ≤ y) (hu : 8 * y * J ≤ (M : ℝ) ^ 3) :
    ‖∑ m ∈ Ico a b, wave (y / m)‖ ≤ 12 * M / √(J : ℝ) := by
  have hm := reciprocal_sum hJ ha hb hM hl hu
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hm.trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (M : ℝ)]) (by positivity))

private theorem shifted_frequency {M K H J k r : ℕ} {x : ℝ}
    (hx : 0 < x) (hK : 0 < K) (hk : k ∈ Ico K (2 * K)) (hr : 1 ≤ r)
    (hr' : r ≤ H) (hk' : k + r ∈ Ico K (2 * K))
    (hl : 8 * M * (K : ℝ) ^ 2 * (J : ℝ) ^ 2 ≤ x)
    (hu : 8 * x * H * J ≤ (M : ℝ) ^ 3 * (K : ℝ) ^ 2) :
    let y := x * r / (k * ((k : ℝ) + r))
    2 * M * (J : ℝ) ^ 2 ≤ y ∧ 8 * y * J ≤ (M : ℝ) ^ 3 := by
  have h₀ : (K : ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
  have h₁ : (k : ℝ) ≤ 2 * K := by exact_mod_cast (mem_Ico.mp hk).2.le
  have h₂ : (k : ℝ) + r ≤ 2 * K := by exact_mod_cast (mem_Ico.mp hk').2.le
  have h₃ : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have h₄ : (r : ℝ) ≤ H := by exact_mod_cast hr'
  have hk₀ : 0 < k := hK.trans_le (mem_Ico.mp hk).1
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2 * (M : ℝ) * J^2 * ((2 * K) * (2 * K)) := by gcongr
      _ = 8 * (M : ℝ) * K^2 * J^2 := by ring
      _ ≤ _ := hl.trans (le_mul_of_one_le_right hx.le h₃)
  · rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      _ ≤ 8 * x * H * J := by rw [← mul_assoc]; gcongr
      _ ≤ _ := hu.trans (by rw [sq (K : ℝ)]; gcongr; exact h₀.trans (by simp))

private theorem entry_shift {M K H J r : ℕ} {x B : ℝ} {lo hi : ℕ → ℕ}
    {b : ℕ → ℂ} (hx : 0 < x) (hK : 0 < K) (hJ : 0 < J) (hM : 8 * (J : ℝ) ^ 2 ≤ M)
    (hl : 8 * M * (K : ℝ) ^ 2 * (J : ℝ) ^ 2 ≤ x)
    (hu : 8 * x * H * J ≤ (M : ℝ) ^ 3 * (K : ℝ) ^ 2)
    (hlo : ∀ k ∈ Ico K (2 * K), M ≤ lo k) (hhi : ∀ k ∈ Ico K (2 * K), hi k ≤ 2 * M)
    (hb : ∀ k ∈ Ico K (2 * K), ‖b k‖ ≤ B) (hr : r ∈ Icc 1 (H * 1))
    {k : ℕ} (hk : k ∈ Ico K (2 * K)) :
    ‖∑ m ∈ Ico M (2 * M),
      entry K x lo hi b m (k + r) * star (entry K x lo hi b m k)‖ ≤
      B^2 * (12 * M / √(J : ℝ)) := by
  by_cases hk' : k + r ∈ Ico K (2 * K)
  · let y := x * r / (k * ((k : ℝ) + r))
    let l := max (lo k) (lo (k + r))
    let u := min (hi k) (hi (k + r))
    have h₁ : M ≤ l := (hlo k hk).trans (le_max_left _ _)
    have h₂ : u ≤ 2 * M := (min_le_left _ _).trans (hhi k hk)
    have hh : (∑ m ∈ Ico M (2 * M),
        entry K x lo hi b m (k + r) * star (entry K x lo hi b m k)) =
        b (k + r) * star (b k) * star (∑ m ∈ Ico l u, wave (y / m)) := by
      rw [← sum_subset (Ico_subset_Ico h₁ h₂)
        (f := fun m => entry K x lo hi b m (k + r) * star (entry K x lo hi b m k)) (by
          intro m _ hm
          simp only [l, u, mem_Ico] at hm
          simp only [entry, hk, hk', true_and, mem_Ico]
          split_ifs <;> first | omega | simp)]
      rw [Complex.star_def, map_sum, mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have hi₁ : m ∈ Ico (lo k) (hi k) :=
        Ico_subset_Ico (le_max_left _ _) (min_le_left _ _) hm
      have hi₂ : m ∈ Ico (lo (k + r)) (hi (k + r)) :=
        Ico_subset_Ico (le_max_right _ _) (min_le_right _ _) hm
      have hm₀ : 0 < m := (show 0 < M by
        have := lt_of_lt_of_le (by positivity) hM
        exact_mod_cast this).trans_le (h₁.trans (mem_Ico.mp hm).1)
      have hk₀ := hK.trans_le (mem_Ico.mp hk).1
      have hy : y / m = x / (m * (k : ℝ)) - x / (m * ((k + r : ℕ) : ℝ)) := by
        unfold y
        push_cast
        field_simp
        ring
      simp only [entry, ite_eq_left (And.intro hk hi₁), ite_eq_left (And.intro hk' hi₂),
        hy, wave_sub, Complex.star_def, map_mul, starRingEnd_self_apply]
      ring
    have hs := shifted_frequency hx hK hk (mem_Icc.mp hr).1
      (show r ≤ H by simpa using (mem_Icc.mp hr).2) hk' hl hu
    rw [hh, norm_mul, norm_mul, Complex.star_def, Complex.norm_conj,
      Complex.norm_conj, pow_two]
    exact mul_le_mul (mul_le_mul (hb _ hk') (hb _ hk) (norm_nonneg _) ((norm_nonneg _).trans
      (hb _ hk'))) (inner_norm hJ hM h₁ h₂ hs.1 hs.2) (norm_nonneg _)
      (mul_self_nonneg _)
  · simp only [entry, hk', false_and, ite_false, zero_mul, sum_const_zero, norm_zero]
    positivity

/-- The longer block may depend arbitrarily on the short index.
Only the two independent coefficients need uniform bounds. -/
theorem bilinear_reciprocal {M K H J : ℕ} {x B : ℝ} {lo hi : ℕ → ℕ}
    {a b : ℕ → ℂ} (hx : 0 < x) (hH : 0 < H) (hK : H ≤ K) (hJ : 0 < J)
    (hM : 8 * (J : ℝ) ^ 2 ≤ M)
    (hl : 8 * M * (K : ℝ) ^ 2 * (J : ℝ) ^ 2 ≤ x)
    (hu : 8 * x * H * J ≤ (M : ℝ) ^ 3 * (K : ℝ) ^ 2)
    (hlo : ∀ k ∈ Ico K (2 * K), M ≤ lo k) (hhi : ∀ k ∈ Ico K (2 * K), hi k ≤ 2 * M)
    (hB : 0 ≤ B) (ha : ∀ m ∈ Ico M (2 * M), ‖a m‖ ≤ B)
    (hb : ∀ k ∈ Ico K (2 * K), ‖b k‖ ≤ B) :
    ‖∑ k ∈ Ico K (2 * K), ∑ m ∈ Ico (lo k) (hi k),
      a m * b k * wave (x / (m * (k : ℝ)))‖ ^ 2 ≤
        2 * (M * (K : ℝ)) ^ 2 * B ^ 4 * (1 / H + 12 / √(J : ℝ)) := by
  let v := entry K x lo hi b
  let T := Ico M (2 * M)
  let S := Ico K (2 * K)
  have ct : T.card = M := by simp [T, Nat.card_Ico, two_mul]
  have cs : S.card = K := by simp [S, Nat.card_Ico, two_mul]
  have hn (m k : ℕ) : ‖v m k‖ ≤ B := entry_norm x lo hi hB hb m k
  have hv (m : ℕ) (_ : m ∈ T) (k) (hk : k ∉ S) : v m k = 0 := by
    unfold v entry
    exact ite_eq_right (fun h => hk h.1)
  have hd : ‖∑ m ∈ T, ∑ k ∈ S, v m k * star (v m k)‖ ≤ M * (K : ℝ) * B^2 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ T, ∑ _k ∈ S, B^2 := by
        refine sum_le_sum fun m _ => (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
        rw [norm_mul, Complex.star_def, Complex.norm_conj, ← pow_two]
        exact pow_le_pow_left₀ (norm_nonneg _) (hn m k) _
      _ = _ := by rw [sum_const, sum_const, ct, cs, nsmul_eq_mul, nsmul_eq_mul]; ring
  have hoff (r : ℕ) (hr : r ∈ Icc 1 (H * 1)) :
      ‖∑ m ∈ T, ∑ k ∈ S, v m (k + r) * star (v m k)‖ ≤
        K * (B^2 * (12 * M / √(J : ℝ))) := by
    rw [sum_comm]
    refine (norm_sum_le _ _).trans ?_
    convert sum_le_card_nsmul S _ _ (fun k hk =>
      entry_shift hx (hH.trans_le hK) hJ hM hl hu hlo hhi hb hr hk) using 1
    rw [cs, nsmul_eq_mul]
  have hw := spaced_shifts T v (by simpa using hK : H * 1 ≤ K) hv
    (by positivity : 0 ≤ K * (B^2 * (12 * M / √(J : ℝ)))) hd hoff
  have heq : (∑ k ∈ S, ∑ m ∈ Ico (lo k) (hi k), a m * b k * wave (x / (m * (k : ℝ)))) =
      ∑ m ∈ T, a m * ∑ k ∈ S, v m k := by
    simp only [mul_sum]
    rw [sum_comm (s := T)]
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_subset (Ico_subset_Ico (hlo _ hk) (hhi _ hk)) (f := fun m => a m * v m k)
      (fun m _ hm => by simp [v, entry, hm])]
    refine sum_congr rfl fun m hm => ?_
    dsimp only [v, entry]
    rw [ite_eq_left (And.intro hk hm), mul_assoc]
  rw [heq]
  refine (norm_sum_square T _).trans ?_
  rw [ct]
  calc
    _ ≤ M * ((B : ℝ) ^ 2 * ∑ m ∈ T, ‖∑ k ∈ S, v m k‖ ^ 2) := by
      rw [mul_sum (a := B^2)]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (Nat.cast_nonneg _)
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha _ hm) _)
        (sq_nonneg _)
    _ ≤ _ := by
      have hH' : 0 < (H : ℝ) := by positivity
      have hJ' : 0 < √(J : ℝ) := by positivity
      apply le_of_mul_le_mul_left _ (show 0 < (H : ℝ) ^ 2 by positivity)
      rw [show (H : ℝ) ^ 2 * (M * (B^2 * ∑ m ∈ T, ‖∑ k ∈ S, v m k‖ ^ 2)) =
        M * B^2 * (H^2 * ∑ m ∈ T, ‖∑ k ∈ S, v m k‖ ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by field_simp)

end LegendreConjecture.Erdos385.Reciprocal
