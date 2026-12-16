module

public import LegendreConjecture.Erdos385ReciprocalTwist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second moment over the possible partners

For n and n+h to have a common partner m in the product interval
[A,B), it is necessary and sufficient that A ≤ mn and m(n+h) < B.
The expansion groups by h before taking any absolute values.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Transfer

open Finset

def partners (A B m : ℕ) (J : Finset ℕ) : Finset ℕ :=
  J.filter fun n => A ≤ m * n ∧ m * n < B

def commonCount (I : Finset ℕ) (A B n h : ℕ) : ℕ :=
  #{m ∈ I | A ≤ m * n ∧ m * (n + h) < B}

def lagSum (I J : Finset ℕ) (A B h : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ J with n + h ∈ J, g n * g (n + h) * commonCount I A B n h

theorem interval_test {A B m n h : ℕ} (hn : 0 < n) :
    (A ≤ m * n ∧ m * (n + h) < B) ↔
      (A : ℝ) / n ≤ m ∧ (m : ℝ) < (B : ℝ) / (n + (h : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by positivity
  rw [div_le_iff₀ hn', lt_div_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

private theorem upper_triangle (T : Finset ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ T, g n) ^ 2 =
      (∑ n ∈ T, g n ^ 2) + 2 * ∑ n ∈ T, ∑ k ∈ T with n < k, g n * g k := by
  have h (n k : ℕ) : g n * g k = (if n = k then g n ^ 2 else 0) +
      (if n < k then g n * g k else 0) + (if k < n then g k * g n else 0) := by
    rcases lt_trichotomy n k with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp [sq]
    · simp [h, h.ne', h.not_gt, mul_comm]
  have he : (∑ n ∈ T, ∑ k ∈ T, g n * g k) =
      ∑ n ∈ T, ∑ k ∈ T, ((if n = k then g n ^ 2 else 0) +
        (if n < k then g n * g k else 0) + (if k < n then g k * g n else 0)) :=
    sum_congr rfl fun n _ => sum_congr rfl fun k _ => h n k
  rw [sq, sum_mul_sum, he]
  simp only [sum_add_distrib, sum_ite_eq, sum_filter]
  rw [sum_comm (s := T) (t := T) (f := fun n k => if k < n then g k * g n else 0)]
  have hd : (∑ n ∈ T, if n ∈ T then g n ^ 2 else 0) = ∑ n ∈ T, g n ^ 2 :=
    sum_congr rfl fun _ hn => ite_eq_left hn
  rw [hd]
  ring

private theorem upper_lags (T : Finset ℕ) (g : ℕ → ℝ) (H : ℕ)
    (hd : ∀ n ∈ T, ∀ k ∈ T, n < k → k ≤ n + H) :
    (∑ n ∈ T, ∑ k ∈ T with n < k, g n * g k) =
      ∑ h ∈ Icc 1 H, ∑ n ∈ T with n + h ∈ T, g n * g (n + h) := by
  simp only [sum_filter]
  rw [sum_comm (s := Icc 1 H)]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun k _ => k - n) (fun h _ => n + h) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk, hnk⟩ := mem_filter.mp hk
    have := hd n hn k hk hnk
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), by rwa [Nat.add_sub_of_le hnk.le]⟩
  · intro h hh
    obtain ⟨hh, ht⟩ := mem_filter.mp hh
    have := mem_Icc.mp hh
    exact mem_filter.mpr ⟨ht, by omega⟩
  · intro k hk
    exact Nat.add_sub_of_le (mem_filter.mp hk).2.le
  · intro h _
    omega
  · intro k hk
    rw [Nat.add_sub_of_le (mem_filter.mp hk).2.le]

private theorem common_lag (I J : Finset ℕ) (A B h : ℕ) (g : ℕ → ℝ) :
    (∑ m ∈ I, ∑ n ∈ partners A B m J with n + h ∈ partners A B m J, g n * g (n + h)) =
      lagSum I J A B h g := by
  have he (m) :
      (∑ n ∈ partners A B m J with n + h ∈ partners A B m J, g n * g (n + h)) =
        ∑ n ∈ J with n + h ∈ J, if A ≤ m * n ∧ m * (n + h) < B
          then g n * g (n + h) else 0 := by
    rw [← sum_filter (s := J.filter _) (p := fun n => A ≤ m * n ∧ m * (n + h) < B)]
    congr 1
    ext n
    have hle : m * n ≤ m * (n + h) := Nat.mul_le_mul_left _ (by omega)
    simp only [partners, mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2.1, h.2.2.2⟩,
      fun h => ⟨⟨h.1.1, h.2.1, hle.trans_lt h.2.2⟩, h.1.2, h.2.1.trans hle, h.2.2⟩⟩
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, commonCount, mul_comm]

theorem partner_moment {I J : Finset ℕ} {A B H : ℕ}
    (hw : ∀ m ∈ I, B ≤ A + m * H) (g : ℕ → ℝ) :
    (∑ m ∈ I, (∑ n ∈ partners A B m J, g n) ^ 2) =
      (∑ m ∈ I, ∑ n ∈ partners A B m J, g n ^ 2) +
        2 * ∑ h ∈ Icc 1 H, lagSum I J A B h g := by
  have hd (m) (hm : m ∈ I) (n) (hn : n ∈ partners A B m J) (k)
      (hk : k ∈ partners A B m J) (_ : n < k) : k ≤ n + H := by
    have hl := (mem_filter.mp hn).2.1
    have hu := (mem_filter.mp hk).2.2
    by_contra! h
    have he := Nat.mul_le_mul_left m h.le
    rw [mul_add] at he
    have := hw m hm
    omega
  simp_rw [upper_triangle, ← common_lag]
  rw [sum_add_distrib, ← mul_sum, sum_comm (s := Icc 1 H)]
  congr 2
  exact sum_congr rfl fun m hm => upper_lags _ _ _ (hd m hm)

theorem partner_cauchy {I J : Finset ℕ} {A B H : ℕ}
    (hw : ∀ m ∈ I, B ≤ A + m * H) {f g : ℕ → ℝ}
    (hf : ∀ m ∈ I, |f m| ≤ 1) (hg : ∀ n ∈ J, |g n| ≤ 1) :
    (∑ m ∈ I, f m * ∑ n ∈ partners A B m J, g n) ^ 2 ≤
      I.card * ((∑ m ∈ I, ((partners A B m J).card : ℝ)) +
        2 * ∑ h ∈ Icc 1 H, lagSum I J A B h g) := by
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have h₁ : (∑ m ∈ I, f m ^ 2) ≤ I.card := by
    simpa using sum_le_sum (s := I) (fun m hm =>
      (sq_le_one_iff_abs_le_one (a := f m)).mpr (hf m hm))
  refine (mul_le_mul_of_nonneg_right h₁ (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [partner_moment hw]
  refine add_le_add_left (sum_le_sum fun m _ => ?_) _
  simpa using sum_le_sum (s := partners A B m J) (fun n hn =>
    (sq_le_one_iff_abs_le_one (a := g n)).mpr (hg n (mem_filter.mp hn).1))

end LegendreConjecture.Erdos385.Transfer
