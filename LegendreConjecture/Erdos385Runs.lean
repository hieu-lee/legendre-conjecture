module

public import LegendreConjecture.Erdos385Signs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A weighted obstruction on consecutive square cells

One choice of weights annihilates all potential factor pairs throughout a run.
The signs can be chosen to keep a family of linear discrepancies small.
These are weights on labels, so this does not produce exceptions for the primes.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Run

open Finset

/-- For a large label, the first possible block of smaller partners. -/
def block (T K r : ℕ) : ℕ := (if r < T then r else T ^ 2 / r) / (2 * K + 1)

/-- Indices of the even and odd blocks among two consecutive blocks. -/
def evenKey (T K r : ℕ) : ℕ := (block T K r + 1) / 2

def oddKey (T K r : ℕ) : ℕ := block T K r / 2

/-- A smaller label tests its own sign. A larger one tests both possible signs. -/
def weight (T K : ℕ) (σ τ : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r < T then
    1 + if block T K r % 2 = 0 then σ (evenKey T K r) else τ (oddKey T K r)
  else if r < T + K then 0
  else (1 - σ (evenKey T K r)) * (1 - τ (oddKey T K r))

private theorem partner_blocks {T K p q : ℕ} (hp : p < T) (hq : T + K ≤ q)
    (hl : T ^ 2 < p * q + p) (hu : p * q < (T + K) ^ 2) :
    block T K p = block T K q ∨ block T K p = block T K q + 1 := by
  have hq' : 0 < q := by omega
  have hs : T ^ 2 / q ≤ p := by
    have := (Nat.div_lt_iff_lt_mul hq').mpr (show T ^ 2 < (p + 1) * q by
      rw [Nat.add_mul, one_mul]
      omega)
    omega
  have ht : p ≤ T ^ 2 / q + 2 * K := by
    rw [← Nat.add_mul_div_right _ _ hq', Nat.le_div_iff_mul_le hq']
    nlinarith [Nat.mul_le_mul_left (2 * K) hq]
  have hd : 0 < 2 * K + 1 := by omega
  have h₁ := Nat.div_le_div_right (c := 2 * K + 1) hs
  have h₂ : p / (2 * K + 1) ≤ T ^ 2 / q / (2 * K + 1) + 1 := by
    rw [← Nat.add_mul_div_right _ _ hd]
    exact Nat.div_le_div_right (by omega)
  simp only [block, ite_eq_left hp, ite_eq_right (show ¬ q < T by omega)]
  omega

/-- No primality or positive margin assumption is required for the erasure. -/
theorem erase {T K p q n : ℕ} (hpq : p ≤ q) (hn : T ^ 2 ≤ n)
    (hu : n < (T + K) ^ 2) (hm : p * q < n) (hj : n < p * q + p)
    {σ τ : ℕ → ℝ} (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (ht : ∀ j, τ j = 1 ∨ τ j = -1) :
    weight T K σ τ p * weight T K σ τ q = 0 := by
  have hp' : p < T + K := by
    by_contra! h
    nlinarith [Nat.mul_le_mul h (h.trans hpq)]
  have hq : T ≤ q := by
    by_contra! h
    have hf := Nat.mul_le_mul (hpq.trans h.le) (show q + 1 ≤ T by omega)
    nlinarith
  unfold weight
  by_cases hp : p < T
  · rw [ite_eq_left hp, ite_eq_right (not_lt.mpr hq)]
    by_cases hq' : q < T + K
    · rw [ite_eq_left hq', mul_zero]
    rw [ite_eq_right hq']
    have h := partner_blocks hp (le_of_not_gt hq') (hn.trans_lt hj) (hm.trans hu)
    split
    · have he : evenKey T K p = evenKey T K q := by unfold evenKey; omega
      rw [he]
      rcases hs (evenKey T K q) with hσ | hσ <;> rw [hσ] <;> ring
    · have ho : oddKey T K p = oddKey T K q := by unfold oddKey; omega
      rw [ho]
      rcases ht (oddKey T K q) with hτ | hτ <;> rw [hτ] <;> ring
  · rw [ite_eq_right hp, ite_eq_left hp', zero_mul]

theorem weight_mem (T K r : ℕ) {σ τ : ℕ → ℝ} (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (ht : ∀ j, τ j = 1 ∨ τ j = -1) :
    weight T K σ τ r ∈ ({0, 2, 4} : Set ℝ) := by
  unfold weight
  rcases hs (evenKey T K r) with h | h <;> rcases ht (oddKey T K r) with h' | h' <;>
    rw [h, h'] <;> split_ifs <;> norm_num

/-- Squared absolute masses within fibers. The sign choices do not enter this cost. -/
def energy (P : Finset ℕ) (key : ℕ → ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ P.image key, (∑ r ∈ P with key r = j, |f r|) ^ 2

variable {ι : Type*}

private theorem choose (P : Finset ℕ) (key : ℕ → ℕ) (f : ι → ℕ → ℝ)
    (V L : ι → ℝ) (hV : ∀ i, 0 < V i) (hL : ∀ i, 0 < L i)
    (hc : ∀ S : Finset ι, ∑ i ∈ S, Real.exp (-L i) ≤ 1 / 4)
    (hE : ∀ i, energy P key (f i) ≤ V i)
    (a : ℕ → ℝ) (ha : ∀ r, |a r| ≤ 1) :
    ∃ σ : ℕ → ℝ, (∀ j, σ j = 1 ∨ σ j = -1) ∧
      ∀ i, |∑ r ∈ P, σ (key r) * (a r * f i r)| < 2 * √(L i) * √(V i) := by
  let v (i : ι) (j : ℕ) := ∑ r ∈ P with key r = j, a r * f i r
  have hv (i : ι) : ∑ j ∈ P.image key, v i j ^ 2 ≤ V i := by
    refine le_trans ?_ (hE i)
    apply sum_le_sum
    intro j _
    rw [← sq_abs (v i j)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun r _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha r)
  obtain ⟨σ, hs, hb⟩ := exists_balanced_signs (P.image key) v V L hV hL hv hc
  refine ⟨fun j => if j ∈ P.image key then σ j else 1, ?_, fun i => ?_⟩
  · intro j
    dsimp only
    split
    · exact hs.1 j ‹_›
    · exact Or.inl rfl
  have hm : ∀ r ∈ P, key r ∈ P.image key := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm]
  refine lt_of_eq_of_lt (congrArg abs ?_) (hb i)
  refine sum_congr rfl fun j hj => ?_
  unfold v
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  simp only [(mem_filter.mp hr).2, ite_eq_left hj]

private def first (T K r : ℕ) : ℝ :=
  if r < T then if block T K r % 2 = 0 then 1 else 0 else -1

private def second (T K : ℕ) (σ : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r < T then if block T K r % 2 = 0 then 0 else 1 / 2
  else (σ (evenKey T K r) - 1) / 2

/-- Simultaneous linear tests on the two outer ranges. The center is deleted
deterministically, so its full mass must be charged separately. -/
theorem exists_weights (T K : ℕ) (P : Finset ℕ) (hp : ∀ r ∈ P, r < T ∨ T + K ≤ r)
    (f : ι → ℕ → ℝ) (V L : ι → ℝ) (hV : ∀ i, 0 < V i) (hL : ∀ i, 0 < L i)
    (hc : ∀ S : Finset ι, ∑ i ∈ S, Real.exp (-L i) ≤ 1 / 4)
    (he : ∀ i, energy P (evenKey T K) (f i) ≤ V i)
    (ho : ∀ i, energy P (oddKey T K) (f i) ≤ V i) :
    ∃ w : ℕ → ℝ, (∀ r, w r ∈ ({0, 2, 4} : Set ℝ)) ∧
      (∀ p q n : ℕ, p ≤ q → T ^ 2 ≤ n → n < (T + K) ^ 2 → p * q < n →
        n < p * q + p → w p * w q = 0) ∧
      ∀ i, |∑ r ∈ P, (w r - 1) * f i r| < 6 * √(L i) * √(V i) := by
  obtain ⟨σ, hs, hb⟩ := choose P _ f V L hV hL hc he (first T K) (by
    intro r
    unfold first
    split_ifs <;> norm_num)
  obtain ⟨τ, ht, hd⟩ := choose P _ f V L hV hL hc ho (second T K σ) (by
    intro r
    unfold second
    rcases hs (evenKey T K r) with h | h <;> rw [h] <;> split_ifs <;> norm_num)
  refine ⟨weight T K σ τ, fun r => weight_mem T K r hs ht,
    fun _ _ _ h₁ h₂ h₃ h₄ h₅ => erase h₁ h₂ h₃ h₄ h₅ hs ht, fun i => ?_⟩
  have hid : (∑ r ∈ P, (weight T K σ τ r - 1) * f i r) =
      (∑ r ∈ P, σ (evenKey T K r) * (first T K r * f i r)) +
      2 * ∑ r ∈ P, τ (oddKey T K r) * (second T K σ r * f i r) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    unfold weight first second
    have := hp r hr
    split_ifs <;> first | omega | ring
  rw [hid]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith [hb i, hd i]

end LegendreConjecture.Erdos385.Run
