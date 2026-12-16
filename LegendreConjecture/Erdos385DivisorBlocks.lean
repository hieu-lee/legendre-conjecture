module

public import LegendreConjecture.Erdos385Vaughan
public import LegendreConjecture.Erdos385Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic divisor blocks for reciprocal sums -/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Reciprocal

open ArithmeticFunction Finset

def block (A : ℕ) := Ico A (2 * A)

def atProduct (a b : ℕ) (x : ℝ) (j : ℕ) : ℂ :=
  if j ∈ Ico a b then wave (x / j) else 0

def expoSum (a b : ℕ) (x : ℝ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ j ∈ Ico a b, (f j : ℂ) * wave (x / j)

def box (M K a b : ℕ) (x : ℝ) (f g : ArithmeticFunction ℝ) : ℂ :=
  ∑ k ∈ block K, ∑ m ∈ block M, (f m : ℂ) * (g k : ℂ) * atProduct a b x (m * k)

theorem box_symm (M K a b : ℕ) (x : ℝ) (f g : ArithmeticFunction ℝ) :
    box M K a b x f g = box K M a b x g f := by
  rw [box, box, sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun k _ => ?_
  rw [mul_comm (f m : ℂ), mul_comm m k]

def lower (M a k : ℕ) := max M ((a - 1) / k + 1)

def upper (M b k : ℕ) := min (2 * M) ((b - 1) / k + 1)

theorem box_mem {a b k m M : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    m ∈ Ico (lower M a k) (upper M b k) ↔ m ∈ block M ∧ m * k ∈ Ico a b := by
  simp only [mem_Ico, lower, upper, block, max_le_iff, lt_min_iff]
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hk, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hk]
  omega

theorem box_eq {M K a b : ℕ} (hK : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (x : ℝ) (f g : ArithmeticFunction ℝ) :
    box M K a b x f g = ∑ k ∈ block K, ∑ m ∈ Ico (lower M a k) (upper M b k),
      (f m : ℂ) * (g k : ℂ) * wave (x / (m * (k : ℝ))) := by
  unfold box
  refine sum_congr rfl fun k hk => ?_
  have hk' := hK.trans_le (mem_Ico.mp hk).1
  have hs : Ico (lower M a k) (upper M b k) ⊆ block M :=
    fun _ hm => ((box_mem ha hb hk').mp hm).1
  rw [← sum_subset hs (f := fun m => (f m : ℂ) * (g k : ℂ) * atProduct a b x (m * k)) (by
    intro m hm hn
    have he : m * k ∉ Ico a b := fun h => hn ((box_mem ha hb hk').mpr ⟨hm, h⟩)
    rw [atProduct, ite_eq_right he, mul_zero])]
  refine sum_congr rfl fun m hm => ?_
  rw [atProduct, ite_eq_left ((box_mem ha hb hk').mp hm).2, Nat.cast_mul]

theorem box_active {M K N a b : ℕ} (ha : N ≤ a) (hb : b ≤ 2 * N)
    {x : ℝ} {f g : ArithmeticFunction ℝ} (h : box M K a b x f g ≠ 0) :
    N < 4 * (M * K) ∧ M * K < 2 * N ∧
    (∃ m ∈ block M, f m ≠ 0) ∧ ∃ k ∈ block K, g k ≠ 0 := by
  obtain ⟨k, hk, hk'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨m, hm, hmk⟩ := exists_ne_zero_of_sum_ne_zero hk'
  obtain ⟨hd, hw⟩ := mul_ne_zero_iff.mp hmk
  obtain ⟨hm', hk'⟩ := mul_ne_zero_iff.mp hd
  have hi : m * k ∈ Ico a b := by
    by_contra hn
    exact hw (ite_eq_right hn)
  have hm₁ := mem_Ico.mp hm
  have hk₁ := mem_Ico.mp hk
  have he := mem_Ico.mp hi
  refine ⟨?_, (Nat.mul_le_mul hm₁.1 hk₁.1).trans_lt (he.2.trans_le hb),
    ⟨m, hm, by exact_mod_cast hm'⟩, k, hk, by exact_mod_cast hk'⟩
  have ht := Nat.mul_lt_mul_of_lt_of_lt hm₁.2 hk₁.2
  nlinarith

private theorem split_blocks (L : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ Ico 1 (2 ^ L), f j = ∑ l ∈ range L, ∑ j ∈ block (2 ^ l), f j := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ← ih, block, pow_succ',
      sum_Ico_consecutive f (Nat.one_le_pow _ _ (by decide))
      (by have := Nat.two_pow_pos L; omega)]

private theorem divisor_pairs {L a b n : ℕ} (ha : 0 < a) (hb : b ≤ 2 ^ L)
    (hn : n ∈ Ico a b) :
    ((Ico 1 (2 ^ L) ×ˢ Ico 1 (2 ^ L)).filter (fun z => z.1 * z.2 ∈ Ico a b)).filter
      (fun z => z.1 * z.2 = n) = n.divisorsAntidiagonal := by
  ext ⟨m, k⟩
  have hn' := mem_Ico.mp hn
  simp only [mem_filter, mem_product, mem_Ico, Nat.mem_divisorsAntidiagonal]
  refine ⟨fun h => ⟨h.2, by omega⟩, fun h => ?_⟩
  obtain ⟨rfl, h₀⟩ := h
  have hm : m ≠ 0 := left_ne_zero_of_mul h₀
  have hk : k ≠ 0 := right_ne_zero_of_mul h₀
  have hp := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hk)
  have hq := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hm)
  omega

theorem expoSum_convolution {L a b : ℕ} (ha : 0 < a) (hb : b ≤ 2 ^ L)
    (x : ℝ) (f g : ArithmeticFunction ℝ) :
    expoSum a b x (f * g) =
      ∑ l ∈ range L, ∑ j ∈ range L, box (2 ^ l) (2 ^ j) a b x f g := by
  let S := Ico 1 (2 ^ L)
  let W (z : ℕ × ℕ) := (f z.1 : ℂ) * (g z.2 : ℂ) * wave (x / ((z.1 * z.2 : ℕ) : ℝ))
  let A := (S ×ˢ S).filter fun z => z.1 * z.2 ∈ Ico a b
  have hA (z : ℕ × ℕ) (hz : z ∈ A) : z.1 * z.2 ∈ Ico a b := (mem_filter.mp hz).2
  calc
    _ = ∑ z ∈ A, W z := by
      rw [← sum_fiberwise_of_maps_to hA]
      refine sum_congr rfl fun n hn => ?_
      rw [show A.filter (fun z => z.1 * z.2 = n) = n.divisorsAntidiagonal from
        divisor_pairs ha hb hn, ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun z hz => ?_
      simp only [W, (Nat.mem_divisorsAntidiagonal.mp hz).1, Complex.ofReal_mul]
    _ = ∑ m ∈ S, ∑ k ∈ S, (f m : ℂ) * (g k : ℂ) * atProduct a b x (m * k) := by
      unfold A W
      rw [sum_filter, sum_product]
      simp only [atProduct, mul_ite, mul_zero]
    _ = _ := by
      unfold S
      rw [split_blocks]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_comm, split_blocks]
      exact sum_congr rfl fun j _ => rfl

end LegendreConjecture.Erdos385.Reciprocal
