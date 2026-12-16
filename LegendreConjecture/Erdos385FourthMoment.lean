module

public import LegendreConjecture.Erdos385Sampling
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fourth moment controlled by near coincidences of pair sums -/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Reciprocal

open Finset

variable {ι κ : Type*}

def nearCount (L : Finset κ) (w : κ → ℝ) : ℕ :=
  ∑ l ∈ L, #{k ∈ L | |w k - w l| ≤ 1}

private theorem energy_le {L : Finset κ} {w : κ → ℝ} {B : ℝ} {J : ℕ}
    (hw : ∀ l ∈ L, 0 ≤ w l ∧ w l < J) :
    binEnergy L (fun l => ⌊w l⌋₊) (fun _ => B) J ≤ B ^ 2 * nearCount L w := by
  classical
  let n (l : κ) := ⌊w l⌋₊
  let c (j : ℕ) := #{l ∈ L | n l = j}
  have hm : ∀ l ∈ L, n l ∈ range J :=
    fun l hl => mem_range.mpr (Nat.floor_lt (hw l hl).1 |>.mpr (hw l hl).2)
  have he : binEnergy L n (fun _ => B) J = B ^ 2 * ∑ l ∈ L, (c (n l) : ℝ) := by
    rw [← sum_fiberwise_of_maps_to hm (fun l => (c (n l) : ℝ)), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h : (∑ l ∈ L with n l = j, (c (n l) : ℝ)) =
        ∑ _l ∈ L with n _l = j, (c j : ℝ) :=
      sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2]
    rw [h]
    simp only [binMass, sum_const, nsmul_eq_mul, c]
    ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [nearCount, Nat.cast_sum]
  refine sum_le_sum fun l hl => Nat.cast_le.mpr (card_le_card ?_)
  intro k hk
  obtain ⟨hk, heq⟩ := mem_filter.mp hk
  have eq : (⌊w k⌋₊ : ℝ) = ⌊w l⌋₊ := by exact_mod_cast heq
  exact mem_filter.mpr ⟨hk, abs_le.mpr (by
    constructor <;> linarith [Nat.floor_le (hw l hl).1, Nat.floor_le (hw k hk).1,
      Nat.lt_floor_add_one (w k), Nat.lt_floor_add_one (w l)])⟩

theorem sampling_nearCount {S : Finset ι} {L : Finset κ}
    {y : ι → ℝ} {w : κ → ℝ} {b : κ → ℂ} {B : ℝ} {J M : ℕ}
    (hM : 1 ≤ M)
    (hs : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ∀ j : ℤ, 1 ≤ (M : ℝ) * |y i - y k - j|)
    (hy : ∀ i ∈ S, |y i| ≤ 1)
    (hw : ∀ l ∈ L, 0 ≤ w l ∧ w l < J) (hb : ∀ l ∈ L, ‖b l‖ ≤ B) :
    (∑ i ∈ S, ‖∑ l ∈ L, b l * wave (y i * w l)‖ ^ 2) ≤
      (1 + 2 * Real.pi)^2 * (B^2 * nearCount L w *
        (J + (M : ℝ) * (1 + Real.log M))) := by
  let t (l : κ) := w l - ⌊w l⌋₊
  have ht (l : κ) (hl : l ∈ L) : t l ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (hw l hl).1), by
      dsimp [t]
      linarith [Nat.lt_floor_add_one (w l)]⟩
  have hg : 0 ≤ (J : ℝ) + (M : ℝ) * (1 + Real.log M) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hM)
    positivity
  have hm (l : κ) (hl : l ∈ L) : ⌊w l⌋₊ ∈ range J :=
    mem_range.mpr ((Nat.floor_lt (hw l hl).1).mpr (hw l hl).2)
  have h := sample_square (gramBound_of_spacing J hs) hg hy hm
    (B := fun _ => B) hb ht
  simp only [t, add_sub_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (energy_le hw) hg) (sq_nonneg _))

def pairFreq (w : κ → ℝ) (l : κ × κ) : ℝ := w l.1 + w l.2

theorem sample_fourth {S : Finset ι} {L : Finset κ}
    {y : ι → ℝ} {w : κ → ℝ} {b : κ → ℂ} {B : ℝ} {J M : ℕ}
    (hM : 1 ≤ M)
    (hs : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ∀ j : ℤ, 1 ≤ (M : ℝ) * |y i - y k - j|)
    (hy : ∀ i ∈ S, |y i| ≤ 1)
    (hw : ∀ l ∈ L, 0 ≤ w l ∧ 2 * w l < J) (hb : ∀ l ∈ L, ‖b l‖ ≤ B) :
    (∑ i ∈ S, ‖∑ l ∈ L, b l * wave (y i * w l)‖ ^ 4) ≤
      (1 + 2 * Real.pi)^2 * (B^4 * nearCount (L ×ˢ L) (pairFreq w) *
        (J + (M : ℝ) * (1 + Real.log M))) := by
  let c (l : κ × κ) := b l.1 * b l.2
  have hc (l) (hl : l ∈ L ×ˢ L) : ‖c l‖ ≤ B^2 := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp hl
    unfold c
    rw [norm_mul, sq]
    exact mul_le_mul (hb _ h₁) (hb _ h₂) (norm_nonneg _) ((norm_nonneg _).trans (hb _ h₁))
  have hp (l) (hl : l ∈ L ×ˢ L) : 0 ≤ pairFreq w l ∧ pairFreq w l < J := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp hl
    exact ⟨add_nonneg (hw _ h₁).1 (hw _ h₂).1, by
      unfold pairFreq
      linarith [(hw _ h₁).2, (hw _ h₂).2]⟩
  rw [show B ^ 4 = (B ^ 2) ^ 2 by ring]
  refine le_trans ?_ (sampling_nearCount hM hs hy hp hc)
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [show 4 = 2 * 2 from rfl, pow_mul, ← norm_pow]
  congr 2
  rw [sq, sum_mul_sum, sum_product]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  simp only [pairFreq, c, mul_add, wave_add]
  ring

end LegendreConjecture.Erdos385.Reciprocal
