module

public import LegendreConjecture.Erdos385ShortBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reciprocal exponential sums over the von Mangoldt function

All three convolution terms use the same finite block estimate. The
hypotheses are explicit inequalities on integer scales and the phase.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Reciprocal

open Finset ArithmeticFunction Vaughan
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {N W H J M K a b : ℕ} {x : ℝ}

private theorem long_ordered (p : Parameters N W H J x) (hK : 0 < K)
    (ha : N ≤ a) (hb : b ≤ 2 * N) (hb₀ : 0 < b) (hKM : K ≤ M)
    (f g : ArithmeticFunction ℝ)
    (hf : ∀ m ≤ 4 * N, |f m| ≤ amplitude N)
    (hg : ∀ k ≤ 4 * N, |g k| ≤ amplitude N)
    (hs : ∀ k, g k ≠ 0 → W < k) :
    ‖box M K a b x f g‖ ≤ blockError N H J := by
  by_cases hn : box M K a b x f g = 0
  · rw [hn, norm_zero]
    exact blockError_nonneg _ _ _
  obtain ⟨h₁, h₂, _, k, hk, hk'⟩ := box_active ha hb hn
  have hW := (hs k hk').trans (mem_Ico.mp hk).2
  obtain ⟨hH, hM, hl, hu⟩ := p.long_block h₁ h₂ hKM hW
  have hMN : M ≤ 2 * N := (Nat.le_mul_of_pos_right M hK).trans h₂.le
  have hA := zero_le_one.trans (amplitude_ge_one N)
  have hMK : (M : ℝ) * K ≤ 2 * N := by exact_mod_cast h₂.le
  rw [box_eq hK (p.posN.trans_le ha) hb₀]
  have hsum := bilinear_reciprocal (lo := lower M a) (hi := upper M b)
    (a := fun m => (f m : ℂ)) (b := fun k => (g k : ℂ)) p.posX p.posH hH p.posJ hM hl hu
    (fun _ _ => le_max_left _ _) (fun _ _ => min_le_left _ _) hA
    (fun i hi => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hf _ (by have := mem_Ico.mp hi; omega))
    (fun i hi => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hg _ (by have := mem_Ico.mp hi; omega))
  let E := 1 / (H : ℝ) + 12 / √(J : ℝ)
  have he : 0 ≤ E := by unfold E; positivity
  calc
    _ ≤ 2 * (M * (K : ℝ)) * (amplitude N) ^ 2 * √E := by
      apply le_of_sq_le_sq _ (by positivity)
      refine hsum.trans ?_
      rw [mul_pow _ (√E), Real.sq_sqrt he]
      change 2 * (M * (K : ℝ)) ^ 2 * (amplitude N) ^ 4 * E ≤ _
      nlinarith [show 0 ≤ (M * (K : ℝ)) ^ 2 * (amplitude N) ^ 4 * E by positivity]
    _ ≤ 2 * (2 * (N : ℝ)) * (amplitude N) ^ 2 * (1 / √(J : ℝ) + √E) := by
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by
      unfold blockError E
      rw [← mul_assoc (2 : ℝ) 2 N]
      gcongr
      linarith

private theorem abs_trunc_mu (W k : ℕ) : |trunc W μ k| ≤ 1 := by
  rw [trunc_apply, intCoe_apply]
  split
  · exact_mod_cast (abs_moebius_le_one (n := k))
  · norm_num

private theorem short_support (W k : ℕ)
    (hk : (trunc W μ * trunc W vonMangoldt) k ≠ 0) : k ≤ W ^ 2 := by
  rw [ArithmeticFunction.mul_apply] at hk
  obtain ⟨⟨d, v⟩, hd, hn⟩ := exists_ne_zero_of_sum_ne_zero hk
  have he : d * v = k := (Nat.mem_divisorsAntidiagonal.mp hd).1
  rw [← he, pow_two]
  simp only [trunc_apply] at hn
  split_ifs at hn with h₁ h₂
  · exact Nat.mul_le_mul h₁ h₂
  all_goals simp at hn

private theorem abs_short (W k : ℕ) :
    |(trunc W μ * trunc W vonMangoldt) k| ≤ Real.log k := by
  rw [mul_comm (trunc W μ), ArithmeticFunction.mul_apply,
    ← ArithmeticFunction.log_apply, ← vonMangoldt_mul_zeta]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [ArithmeticFunction.mul_apply]
  apply sum_le_sum
  intro z hz
  have hz₀ := (Nat.mem_divisorsAntidiagonal.mp hz).2
  have hd : z.2 ≠ 0 := by
    have h := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rintro h'
    rw [h', mul_zero] at h
    exact hz₀ h.symm
  rw [abs_mul]
  simp only [natCoe_apply, zeta_apply_ne hd, Nat.cast_one, mul_one]
  refine (mul_le_of_le_one_right (abs_nonneg _) (abs_trunc_mu W _)).trans ?_
  rw [trunc_apply]
  split
  · rw [abs_of_nonneg vonMangoldt_nonneg]
  · rw [abs_zero]; exact vonMangoldt_nonneg

private theorem long_box (p : Parameters N W H J x) (hM : 0 < M) (hK : 0 < K)
    (ha : N ≤ a) (hb : b ≤ 2 * N) (hb₀ : 0 < b) :
    ‖box M K a b x (cofactor W) (tail W μ)‖ ≤ blockError N H J := by
  have hf (m : ℕ) (hm : m ≤ 4 * N) : |cofactor W m| ≤ amplitude N := by
    rw [abs_of_nonneg (cofactor_nonneg _ _)]
    exact (cofactor_le W _).trans (log_le_amplitude hm)
  have hg (k : ℕ) (_ : k ≤ 4 * N) : |tail W μ k| ≤ amplitude N := by
    refine le_trans ?_ (amplitude_ge_one _)
    rw [tail_apply, intCoe_apply]
    split
    · exact_mod_cast (abs_moebius_le_one (n := k))
    · norm_num
  rcases le_total K M with h | h
  · refine long_ordered p hK ha hb hb₀ h _ _ hf hg (fun k hk => ?_)
    rw [tail_apply] at hk
    exact Decidable.byContradiction fun hn => hk (ite_eq_right hn)
  · rw [box_symm]
    exact long_ordered p hM ha hb hb₀ h _ _ hg hf (fun _ ht =>
      lt_of_not_ge fun h' => ht (cofactor_zero h'))

theorem convolution_le {L : ℕ} (ha : 0 < a) (hb : b ≤ 2 ^ L) {f g : ArithmeticFunction ℝ}
    (h : ∀ M K : ℕ, 0 < M → 0 < K → ‖box M K a b x f g‖ ≤ blockError N H J) :
    ‖expoSum a b x (f * g)‖ ≤ (L : ℝ) ^ 2 * blockError N H J := by
  rw [expoSum_convolution ha hb]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range L, ∑ _j ∈ range L, blockError N H J := by
      exact sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (sum_le_sum fun j _ => h _ _ (by positivity) (by positivity))
    _ = _ := by rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; ring

/-- A uniform reciprocal bound on every partial dyadic interval. -/
theorem mangoldt_reciprocal {L : ℕ} (p : Parameters N W H J x)
    (ha : N ≤ a) (hb : b ≤ 2 * N) (hb₀ : 0 < b) (hL : b ≤ 2 ^ L) :
    ‖∑ n ∈ Ico a b, (vonMangoldt n : ℂ) * wave (x / n)‖ ≤
      3 * (L : ℝ) ^ 2 * blockError N H J := by
  let f := trunc W (μ : ArithmeticFunction ℝ)
  let g := trunc W vonMangoldt
  have h₁ := convolution_le (x := x) (p.posN.trans_le ha) hL (f := log) (g := f)
    (fun M K hM hK => short_box_le p hM hK ha hb hb₀ _ _ log_smooth
      (fun k hk => by
        unfold f at hk
        rw [trunc_apply] at hk
        have hs : k ≤ W := Decidable.byContradiction fun h => hk (ite_eq_right h)
        exact hs.trans (Nat.le_self_pow (by decide) W))
      (fun k _ => (abs_trunc_mu _ _).trans (amplitude_ge_one _)))
  have h₂ := convolution_le (x := x) (p.posN.trans_le ha) hL
    (f := (ζ : ArithmeticFunction ℝ)) (g := f * g)
    (fun M K hM hK => short_box_le p hM hK ha hb hb₀ _ _ zeta_smooth
      (short_support W) (fun k hk => (abs_short _ _).trans (log_le_amplitude hk)))
  have h₃ := convolution_le (x := x) (p.posN.trans_le ha) hL
    (fun M K hM hK => long_box p hM hK ha hb hb₀)
  have he : (∑ n ∈ Ico a b, (vonMangoldt n : ℂ) * wave (x / n)) =
      expoSum a b x (log * f) - expoSum a b x ((ζ : ArithmeticFunction ℝ) * (f * g)) +
        expoSum a b x (cofactor W * tail W μ) := by
    unfold expoSum
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hz : g n = 0 := by
      rw [show g = trunc W vonMangoldt from rfl, trunc_apply,
        ite_eq_right ((p.short.trans_le (ha.trans (mem_Ico.mp hn).1)).not_ge)]
    have hd := DFunLike.congr_fun (decomposition W W) n
    change vonMangoldt n = g n + (f * log) n - (f * g * ζ) n + (tail W μ * cofactor W) n at hd
    rw [hd, hz, zero_add, mul_comm f log, mul_comm (f * g) _, mul_comm (tail W μ) _]
    push_cast
    ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

end LegendreConjecture.Erdos385.Reciprocal
