module

public import LegendreConjecture.Erdos385Reciprocal
import all LegendreConjecture.Erdos385LargeSieve
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sampling a finite exponential sum with arbitrary real frequencies

Group frequencies into unit bins after rescaling. The integer frequencies
are estimated by the geometric Gram matrix. Moving each frequency inside
its bin costs a constant, proved by finite summation over the offsets.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Reciprocal

open Finset

variable {ι κ : Type*}

def samples (S : Finset ι) (L : Finset κ) (y : ι → ℝ) (w : κ → ℝ)
    (a : ι → ℂ) (b : κ → ℂ) : ℂ :=
  ∑ l ∈ L, b l * ∑ i ∈ S, a i * wave (y i * w l)

def binMass (L : Finset κ) (n : κ → ℕ) (B : κ → ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ L with n l = j, B l

def binEnergy (L : Finset κ) (n : κ → ℕ) (B : κ → ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ range J, binMass L n B j ^ 2

def GramBound (S : Finset ι) (y : ι → ℝ) (J : ℕ) (G : ℝ) : Prop :=
  ∀ i ∈ S, (∑ k ∈ S, ‖∑ j ∈ range J,
    wave (y i) ^ j * star (wave (y k) ^ j)‖) ≤ G

private theorem wave_mul_nat (x : ℝ) (j : ℕ) : wave (x * j) = wave x ^ j := by
  induction j with
  | zero => simp [wave]
  | succ j ih => rw [Nat.cast_succ, mul_add, mul_one, wave_add, ih, pow_succ]

private theorem sample_integers {S : Finset ι} {L : Finset κ} {y : ι → ℝ}
    {n : κ → ℕ} {B : κ → ℝ} {J : ℕ} {G C : ℝ}
    (hg : GramBound S y J G) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hn : ∀ l ∈ L, n l ∈ range J) {a a' : ι → ℂ} {b : κ → ℂ}
    (ha : ∀ i ∈ S, ‖a' i‖ ≤ C * ‖a i‖)
    (hb : ∀ l ∈ L, ‖b l‖ ≤ B l) :
    ‖samples S L y (fun l => n l) a' b‖ ≤
      C * √(binEnergy L n B J * (G * ∑ i ∈ S, ‖a i‖ ^ 2)) := by
  let z (j : ℕ) := ∑ i ∈ S, a' i * wave (y i) ^ j
  have he : samples S L y (fun l => n l) a' b =
      ∑ j ∈ range J, (∑ l ∈ L with n l = j, b l) * z j := by
    unfold samples
    rw [← sum_fiberwise_of_maps_to hn]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun l hl => ?_
    simp only [z, (mem_filter.mp hl).2, wave_mul_nat]
  have hz : (∑ j ∈ range J, ‖z j‖ ^ 2) ≤ G * (C^2 * ∑ i ∈ S, ‖a i‖ ^ 2) := by
    refine (sum_norm_sq_le_of_rows (range J) S (fun i => wave (y i)) a' G hg).trans ?_
    rw [mul_sum (a := C^2)]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
      (pow_le_pow_left₀ (norm_nonneg _) (ha _ hi) 2).trans_eq (mul_pow _ _ _)) hG
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have h' : 0 ≤ binEnergy L n B J := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ j ∈ range J, binMass L n B j * ‖z j‖ := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
        (sum_le_sum fun l hl => hb _ (mem_filter.mp hl).1)) (norm_nonneg _)
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ((mul_le_mul_of_nonneg_left hz h').trans_eq ?_)
      rw [mul_pow C, Real.sq_sqrt (by positivity)]
      unfold binEnergy
      ring

private theorem wave_lipschitz {y v u : ℝ} (hy : |y| ≤ 1) (h : v ≤ u) :
    ‖wave (y * u) - wave (y * v)‖ ≤ 2 * Real.pi * (u - v) := by
  have he : wave (y * u) - wave (y * v) =
      (wave (y * (u - v)) - 1) * wave (y * v) := by
    rw [mul_sub, sub_mul, ← wave_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, norm_wave, mul_one]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (y * (u - v)))).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_mul,
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sub_nonneg.mpr h) hy) (by positivity)

private theorem sample_fractional {S : Finset ι} {L : Finset κ} {y : ι → ℝ}
    {n : κ → ℕ} {B : κ → ℝ} {J : ℕ} {G : ℝ} {a : ι → ℂ} {b : κ → ℂ}
    (hg : GramBound S y J G) (hG : 0 ≤ G) (hy : ∀ i ∈ S, |y i| ≤ 1)
    (hn : ∀ l ∈ L, n l ∈ range J) (hb : ∀ l ∈ L, ‖b l‖ ≤ B l)
    (T : Finset ℝ) (t : κ → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hT : ∀ s ∈ T, 0 < s ∧ s ≤ u) (ht : ∀ l ∈ L, t l = 0 ∨ t l ∈ T) :
    ‖samples S L y (fun l => n l + t l) a b‖ ≤
      (1 + 2 * Real.pi * u) * √(binEnergy L n B J * (G * ∑ i ∈ S, ‖a i‖ ^ 2)) := by
  induction T using Finset.strongInductionOn generalizing t u with
  | _ T ih =>
    by_cases h : T.Nonempty
    · let r := T.max' h
      have hr : r ∈ T := max'_mem _ _
      let U := T.erase r
      let W := insert (0 : ℝ) U
      have hz : 0 ∈ W := mem_insert_self _ _
      have hw : W.Nonempty := ⟨0, hz⟩
      let s := W.max' hw
      have hs : s ∈ W := max'_mem _ _
      have hsr : s ≤ r := by
        rcases mem_insert.mp hs with hs | hs
        · exact hs.le.trans (hT r hr).1.le
        · exact le_max' _ _ (mem_erase.mp hs).2
      let t' (l : κ) := if t l = r then s else t l
      have hi := ih U (erase_ssubset hr) t' s (le_max' _ _ hz)
        (fun v hv => ⟨(hT v (mem_erase.mp hv).2).1, le_max' _ _ (mem_insert_of_mem hv)⟩)
        (by
          intro l hl
          dsimp [t']
          split
          · exact mem_insert.mp hs
          · next hne => exact (ht l hl).imp_right fun hl' => mem_erase.mpr ⟨hne, hl'⟩)
      let a' (i : ι) := a i * (wave (y i * r) - wave (y i * s))
      let b' (l : κ) := if t l = r then b l else 0
      have ha' : ∀ i ∈ S, ‖a' i‖ ≤ 2 * Real.pi * (r - s) * ‖a i‖ := by
        intro i hii
        unfold a'
        rw [norm_mul, mul_comm ‖a i‖]
        exact mul_le_mul_of_nonneg_right (wave_lipschitz (hy i hii) hsr) (norm_nonneg _)
      have hb' : ∀ l ∈ L, ‖b' l‖ ≤ B l := by
        intro l hl
        exact le_trans (by simp only [b']; split <;> simp) (hb l hl)
      have he : samples S L y (fun l => n l + t l) a b =
          samples S L y (fun l => n l + t' l) a b +
          samples S L y (fun l => n l) a' b' := by
        unfold samples
        rw [← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        by_cases hl : t l = r
        · simp only [b', t', hl, ite_true, ← mul_add, ← sum_add_distrib]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          simp only [a', mul_add, wave_add]
          ring
        · simp [b', t', hl]
      rw [he]
      have hd := sample_integers hg hG
        (mul_nonneg (by positivity) (sub_nonneg.mpr hsr)) hn ha' hb'
      refine (norm_add_le _ _).trans ((add_le_add hi hd).trans ?_)
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left (hT r hr).2 Real.pi_pos.le]
    · have he : samples S L y (fun l => n l + t l) a b =
          samples S L y (fun l => n l) a b := by
        refine sum_congr rfl fun l hl => ?_
        simp only [(ht l hl).resolve_right fun hl' => h ⟨_, hl'⟩, add_zero]
      rw [he]
      exact sample_integers hg hG (by positivity) hn (a := a)
        (fun i _ => le_mul_of_one_le_left (norm_nonneg _) (by
          rw [le_add_iff_nonneg_right]
          positivity)) hb

theorem sample_square {S : Finset ι} {L : Finset κ} {y : ι → ℝ}
    {n : κ → ℕ} {B : κ → ℝ} {J : ℕ} {G : ℝ} {b : κ → ℂ} {t : κ → ℝ}
    (hg : GramBound S y J G) (hG : 0 ≤ G) (hy : ∀ i ∈ S, |y i| ≤ 1)
    (hn : ∀ l ∈ L, n l ∈ range J) (hb : ∀ l ∈ L, ‖b l‖ ≤ B l)
    (ht : ∀ l ∈ L, t l ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ S, ‖∑ l ∈ L, b l * wave (y i * (n l + t l))‖ ^ 2) ≤
      (1 + 2 * Real.pi)^2 * (binEnergy L n B J * G) := by
  classical
  let T := (L.image t).erase 0
  let z (i : ι) := ∑ l ∈ L, b l * wave (y i * (n l + t l))
  let A := ∑ i ∈ S, ‖z i‖ ^ 2
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have he : samples S L y (fun l => n l + t l) (fun i => star (z i)) b = (A : ℂ) := by
    unfold samples A
    simp only [mul_sum, Complex.ofReal_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
    unfold z
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by rw [Complex.star_def]; ring
  have hT : ∀ s ∈ T, 0 < s ∧ s ≤ 1 := by
    intro s hs
    obtain ⟨hne, h⟩ := mem_erase.mp hs
    obtain ⟨l, hl, rfl⟩ := mem_image.mp h
    exact ⟨lt_of_le_of_ne (ht l hl).1 hne.symm, (ht l hl).2⟩
  have h := sample_fractional (a := fun i => star (z i)) hg hG hy hn hb T t 1
    zero_le_one hT (fun l hl => or_iff_not_imp_left.mpr fun h =>
      mem_erase.mpr ⟨h, mem_image_of_mem t hl⟩)
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA, mul_one] at h
  simp only [norm_star] at h
  have hb₀ : 0 ≤ binEnergy L n B J := sum_nonneg fun _ _ => sq_nonneg _
  change A ≤ _
  rcases hA.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    positivity
  have h' := pow_le_pow_left₀ hA h 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hb₀ (mul_nonneg hG hA))] at h'
  apply le_of_mul_le_mul_right _ h₀
  rw [← sq]
  exact h'.trans_eq (by ring)

theorem gramBound_of_spacing {S : Finset ι} {y : ι → ℝ} {M : ℕ} (J : ℕ)
    (hs : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ∀ j : ℤ, 1 ≤ (M : ℝ) * |y i - y k - j|) :
    GramBound S y J (J + (M : ℝ) * (1 + Real.log M)) := by
  intro i hi
  have h := spaced_row_bound M 0 J S y hs i hi
  have hw (x : ℝ) : wave x = phase x := (phase_eq_exp x).symm
  simpa only [zero_add, Nat.Ico_zero_eq_range, hw, pow_mul_star_pow] using h

end LegendreConjecture.Erdos385.Reciprocal
