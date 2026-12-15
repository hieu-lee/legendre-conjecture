module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

open scoped BigOperators

namespace LegendreConjecture.Erdos385

@[expose] public noncomputable section

def fareyPhase (x : ℕ × ℕ) (t : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * x.1 * t / x.2)

def FareyLargeSieve : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (R a L : ℕ) (S : Finset (ℕ × ℕ)) (b : ℕ × ℕ → ℂ), 1 ≤ R →
      (∀ x ∈ S, 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R ∧ Nat.Coprime x.1 x.2) →
      (∑ t ∈ Finset.Ico a (a + L), ‖∑ x ∈ S, b x * fareyPhase x t‖ ^ 2) ≤
        C * ((L : ℝ) + (R : ℝ) ^ 2 * (1 + Real.log R)) * ∑ x ∈ S, ‖b x‖ ^ 2

end

private noncomputable def frequency (x : ℕ × ℕ) : ℝ := (x.1 : ℝ) / x.2

private theorem frequency_mem {x : ℕ × ℕ} (hp : 0 < x.1) (hq : x.1 < x.2) :
    0 < frequency x ∧ frequency x < 1 := by
  have hq' : (0 : ℝ) < x.2 := by exact_mod_cast hp.trans hq
  exact ⟨div_pos (by exact_mod_cast hp) hq', (div_lt_one hq').2 (by exact_mod_cast hq)⟩

private theorem frequency_ne {x y : ℕ × ℕ}
    (hx : 0 < x.2) (hy : 0 < y.2) (cx : x.1.Coprime x.2) (cy : y.1.Coprime y.2)
    (hxy : x ≠ y) : frequency x ≠ frequency y := by
  intro h
  have hx' : (x.2 : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y.2 : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have hm : x.1 * y.2 = y.1 * x.2 := by
    exact_mod_cast (div_eq_div_iff hx' hy').mp h
  have hq : x.2 = y.2 := dvd_antisymm
    (cx.symm.dvd_of_dvd_mul_left (by rw [hm]; exact dvd_mul_left x.2 y.1))
    (cy.symm.dvd_of_dvd_mul_left (by rw [← hm]; exact dvd_mul_left y.2 x.1))
  have hp : x.1 = y.1 := by
    rw [← hq] at hm
    exact Nat.eq_of_mul_eq_mul_right hx hm
  exact hxy (Prod.ext hp hq)

-- Multiplying any translate of a nonzero frequency difference by the denominator
-- product gives a nonzero integer.
private theorem farey_spacing {R : ℕ} {x y : ℕ × ℕ}
    (hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R ∧ Nat.Coprime x.1 x.2)
    (hy : 0 < y.1 ∧ y.1 < y.2 ∧ y.2 ≤ R ∧ Nat.Coprime y.1 y.2)
    (hxy : x ≠ y) (k : ℤ) :
    1 ≤ (R : ℝ) ^ 2 * |frequency x - frequency y - (k : ℝ)| := by
  have hxp : 0 < x.2 := hx.1.trans hx.2.1
  have hyp : 0 < y.2 := hy.1.trans hy.2.1
  have hx' : (0 : ℝ) < x.2 := by exact_mod_cast hxp
  have hy' : (0 : ℝ) < y.2 := by exact_mod_cast hyp
  have h₁ := frequency_mem hx.1 hx.2.1
  have h₂ := frequency_mem hy.1 hy.2.1
  have hd : frequency x - frequency y - (k : ℝ) ≠ 0 := by
    intro h
    have hbelow : (k : ℝ) < 1 := by linarith [h₁.2, h₂.1]
    have habove : (-1 : ℝ) < k := by linarith [h₁.1, h₂.2]
    have hk : k = 0 := by
      have hb : k < 1 := by exact_mod_cast hbelow
      have ha : -1 < k := by exact_mod_cast habove
      omega
    apply frequency_ne hxp hyp hx.2.2.2 hy.2.2.2 hxy
    simpa [hk, sub_eq_zero] using h
  let d : ℤ := (x.1 : ℤ) * y.2 - (y.1 : ℤ) * x.2 - k * (x.2 : ℤ) * y.2
  have he : (x.2 : ℝ) * y.2 * (frequency x - frequency y - (k : ℝ)) = (d : ℝ) := by
    push_cast [d]
    unfold frequency
    field_simp
  have hd' : d ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at he
    exact (mul_ne_zero (mul_ne_zero hx'.ne' hy'.ne') hd) he
  have hbound : (x.2 : ℝ) * y.2 ≤ (R : ℝ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast hx.2.2.1) (by exact_mod_cast hy.2.2.1)
      hy'.le (Nat.cast_nonneg R)
  calc
    1 ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd'
    _ = (x.2 : ℝ) * y.2 * |frequency x - frequency y - (k : ℝ)| := by
      rw [← he, abs_mul, abs_of_pos (mul_pos hx' hy')]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (abs_nonneg _)

-- A mesh of width 1/N puts at most one point in each bin. The bin's
-- left endpoint bounds the reciprocal of its point.
private theorem sum_inv_of_spacing {ι : Type*} (S : Finset ι) (N : ℕ) (u : ι → ℝ)
    (hmem : ∀ i ∈ S, 1 ≤ (N : ℝ) * u i ∧ u i < 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ (N : ℝ) * |u i - u j|) :
    (∑ i ∈ S, (u i)⁻¹) ≤ (N : ℝ) * (1 + Real.log N) := by
  classical
  let bin (i : ι) := ⌊(N : ℝ) * u i⌋₊
  have hbin₁ (i : ι) (hi : i ∈ S) : 1 ≤ bin i := Nat.floor_pos.mpr (hmem i hi).1
  have hpos (i : ι) (hi : i ∈ S) : 0 < (N : ℝ) * u i :=
    zero_lt_one.trans_le (hmem i hi).1
  have hbin (i : ι) (hi : i ∈ S) : bin i ∈ Finset.Icc 1 N := by
    refine Finset.mem_Icc.mpr ⟨hbin₁ i hi, ?_⟩
    apply Nat.floor_le_of_le
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hmem i hi).2.le (Nat.cast_nonneg N)
  have hinj : Set.InjOn bin ↑S := by
    intro i hi j hj hij
    by_contra hne
    have h := hsep i hi j hj hne
    have hli := Nat.floor_le (hpos i hi).le
    have hlj := Nat.floor_le (hpos j hj).le
    have hui := Nat.lt_floor_add_one ((N : ℝ) * u i)
    have huj := Nat.lt_floor_add_one ((N : ℝ) * u j)
    change (bin i : ℝ) ≤ (N : ℝ) * u i at hli
    change (bin j : ℝ) ≤ (N : ℝ) * u j at hlj
    change (N : ℝ) * u i < (bin i : ℝ) + 1 at hui
    change (N : ℝ) * u j < (bin j : ℝ) + 1 at huj
    rw [hij] at hli hui
    have he : |(N : ℝ) * u i - (N : ℝ) * u j| = (N : ℝ) * |u i - u j| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    rw [← he] at h
    exact (not_lt_of_ge h) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hcast : (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) ≤ 1 + Real.log N := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log N
  calc
    (∑ i ∈ S, (u i)⁻¹) ≤ ∑ i ∈ S, (N : ℝ) * (bin i : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      have hui : 0 < u i := pos_of_mul_pos_right (hpos i hi) (Nat.cast_nonneg N)
      have hbi : (0 : ℝ) < bin i := by exact_mod_cast (hbin₁ i hi : 0 < bin i)
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hui hbi, one_mul]
      exact Nat.floor_le (hpos i hi).le
    _ = (N : ℝ) * ∑ n ∈ S.image bin, (n : ℝ)⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hbin)
          (fun n _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))) (Nat.cast_nonneg N)
    _ ≤ _ := mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg N)

private noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem phase_conj (x : ℝ) : star (phase x) = phase (-x) := by
  simp only [phase, ← Complex.exp_conj, Complex.star_def, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

private theorem phase_periodic (x : ℝ) : phase (Int.fract x) = phase x := by
  nth_rw 2 [← Int.fract_add_floor x]
  rw [phase_add]
  have : phase (⌊x⌋ : ℝ) = 1 := by
    rw [phase, Complex.ofReal_intCast, mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [this, mul_one]

private theorem phase_eq_exp (x : ℝ) :
    phase x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold phase
  congr 1
  push_cast
  ring

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase_eq_exp, Complex.norm_exp_I_mul_ofReal]

private theorem fareyPhase_eq_pow (x : ℕ × ℕ) (t : ℕ) :
    fareyPhase x t = phase (frequency x) ^ t := by
  rw [fareyPhase, phase, ← Complex.exp_nat_mul, frequency, Complex.ofReal_div]
  push_cast
  congr 1
  ring

private theorem pow_mul_star_pow (x y : ℝ) (t : ℕ) :
    phase x ^ t * star (phase y ^ t) = phase (x - y) ^ t := by
  have h : star (phase y ^ t) = star (phase y) ^ t := by
    simp only [Complex.star_def, map_pow]
  rw [h, phase_conj, ← mul_pow, ← phase_add, sub_eq_add_neg]

private theorem norm_sum_phase_pow_le (a L : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ‖∑ t ∈ Finset.Ico a (a + L), phase u ^ t‖ ≤ (u⁻¹ + (1 - u)⁻¹) / 2 := by
  have hsin (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) : 2 * v ≤ Real.sin (Real.pi * v) := by
    convert Real.le_sin_mul (x := 2 * v) (by positivity) (by linarith) using 2; ring
  have hs : 2 * min u (1 - u) ≤ Real.sin (Real.pi * u) := by
    by_cases h : u ≤ 1 - u
    · rw [min_eq_left h]
      exact hsin u hu.le (by linarith)
    · rw [min_eq_right (le_of_not_ge h)]
      have he : Real.pi * (1 - u) = Real.pi - Real.pi * u := by ring
      simpa only [he, Real.sin_pi_sub] using hsin (1 - u) (by linarith) (by linarith)
  have hm : 0 < min u (1 - u) := lt_min hu (by linarith)
  have hn : 4 * min u (1 - u) ≤ ‖phase u - 1‖ := by
    rw [phase_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      show 2 * Real.pi * u / 2 = Real.pi * u by ring]
    exact (by linarith : 4 * min u (1 - u) ≤ 2 * Real.sin (Real.pi * u)) |>.trans (le_abs_self _)
  have hk := congrArg norm (geom_sum_Ico_mul (phase u) (m := a) (n := a + L) (by omega))
  rw [norm_mul] at hk
  have ht : ‖phase u ^ (a + L) - phase u ^ a‖ ≤ 2 := by
    simpa only [norm_pow, norm_phase, one_pow, one_add_one_eq_two]
      using norm_sub_le (phase u ^ (a + L)) (phase u ^ a)
  have hb : ‖∑ t ∈ Finset.Ico a (a + L), phase u ^ t‖ * (4 * min u (1 - u)) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans (hk.trans_le ht)
  calc
    _ ≤ 2 / (4 * min u (1 - u)) := (le_div_iff₀ (by positivity)).2 hb
    _ = (min u (1 - u))⁻¹ / 2 := by ring
    _ ≤ _ := by
      gcongr
      rcases le_total u (1 - u) with h | h
      · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)

private theorem sum_norm_sq_le_of_rows {ι : Type*} (T : Finset ℕ) (S : Finset ι)
    (w b : ι → ℂ) (M : ℝ)
    (hrow : ∀ x ∈ S, (∑ y ∈ S, ‖∑ t ∈ T, w x ^ t * star (w y ^ t)‖) ≤ M) :
    (∑ t ∈ T, ‖∑ x ∈ S, b x * w x ^ t‖ ^ 2) ≤ M * ∑ x ∈ S, ‖b x‖ ^ 2 := by
  let K (x y : ι) : ℂ := ∑ t ∈ T, w x ^ t * star (w y ^ t)
  have hsym (x y : ι) : ‖K y x‖ = ‖K x y‖ := by
    have h : K y x = star (K x y) := by
      unfold K
      simp only [Complex.star_def, map_sum, map_mul]
      apply Finset.sum_congr rfl
      intro t _
      simp only [← Complex.star_def, star_star, mul_comm]
    rw [h, Complex.star_def, Complex.norm_conj]
  have hgram : ((∑ t ∈ T, ‖∑ x ∈ S, b x * w x ^ t‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, b x * star (b y) * K x y := by
    push_cast
    simp_rw [K, ← Complex.mul_conj', Complex.star_def, map_sum, Finset.sum_mul,
      Finset.mul_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  have hswap : (∑ x ∈ S, ∑ y ∈ S, ‖K x y‖ * ‖b y‖ ^ 2) =
      ∑ x ∈ S, ∑ y ∈ S, ‖K x y‖ * ‖b x‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hsym x y]
  calc
    _ = ‖((∑ t ∈ T, ‖∑ x ∈ S, b x * w x ^ t‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_of_nonneg (by positivity)]
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, ‖K x y‖ * (‖b x‖ * ‖b y‖) := by
      rw [hgram]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      simp only [norm_mul, Complex.star_def, Complex.norm_conj, mul_comm (‖b x‖ * ‖b y‖), le_refl]
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, (‖K x y‖ * ‖b x‖ ^ 2 + ‖K x y‖ * ‖b y‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      rw [← mul_add, mul_div_assoc]
      gcongr
      nlinarith [sq_nonneg (‖b x‖ - ‖b y‖)]
    _ = ∑ x ∈ S, ∑ y ∈ S, ‖K x y‖ * ‖b x‖ ^ 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, hswap, add_self_div_two]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x hx
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hrow x hx) (sq_nonneg _)

private theorem farey_row_bound (R a L : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ x ∈ S, 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R ∧ Nat.Coprime x.1 x.2)
    (x : ℕ × ℕ) (hx : x ∈ S) :
    (∑ y ∈ S, ‖∑ t ∈ Finset.Ico a (a + L), phase (frequency x - frequency y) ^ t‖) ≤
      (L : ℝ) + (R : ℝ) ^ 2 * (1 + Real.log ((R : ℝ) ^ 2)) := by
  let u (y : ℕ × ℕ) := Int.fract (frequency x - frequency y)
  let N := R ^ 2
  have hN : (N : ℝ) = (R : ℝ) ^ 2 := by dsimp [N]; push_cast; rfl
  have hmem (y : ℕ × ℕ) (hy : y ∈ S.erase x) :
      1 ≤ (N : ℝ) * u y ∧ 1 ≤ (N : ℝ) * (1 - u y) := by
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    have h := farey_spacing (hS x hx) (hS y hy) hne.symm
    have hu₀ : 0 ≤ u y := Int.fract_nonneg _
    have hu₁ : u y < 1 := Int.fract_lt_one _
    constructor
    · have hd := h ⌊frequency x - frequency y⌋
      change 1 ≤ (R : ℝ) ^ 2 * |u y| at hd
      simpa only [hN, abs_of_nonneg hu₀] using hd
    · have he : frequency x - frequency y - (↑(⌊frequency x - frequency y⌋ + 1) : ℝ) =
          -(1 - u y) := by
        simp only [u, Int.fract, Int.cast_add, Int.cast_one]
        ring
      simpa only [hN, he, abs_neg, abs_of_nonneg (sub_nonneg.mpr hu₁.le)] using
        h (⌊frequency x - frequency y⌋ + 1)
  have hsep (y : ℕ × ℕ) (hy : y ∈ S.erase x) (z : ℕ × ℕ) (hz : z ∈ S.erase x)
      (hyz : y ≠ z) : 1 ≤ (N : ℝ) * |u y - u z| := by
    have he : frequency z - frequency y -
        (↑(⌊frequency x - frequency y⌋ - ⌊frequency x - frequency z⌋) : ℝ) =
          u y - u z := by
      simp only [u, Int.fract, Int.cast_sub]
      ring
    simpa only [hN, he] using
      farey_spacing (hS z (Finset.mem_of_mem_erase hz)) (hS y (Finset.mem_of_mem_erase hy))
        hyz.symm (⌊frequency x - frequency y⌋ - ⌊frequency x - frequency z⌋)
  have hpositive (y : ℕ × ℕ) (hy : y ∈ S.erase x) : 0 < u y :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (hmem y hy).1) (Nat.cast_nonneg N)
  have hleft := sum_inv_of_spacing (S.erase x) N u
    (fun y hy ↦ ⟨(hmem y hy).1, Int.fract_lt_one _⟩) hsep
  have hright := sum_inv_of_spacing (S.erase x) N (fun y ↦ 1 - u y)
    (fun y hy ↦ ⟨(hmem y hy).2, by linarith [hpositive y hy]⟩) (by
      intro y hy z hz hyz
      rw [show 1 - u y - (1 - u z) = -(u y - u z) by ring, abs_neg]
      exact hsep y hy z hz hyz)
  have hoff : (∑ y ∈ S.erase x, ‖∑ t ∈ Finset.Ico a (a + L),
      phase (frequency x - frequency y) ^ t‖) ≤ (N : ℝ) * (1 + Real.log N) := by
    calc
      _ ≤ ∑ y ∈ S.erase x, ((u y)⁻¹ + (1 - u y)⁻¹) / 2 := by
        apply Finset.sum_le_sum
        intro y hy
        simpa only [u, phase_periodic] using
          norm_sum_phase_pow_le a L (hpositive y hy) (Int.fract_lt_one _)
      _ ≤ _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        linarith
  have hdiag : ‖∑ t ∈ Finset.Ico a (a + L), phase (frequency x - frequency x) ^ t‖ =
      (L : ℝ) := by
    simp [phase, Nat.card_Ico]
  rw [← Finset.sum_erase_add S _ hx, hdiag, ← hN, add_comm (L : ℝ)]
  exact add_le_add_left hoff _

/-- The finite large sieve for reduced Farey frequencies on any interval of naturals. -/
public theorem fareyLargeSieve : FareyLargeSieve := by
  refine ⟨2, by norm_num, ?_⟩
  intro R a L S b _hR hS
  simp_rw [fareyPhase_eq_pow]
  calc
    _ ≤ ((L : ℝ) + (R : ℝ) ^ 2 * (1 + Real.log ((R : ℝ) ^ 2))) *
        ∑ x ∈ S, ‖b x‖ ^ 2 := by
      apply sum_norm_sq_le_of_rows
      intro x hx
      simpa only [pow_mul_star_pow] using farey_row_bound R a L S hS x hx
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      nlinarith [sq_nonneg (R : ℝ), Nat.cast_nonneg (α := ℝ) L]

end LegendreConjecture.Erdos385
