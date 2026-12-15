module

public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite descriptions of bounded holomorphic functions on a smaller disc. -/

public section

noncomputable section
namespace LegendreConjecture.Euler

open Filter Metric Complex

private def digit (B : ℕ) (x : ℝ) : Fin (B ^ 17 + 1) :=
  Fin.ofNat _ ⌊(x + (B : ℝ) ^ 14) * B⌋₊

private theorem digit_error {B : ℕ} (hb : 2 ≤ B) {x y : ℝ} (hx : |x| ≤ (B : ℝ) ^ 14)
    (hy : |y| ≤ (B : ℝ) ^ 14) (h : digit B x = digit B y) : |x - y| ≤ 1 / (B : ℝ) := by
  have hb' : 2 ≤ (B : ℝ) := by exact_mod_cast hb
  let a := fun u : ℝ ↦ (u + (B : ℝ) ^ 14) * B
  have bounds (u : ℝ) (hu : |u| ≤ (B : ℝ) ^ 14) :
      ((digit B u).val : ℝ) ≤ a u ∧ a u < (digit B u).val + (1 : ℝ) := by
    have hn : 0 ≤ a u := mul_nonneg (by linarith [(abs_le.mp hu).1]) (by positivity)
    have hlt : ⌊a u⌋₊ < B ^ 17 + 1 := by
      rw [Nat.floor_lt hn]
      push_cast
      calc
        a u ≤ ((B : ℝ) ^ 14 + B ^ 14) * B := by unfold a; gcongr; exact (abs_le.mp hu).2
        _ ≤ (B : ℝ) ^ 17 := by
          have hs : 0 ≤ (B : ℝ) ^ 2 - 2 := by nlinarith
          linarith only [mul_nonneg (show 0 ≤ (B : ℝ) ^ 15 by positivity) hs]
        _ < _ := by linarith
    have hh : (digit B u).val = ⌊a u⌋₊ := Nat.mod_eq_of_lt hlt
    rw [hh]
    exact ⟨Nat.floor_le hn, Nat.lt_floor_add_one _⟩
  have h1 := bounds x hx
  have h2 := bounds y hy
  rw [h] at h1
  rw [le_div_iff₀ (by linarith : 0 < (B : ℝ))]
  rw [← abs_of_pos (show 0 < (B : ℝ) by linarith)]
  rw [← abs_mul, abs_le]
  dsimp [a] at h1 h2
  constructor <;> linarith

private def coeff (c : ℂ) (R : ℝ) (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * (R : ℂ) ^ j * iteratedDeriv j f c

private theorem coeff_bound {R M : ℝ} {c : ℂ} {f : ℂ → ℂ} (hr : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hu : ∀ s ∈ closedBall c R, ‖f s‖ ≤ M)
    (j : ℕ) : ‖coeff c R f j‖ ≤ M := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (hf.mono (closure_ball_subset_closedBall)).diffContOnCl
    (fun z hz ↦ hu z (sphere_subset_closedBall hz))
  simp only [coeff, norm_mul, norm_inv, norm_natCast, norm_pow, norm_real, Real.norm_eq_abs,
    abs_of_pos hr]
  have hj : (0 : ℝ) < j.factorial := by positivity
  field_simp at h ⊢
  linarith

private theorem expansion {R : ℝ} {c s : ℂ} {f : ℂ → ℂ} (hr : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hs : s ∈ ball c R) :
    HasSum (fun j ↦ coeff c R f j * ((s - c) / R) ^ j) (f s) := by
  convert hasSum_taylorSeries_on_ball (hf.mono ball_subset_closedBall) hs using 1
  funext j
  simp only [coeff, smul_eq_mul, div_pow]
  have hR : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

/-- Quantized real and imaginary parts of the normalized Taylor coefficients. -/
def encode (c : ℂ) (R : ℝ) (B d : ℕ) (f : ℂ → ℂ) :
    Fin d → Fin (B ^ 17 + 1) × Fin (B ^ 17 + 1) :=
  fun j ↦ (digit B (coeff c R f j).re, digit B (coeff c R f j).im)

/-- Agreement of the first d digits controls a whole smaller disc, including the tail. -/
theorem norm_sub_le_of_encode_eq {B d : ℕ} {R t : ℝ} {c s : ℂ} {f g : ℂ → ℂ}
    (hb : 2 ≤ B) (hr : 0 < R) (ht : 0 < t) (ht' : t < 1)
    (hd : (B : ℝ) ^ 15 * t ^ d ≤ 1) (hs : ‖s - c‖ ≤ R * t ^ 2)
    (hf : DifferentiableOn ℂ f (closedBall c R))
    (hg : DifferentiableOn ℂ g (closedBall c R))
    (hf' : ∀ z ∈ closedBall c R, ‖f z‖ ≤ (B : ℝ) ^ 14)
    (hg' : ∀ z ∈ closedBall c R, ‖g z‖ ≤ (B : ℝ) ^ 14)
    (he : encode c R B d f = encode c R B d g) :
    ‖f s - g s‖ ≤ 2 / (B : ℝ) * (1 - t)⁻¹ := by
  have hb' : (0 : ℝ) < B := by positivity
  have hz : s ∈ ball c R := mem_ball_iff_norm.mpr
    (hs.trans_lt (by nlinarith [mul_lt_mul_of_pos_left (show t ^ 2 < 1 by nlinarith) hr]))
  have hx : ‖(s - c) / (R : ℂ)‖ ≤ t ^ 2 := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_iff₀ hr]
    rwa [mul_comm (t ^ 2)]
  refine ((expansion hr hf hz).sub (expansion hr hg hz)).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one ht.le ht').mul_left (2 / (B : ℝ))) fun j ↦ ?_
  rw [← sub_mul, norm_mul, norm_pow]
  have h1 := coeff_bound hr hf hf' j
  have h2 := coeff_bound hr hg hg' j
  by_cases hj : j < d
  · have h := congrFun he ⟨j, hj⟩
    have hre := digit_error hb ((abs_re_le_norm _).trans h1) ((abs_re_le_norm _).trans h2)
      (congrArg Prod.fst h)
    have him := digit_error hb ((abs_im_le_norm _).trans h1) ((abs_im_le_norm _).trans h2)
      (congrArg Prod.snd h)
    have hu : ‖coeff c R f j - coeff c R g j‖ ≤ 2 / (B : ℝ) := by
      apply (norm_le_abs_re_add_abs_im _).trans
      rw [sub_re, sub_im]
      exact (add_le_add hre him).trans (by rw [← add_div]; norm_num)
    exact mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) (hx.trans (by nlinarith)) j)
      (by positivity) (by positivity)
  · have htail : t ^ j ≤ t ^ d := pow_le_pow_of_le_one ht.le ht'.le (by omega)
    have hu := (norm_sub_le _ _).trans (add_le_add h1 h2)
    refine (mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) hx j)
      (by positivity) (by positivity)).trans ?_
    rw [← pow_mul, mul_comm 2 j, pow_mul, sq, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ hb']
    linarith only [(mul_le_mul_of_nonneg_left htail (show 0 ≤ (B : ℝ) ^ 15 by positivity)).trans hd]

end LegendreConjecture.Euler
