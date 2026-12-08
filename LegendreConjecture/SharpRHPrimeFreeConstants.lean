module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Sharp RH prime-free constants

Kernel-checked inequalities for the odd-Ω weights, sunrise window, atomic dual kernels,
dyadic packing, and zero-cutoff certificates in Paper 22. The zeta-function estimates
and identification of the covariance model are manuscript inputs.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped BigOperators ENNReal

noncomputable section

namespace LegendreConjecture.SharpRHPrimeFreeConstants

/-! ## Section 1: Odd-Ω Weights, Derivative Certificate, and Hausdorff-Young Wall -/

/-- The odd-Ω layer weight `a_s^{odd}(k) = (s^k - (-s)^k) / 2`. -/
noncomputable def oddOmegaWeight (s : ℝ) (k : ℕ) : ℝ := (s ^ k - (-s) ^ k) / 2

theorem oddOmegaWeight_even (s : ℝ) (m : ℕ) : oddOmegaWeight s (2 * m) = 0 := by
  unfold oddOmegaWeight
  rw [(even_two_mul m).neg_pow, sub_self, zero_div]

theorem oddOmegaWeight_semiprime (s : ℝ) : oddOmegaWeight s 2 = 0 := by
  simpa using oddOmegaWeight_even s 1

theorem oddOmegaWeight_odd (s : ℝ) (m : ℕ) : oddOmegaWeight s (2 * m + 1) = s ^ (2 * m + 1) := by
  unfold oddOmegaWeight
  rw [(odd_two_mul_add_one m).neg_pow]
  ring

theorem oddOmegaWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : 0 ≤ oddOmegaWeight s k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, oddOmegaWeight_even]
  · rw [oddOmegaWeight_odd]
    exact pow_nonneg hs _

theorem odd_omega_sub_selberg_exponent {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    5 / 4 < 2 - 2 * s + s ^ 2 ∧ 2 - 2 * s + s ^ 2 < 2 := by
  constructor <;> nlinarith

theorem odd_omega_sub_cramer_exponent {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    1 / 4 < (1 - s / 2) ^ 2 ∧ (1 - s / 2) ^ 2 < 1 ∧ 0 < s / 2 ∧ s / 2 < 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Derivative prime certificate weight `(2 - k) * r^(k - 1)` is `1` at `k = 1`, `0` at `k = 2`,
and `≤ 0` for all `k ≥ 2`. -/
theorem derivative_cert_pointwise {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    ((2 : ℝ) - k) * r ^ (k - 1) ≤ if k = 1 then 1 else 0 := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · norm_num
  · have hne : k ≠ 1 := ne_of_gt hgt
    simp only [hne, ↓reduceIte]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hr _)

/-- Termwise majorant for `φ(z) = (2(e^z - 1) - z e^z)/z = ∑ (1 - k)/(k+1)! z^k`:
for every `k : ℕ`, `|(1 - k) / (k + 1)!| ≤ 1 / k!`. -/
theorem derivative_series_term_bound (k : ℕ) :
    |(1 - (k : ℝ)) / ((Nat.factorial (k + 1) : ℕ) : ℝ)| ≤ 1 / ((Nat.factorial k : ℕ) : ℝ) := by
  have hfk : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have hfk1 : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by positivity
  rw [abs_div, abs_of_pos hfk1, div_le_div_iff₀ hfk1 hfk, one_mul]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have habs : |1 - (k : ℝ)| ≤ (k : ℝ) + 1 := by
    rw [abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ k by positivity]
  nlinarith

/-- Hausdorff-Young exponent invariance at Legendre scale `h = 2 √X` (`Q = √X / 2`):
for every dual exponent `p' ≥ 2`, the `X`-exponent `(1 - p'/2) + (1/2)(p' - 1)` equals `1/2`,
while `(log X)^p' ≥ (log X)^2` whenever `log X ≥ 1`. -/
theorem hausdorff_young_exponent_wall (p' L : ℝ) (hp' : 2 ≤ p') (hL : 1 ≤ L) :
    (1 - p' / 2) + (1 / 2) * (p' - 1) = 1 / 2 ∧ L ^ (2 : ℝ) ≤ L ^ p' := by
  refine ⟨by ring, Real.rpow_le_rpow_of_exponent_le hL hp'⟩

/-! ## Section 2: Exact L²-CMS Plancherel Barrier and Quadratic Sunrise Window -/

/-- Effective CMS signal functional on `g = F̂ ∈ L¹(ℝ) ∩ L²(ℝ)`:
`S(g; A) = ∫_{-1}^1 g - (A - 1) ∫_{|t|>1} g_+ - ∫_{|t|>1} g_-`.
For every `A ≥ 1`, `S(g; A) ≤ ∫_{-1}^1 g`, and when `0 ≤ S(g; A)` Cauchy-Schwarz yields
`S(g; A)² ≤ 2 ∫_ℝ g²`, proving the sharp L²-CMS Plancherel barrier `2 ‖F‖₂² / S(F; A)² ≥ 1`. -/
theorem l2_cms_plancherel_barrier {g : ℝ → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (hg_int : Integrable g volume)
    (hg_sq : Integrable (fun t ↦ g t ^ 2) volume) :
    let I_in := ∫ t in Icc (-1 : ℝ) 1, g t
    let I_pos := ∫ t in (Icc (-1 : ℝ) 1)ᶜ, max (g t) 0
    let I_neg := ∫ t in (Icc (-1 : ℝ) 1)ᶜ, max (-g t) 0
    let S := I_in - (A - 1) * I_pos - I_neg
    S ≤ I_in ∧ (0 ≤ S → S ^ 2 ≤ 2 * ∫ t, g t ^ 2) := by
  intro I_in I_pos I_neg S
  have hpos_nn : 0 ≤ I_pos := integral_nonneg fun t ↦ le_max_right _ _
  have hneg_nn : 0 ≤ I_neg := integral_nonneg fun t ↦ le_max_right _ _
  have hS_le : S ≤ I_in := by
    dsimp [S]
    nlinarith
  refine ⟨hS_le, fun hS0 ↦ ?_⟩
  have hIin_sq : I_in ^ 2 ≤ 2 * ∫ t in Icc (-1 : ℝ) 1, g t ^ 2 := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-1 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    have hgsq_on : IntegrableOn (fun t ↦ g t ^ 2) (Icc (-1 : ℝ) 1) volume := hg_sq.integrableOn
    have hg_on : IntegrableOn g (Icc (-1 : ℝ) 1) volume := hg_int.integrableOn
    have hvol : (∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
      simp
      norm_num
    have hquad : ∀ c : ℝ, 0 ≤ ∫ t in Icc (-1 : ℝ) 1, (c - g t) ^ 2 := fun c ↦
      integral_nonneg fun t ↦ sq_nonneg _
    have hexp : ∀ c : ℝ,
        ∫ t in Icc (-1 : ℝ) 1, (c - g t) ^ 2 =
          2 * c ^ 2 - 2 * c * I_in + ∫ t in Icc (-1 : ℝ) 1, g t ^ 2 := by
      intro c
      have hsub : (fun t ↦ (c - g t) ^ 2) =
          (fun t ↦ c ^ 2 * (1 : ℝ) - 2 * c * g t + g t ^ 2) := by
        ext t; ring
      rw [hsub]
      have ha : IntegrableOn (fun _ : ℝ ↦ c ^ 2 * (1 : ℝ)) (Icc (-1 : ℝ) 1) volume :=
        h1.const_mul (c ^ 2)
      have hb : IntegrableOn (fun t ↦ 2 * c * g t) (Icc (-1 : ℝ) 1) volume :=
        hg_on.const_mul (2 * c)
      have hab : IntegrableOn (fun t ↦ c ^ 2 * (1 : ℝ) - 2 * c * g t) (Icc (-1 : ℝ) 1) volume :=
        ha.sub hb
      rw [MeasureTheory.integral_add hab hgsq_on, MeasureTheory.integral_sub ha hb,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hvol]
      dsimp [I_in]
      ring
    have hmin := hquad (I_in / 2)
    rw [hexp (I_in / 2)] at hmin
    nlinarith
  have hmono : ∫ t in Icc (-1 : ℝ) 1, g t ^ 2 ≤ ∫ t, g t ^ 2 :=
    setIntegral_le_integral hg_sq (Filter.Eventually.of_forall fun t ↦ sq_nonneg (g t))
  have hS_sq : S ^ 2 ≤ I_in ^ 2 := sq_le_sq' (by linarith) hS_le
  linarith

/-- Exact closed-form integrals for the sunrise-improving quadratic window
`g_a(t) = (1 - a t²) 1_{[-1, 1]}(t)` and its quadratic `O(a²)` L² penalty identity. -/
theorem quadratic_window_integrals (a : ℝ) :
    (∫ t in (-1 : ℝ)..1, (1 - a * t ^ 2)) = 2 * (1 - a / 3) ∧
    (∫ t in (-1 : ℝ)..1, (1 - a * t ^ 2) ^ 2) = 2 * (1 - 2 * a / 3 + a ^ 2 / 5) := by
  have hint_const : (∫ _ in (-1 : ℝ)..1, (1 : ℝ)) = 2 := by simp; norm_num
  have hint_t2 : (∫ t in (-1 : ℝ)..1, t ^ 2) = 2 / 3 := by
    rw [integral_pow]; norm_num
  have hint_t4 : (∫ t in (-1 : ℝ)..1, t ^ 4) = 2 / 5 := by
    rw [integral_pow]; norm_num
  constructor
  · rw [integral_sub intervalIntegrable_const ((intervalIntegrable_pow 2).const_mul a),
      intervalIntegral.integral_const_mul, hint_const, hint_t2]
    ring
  · have hexp : (fun t : ℝ ↦ (1 - a * t ^ 2) ^ 2) =
        (fun t : ℝ ↦ 1 - 2 * a * t ^ 2 + a ^ 2 * t ^ 4) := by ext t; ring
    rw [hexp,
      integral_add (intervalIntegrable_const.sub ((intervalIntegrable_pow 2).const_mul (2 * a)))
        ((intervalIntegrable_pow 4).const_mul (a ^ 2)),
      integral_sub intervalIntegrable_const ((intervalIntegrable_pow 2).const_mul (2 * a)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_const, hint_t2, hint_t4]
    ring

theorem quadratic_window_l2_penalty {a : ℝ} (ha : a ≠ 3) :
    2 * (2 * (1 - 2 * a / 3 + a ^ 2 / 5)) / (2 * (1 - a / 3)) ^ 2 =
      1 + 4 * a ^ 2 / (45 * (1 - a / 3) ^ 2) := by
  have hden : 1 - a / 3 ≠ 0 := by intro h; apply ha; linarith
  field_simp [hden]
  ring

/-! ## Section 3: Exact Dyadic Legendre Packing Bound (`9/8` Factor) -/

/-- Exact quadratic inequality `(2/3)(r - 1)(r - 2) ≤ 0` on `[1, 2]`, ensuring that for
`T = (3/2) N` and every `N ≤ n < 2 N` (`N ≥ 2`), every `x ∈ [n², n² + (4/3) N]` satisfies
`x + x / T < (n + 1)²`. -/
theorem legendre_dyadic_subinterval_contained {N n : ℕ} (hN : 2 ≤ N)
    (hn1 : N ≤ n) (hn2 : n < 2 * N) {x : ℝ}
    (_hx1 : ((n : ℝ) ^ 2) ≤ x) (hx2 : x ≤ (n : ℝ) ^ 2 + (4 / 3 : ℝ) * N) :
    x + x / ((3 / 2 : ℝ) * N) < ((n + 1 : ℕ) : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr1 : (N : ℝ) ≤ n := by exact_mod_cast hn1
  have hr2 : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn2.le
  have hquad : (n : ℝ) ^ 2 - 3 * N * n + 2 * (N : ℝ) ^ 2 ≤ 0 := by
    have : ((n : ℝ) - N) * ((n : ℝ) - 2 * N) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hstep : x + x / ((3 / 2 : ℝ) * N) ≤
      ((n : ℝ) ^ 2 + (4 / 3 : ℝ) * N) * (1 + 2 / (3 * (N : ℝ))) := by
    have hrew : x + x / ((3 / 2 : ℝ) * N) = x * (1 + 2 / (3 * (N : ℝ))) := by
      field_simp [hNpos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hx2 (by positivity)
  have halg : ((n : ℝ) ^ 2 + (4 / 3 : ℝ) * N) * (1 + 2 / (3 * (N : ℝ))) =
      (n : ℝ) ^ 2 + 2 * n + 8 / 9 + 2 * ((n : ℝ) ^ 2 - 3 * N * n + 2 * (N : ℝ) ^ 2) / (3 * N) := by
    field_simp [hNpos.ne']
    ring
  have hnonpos : 2 * ((n : ℝ) ^ 2 - 3 * N * n + 2 * (N : ℝ) ^ 2) / (3 * N) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hcast : (((n + 1 : ℕ) : ℝ) ^ 2) = (n : ℝ) ^ 2 + 2 * n + 1 := by
    push_cast; ring
  linarith

/-- Pairwise disjointness and Lebesgue measure packing for bad Legendre anchors `B ⊆ [N, 2N)`:
if each `n ∈ B` has `[n², n² + (4/3) N) ⊆ E`, then `(4/3) N · |B| ≤ μ(E)` (in ℝ≥0∞). -/
theorem legendre_dyadic_packing_measure {N : ℕ} (hN : 2 ≤ N)
    (B : Finset ℕ) (hB : ∀ n ∈ B, N ≤ n ∧ n < 2 * N)
    (E : Set ℝ) (hE : ∀ n ∈ B, Ico ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + (4 / 3 : ℝ) * N) ⊆ E) :
    ENNReal.ofReal ((4 / 3 : ℝ) * N) * (B.card : ℝ≥0∞) ≤ volume E := by
  let J : ℕ → Set ℝ := fun n ↦ Ico ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + (4 / 3 : ℝ) * N)
  have hsub : (⋃ n ∈ B, J n) ⊆ E := iUnion₂_subset hE
  have hdisj : Set.PairwiseDisjoint (B : Set ℕ) J := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hab1 : a + 1 ≤ b := hlt
      have haN : (N : ℝ) ≤ a := by exact_mod_cast (hB a ha).1
      have hNge : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hstep : (a : ℝ) ^ 2 + (4 / 3 : ℝ) * N ≤ (b : ℝ) ^ 2 := by
        have hba : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab1
        nlinarith
      linarith [hxa.2, hxb.1]
    · have hba1 : b + 1 ≤ a := hgt
      have hbN : (N : ℝ) ≤ b := by exact_mod_cast (hB b hb).1
      have hNge : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hstep : (b : ℝ) ^ 2 + (4 / 3 : ℝ) * N ≤ (a : ℝ) ^ 2 := by
        have hab' : (b : ℝ) + 1 ≤ a := by exact_mod_cast hba1
        nlinarith
      linarith [hxb.2, hxa.1]
  calc ENNReal.ofReal ((4 / 3 : ℝ) * N) * (B.card : ℝ≥0∞)
      = ∑ _n ∈ B, ENNReal.ofReal ((4 / 3 : ℝ) * N) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ n ∈ B, volume (J n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [J]
          rw [Real.volume_Ico]
          ring_nf
    _ = volume (⋃ n ∈ B, J n) :=
          (measure_biUnion_finset hdisj (fun n _ ↦ measurableSet_Ico)).symm
    _ ≤ volume E := measure_mono hsub

/-! ## Section 4: Sub-1 Atomic Bounds on Montgomery's Form Factor F({α₀}) on (1, 3/2) -/

/-- Exact triangle-overlap integral for the single-cosine Fejér kernel:
`∫_{1 - u}^1 ((x - (1 - u)) / Δ) * x dx = u² (3 - u) / (6 Δ)`. -/
theorem fejer_overlap_integral {u Δ : ℝ} (hΔ : Δ ≠ 0) :
    (∫ x in (1 - u)..1, ((x - (1 - u)) / Δ) * x) = u ^ 2 * (3 - u) / (6 * Δ) := by
  have hfun : (fun x : ℝ ↦ ((x - (1 - u)) / Δ) * x) =
      (fun x : ℝ ↦ (1 / Δ) * x ^ 2 - ((1 - u) / Δ) * x) := by
    ext x; ring
  rw [hfun,
    integral_sub ((intervalIntegrable_pow 2).const_mul (1 / Δ))
      (intervalIntegrable_id.const_mul ((1 - u) / Δ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id]
  field_simp [hΔ]
  ring

/-- Single-cosine Fejér evaluation at the boundary `ε = 0, Δ = 1/2`: gives exact `7/8 < 1`. -/
theorem fejer_single_cosine_seven_eighths :
    1 + (1 / 2 : ℝ) ^ 2 / 3 - (1 / 2 : ℝ) ^ 2 * (3 - 1 / 2) / (6 * (1 / 2)) = 7 / 8 := by
  norm_num

/-- Exact trigonometric identity and nonnegativity of the double-cosine factor
`(1 + cos(2π β u)) (1 - cos(2π α₀ u)) ≥ 0`. -/
theorem double_cosine_identity_and_nonneg (α₀ β u : ℝ) :
    (1 + Real.cos (2 * Real.pi * β * u)) * (1 - Real.cos (2 * Real.pi * α₀ * u)) =
      1 + Real.cos (2 * Real.pi * β * u) - Real.cos (2 * Real.pi * α₀ * u)
      - (1 / 2) * Real.cos (2 * Real.pi * (α₀ - β) * u)
      - (1 / 2) * Real.cos (2 * Real.pi * (α₀ + β) * u) ∧
    0 ≤ (1 + Real.cos (2 * Real.pi * β * u)) * (1 - Real.cos (2 * Real.pi * α₀ * u)) := by
  constructor
  · have hprod : Real.cos (2 * Real.pi * β * u) * Real.cos (2 * Real.pi * α₀ * u) =
        (Real.cos (2 * Real.pi * (α₀ - β) * u) + Real.cos (2 * Real.pi * (α₀ + β) * u)) / 2 := by
      have h1 : 2 * Real.pi * (α₀ - β) * u = 2 * Real.pi * α₀ * u - 2 * Real.pi * β * u := by ring
      have h2 : 2 * Real.pi * (α₀ + β) * u = 2 * Real.pi * α₀ * u + 2 * Real.pi * β * u := by ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    linarith
  · exact mul_nonneg (by linarith [Real.neg_one_le_cos (2 * Real.pi * β * u)])
      (by linarith [Real.cos_le_one (2 * Real.pi * α₀ * u)])

/-- The nonnegative double-cosine Fejér test function with Fourier half-width `η`. -/
def doubleCosineFejerKernel (η α₀ β u : ℝ) : ℝ :=
  η * Real.sinc (Real.pi * η * u) ^ 2 *
    ((1 + Real.cos (2 * Real.pi * β * u)) * (1 - Real.cos (2 * Real.pi * α₀ * u)))

theorem double_cosine_fejer_kernel_nonneg {η : ℝ} (hη : 0 ≤ η) (α₀ β u : ℝ) :
    0 ≤ doubleCosineFejerKernel η α₀ β u :=
  mul_nonneg (mul_nonneg hη (sq_nonneg _)) (double_cosine_identity_and_nonneg α₀ β u).2

/-- Exact weighted triangle integral centered at `c` with half-width `η`:
`∫_{c-η}^{c+η} (1 - |x - c| / η) * x dx = η * c`. -/
theorem shifted_triangle_weighted_integral {c η : ℝ} (hη : 0 < η) :
    (∫ x in (c - η)..(c + η), (1 - |x - c| / η) * x) = η * c := by
  have h1 : IntervalIntegrable (fun x ↦ (1 - |x - c| / η) * x) volume (c - η) c :=
    ((continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const η)).mul
      continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x ↦ (1 - |x - c| / η) * x) volume c (c + η) :=
    ((continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const η)).mul
      continuous_id).intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals h1 h2]
  have hleft : (∫ x in (c - η)..c, (1 - |x - c| / η) * x) =
      ∫ x in (c - η)..c, ((1 - c / η) * x + (1 / η) * x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [abs_of_nonpos (by linarith [hx.2])]
    field_simp [hη.ne']
    ring
  have hright : (∫ x in c..(c + η), (1 - |x - c| / η) * x) =
      ∫ x in c..(c + η), ((1 + c / η) * x - (1 / η) * x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [abs_of_nonneg (by linarith [hx.1])]
    field_simp [hη.ne']
    ring
  rw [hleft, hright,
    integral_add (intervalIntegrable_id.const_mul _) ((intervalIntegrable_pow 2).const_mul _),
    integral_sub (intervalIntegrable_id.const_mul _) ((intervalIntegrable_pow 2).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_id, integral_pow, integral_pow]
  field_simp [hη.ne']
  ring

/-- Exact centered triangle integral `2 ∫_0^η (1 - x/η) x dx = η² / 3`. -/
theorem centered_triangle_weighted_integral {η : ℝ} (hη : 0 < η) :
    2 * (∫ x in (0 : ℝ)..η, (1 - x / η) * x) = η ^ 2 / 3 := by
  have hfun : (fun x : ℝ ↦ (1 - x / η) * x) = (fun x : ℝ ↦ x - (1 / η) * x ^ 2) := by
    ext x; ring
  rw [hfun, integral_sub intervalIntegrable_id ((intervalIntegrable_pow 2).const_mul _),
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  field_simp [hη.ne']
  ring

/-- Main Sub-1 Atomic Bound Theorem on `(1, 3/2)`:
For every `ε ∈ (0, 1/2)` (so `α₀ = 1 + ε ∈ (1, 3/2)`), setting
`η = min ε (3 * (1/2 - ε) / 11)` and `β = ε + η` gives:
1. All support-containment conditions for the double-cosine Fejér kernel (`η > 0`, `η ≤ β`,
   `β + η ≤ 1`, `0 ≤ 1 - 2 η`, `1 < (1 + ε) + β - η`);
2. The exact dual upper bound `1 + η²/3 + η β - (1/2) η (1 - η) = 1 - η(1/2 - ε) + (11/6) η²`;
3. Strictly `< 1` for EVERY `ε ∈ (0, 1/2)`! -/
theorem double_cosine_sub_one_for_all_alpha0 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let η := min ε (3 * (1 / 2 - ε) / 11)
    let β := ε + η
    0 < η ∧ η ≤ β ∧ β + η ≤ 1 ∧ 0 ≤ 1 - 2 * η ∧ 1 < (1 + ε) + β - η ∧
    1 + η ^ 2 / 3 + η * β - (1 / 2) * η * (1 - η) = 1 - η * (1 / 2 - ε) + (11 / 6) * η ^ 2 ∧
    1 - η * (1 / 2 - ε) + (11 / 6) * η ^ 2 < 1 := by
  intro η β
  have hη_pos : 0 < η := lt_min hε0 (by linarith)
  have hη_le1 : η ≤ ε := min_le_left _ _
  have hη_le2 : η ≤ 3 * (1 / 2 - ε) / 11 := min_le_right _ _
  have hη_lt_half : η < 1 / 4 := by linarith
  refine ⟨hη_pos, by dsimp [β]; linarith, by dsimp [β]; linarith, by linarith,
    by dsimp [β]; linarith, by dsimp [β]; ring, ?_⟩
  have hdiff : (11 / 6) * η < 1 / 2 - ε := by linarith
  nlinarith

/-! ## Section 5: Exact Pair-Correlation Lattice Barrier `F_p(α)` and `GUE + Atom` Positivity -/

/-- For every `p ≥ 2` and every nonzero integer `k`, the discrete pair-correlation weight
`(1/p)(1 - (sin(π k / p) / (π k / p))²)` of the barrier measure `F_p` is strictly positive. -/
theorem barrier_lattice_weight_pos {p : ℝ} (hp : 2 ≤ p) {k : ℤ} (hk : k ≠ 0) :
    0 < (1 / p) * (1 - (Real.sin (Real.pi * k / p) / (Real.pi * k / p)) ^ 2) := by
  have hp_pos : 0 < p := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hx_ne : Real.pi * k / p ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_pos.ne' hk_ne) hp_pos.ne'
  have hsin_lt : |Real.sin (Real.pi * k / p)| < |Real.pi * k / p| :=
    Real.abs_sin_lt_abs hx_ne
  have hdiv_lt : |Real.sin (Real.pi * k / p) / (Real.pi * k / p)| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hx_ne)]
    exact hsin_lt
  have hsq_lt : (Real.sin (Real.pi * k / p) / (Real.pi * k / p)) ^ 2 < 1 := by
    have h1 : |Real.sin (Real.pi * k / p) / (Real.pi * k / p)| ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hdiv_lt (abs_nonneg _) (by norm_num)
    simpa [sq_abs] using h1
  exact mul_pos (div_pos one_pos hp_pos) (by linarith)

/-- Exact GUE + Atom positivity at `α₀ = 2` with atom mass `c = 1 / 64`:
for EVERY nonzero `u : ℝ`, the perturbed pair-correlation density
`1 - (sin(π u)/(π u))² + (1/32) cos(4π u)` is nonnegative!
Thus even matching FULL GUE everywhere outside `{±2}` still permits a positive Dirac atom at `2`. -/
theorem gue_plus_atom_at_two_nonneg {u : ℝ} (hu : u ≠ 0) :
    0 ≤ 1 - (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2 +
      (1 / 32 : ℝ) * Real.cos (4 * Real.pi * u) := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  by_cases hsmall : |u| ≤ 1 / 8
  · -- Case 1: |u| ≤ 1/8 => |4π u| ≤ π/2 => cos(4π u) ≥ 0, and 1 - sinc²(u) ≥ 0!
    have hcos_nn : 0 ≤ Real.cos (4 * Real.pi * u) := by
      apply Real.cos_nonneg_of_mem_Icc
      have habs : |4 * Real.pi * u| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos Real.pi_pos]
        nlinarith
      exact abs_le.mp habs
    have hsin_le : |Real.sin (Real.pi * u)| ≤ |Real.pi * u| := Real.abs_sin_le_abs
    have hdiv_le : |Real.sin (Real.pi * u) / (Real.pi * u)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr (mul_ne_zero Real.pi_pos.ne' hu))]
      exact hsin_le
    have hsq_le : (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) hdiv_le 2
      simpa using this
    linarith
  · push Not at hsmall
    -- Case 2: |u| > 1/8. Enough to show (sin(π u)/(π u))² ≤ 31/32, since cos ≥ -1!
    suffices hsinc : (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2 ≤ 31 / 32 by
      linarith [Real.neg_one_le_cos (4 * Real.pi * u)]
    set x := |Real.pi * u| with hx_def
    have hx_pos : 0 < x := abs_pos.mpr (mul_ne_zero Real.pi_pos.ne' hu)
    have hx_eq : (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2 = (Real.sin x / x) ^ 2 := by
      rw [hx_def, abs_mul, abs_of_pos Real.pi_pos]
      rcases lt_or_gt_of_ne hu with hneg | hpos
      · rw [abs_of_neg hneg, mul_neg, Real.sin_neg, neg_div_neg_eq]
      · rw [abs_of_pos hpos]
    rw [hx_eq]
    have hx_gt : Real.pi / 8 < x := by
      rw [hx_def, abs_mul, abs_of_pos Real.pi_pos]
      nlinarith
    by_cases hbig : 11 / 10 ≤ x
    · -- For x ≥ 11/10: |sin x / x| ≤ 10/11, so (sin x / x)² ≤ 100/121 ≤ 31/32!
      have h1 : |Real.sin x / x| ≤ 10 / 11 := by
        rw [abs_div, abs_of_pos hx_pos]
        have hsin1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
        calc |Real.sin x| / x ≤ 1 / x := div_le_div_of_nonneg_right hsin1 hx_pos.le
          _ ≤ 1 / (11 / 10) := one_div_le_one_div_of_le (by norm_num) hbig
          _ = 10 / 11 := by norm_num
      have h2 : (Real.sin x / x) ^ 2 ≤ (10 / 11 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith
    · push Not at hbig
      -- For 3/8 < x < 11/10: sin(x/4) > x/4 - (x/4)³/6 > 93/1000,
      -- so cos(x/2) = 1 - 2 sin²(x/4) ≤ 1 - 2*(93/1000)² < 983/1000,
      -- and sin(x)/x ≤ cos(x/2) ≤ 983/1000, so (sin(x)/x)² ≤ 0.966289 ≤ 31/32 = 0.96875!
      have hx_lo : (3 / 8 : ℝ) < x := by linarith
      have hx4_pos : 0 < x / 4 := by linarith
      have hsin_x4 : x / 4 - (x / 4) ^ 3 / 6 < Real.sin (x / 4) :=
        Real.sin_gt_sub_cube hx4_pos
      have hx4_lo : (3 / 32 : ℝ) < x / 4 := by linarith
      have hx4_hi : x / 4 < 11 / 40 := by linarith
      have hcube : (x / 4) ^ 3 / 6 < (11 / 40 : ℝ) ^ 3 / 6 := by
        have hp : (x / 4) ^ 3 < (11 / 40 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ hx4_hi hx4_pos.le (by norm_num)
        linarith
      -- Wait: at x/4 = 3/32 = 0.09375, x/4 - (x/4)^3/6 is increasing on (0, sqrt(2)), so
      have hsq4 : (x / 4) ^ 2 < (11 / 40 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hx4_hi hx4_pos.le (by norm_num)
      have hsin_x4_lo : (92 / 1000 : ℝ) < Real.sin (x / 4) := by
        have hfac : x / 4 - (x / 4) ^ 3 / 6 = (x / 4) * (1 - (x / 4) ^ 2 / 6) := by ring
        nlinarith
      have hcos_x2 : Real.cos (x / 2) ≤ 984 / 1000 := by
        have hdbl : Real.cos (x / 2) = 1 - 2 * Real.sin (x / 4) ^ 2 := by
          have : x / 2 = 2 * (x / 4) := by ring
          rw [this, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (x / 4)]
        nlinarith
      have hsin_pos : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith)
      have hcos_pos : 0 ≤ Real.cos (x / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have hsin_ub : Real.sin x ≤ x * (984 / 1000) := by
        have hdbl : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
          have : x = 2 * (x / 2) := by ring
          conv_lhs => rw [this, Real.sin_two_mul]
        have hsin_half : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by linarith)
        have hsin_half_nn : 0 ≤ Real.sin (x / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        nlinarith
      have hratio : Real.sin x / x ≤ 984 / 1000 := (div_le_iff₀ hx_pos).2 (by linarith)
      have hratio_nn : 0 ≤ Real.sin x / x := div_nonneg hsin_pos hx_pos.le
      nlinarith


open Finset

/-! ## Section 1: Universal Cone Relative-Variance Optimality Theorem -/

section ConeOptimality

variable {ι : Type*} [Fintype ι]

/-- Weighted expectation over a finite probability space `(ι, w)`. -/
def wExp (w : ι → ℝ) (f : ι → ℝ) : ℝ := ∑ x : ι, w x * f x

/-- Weighted covariance over `(ι, w)` for zero-mean or general variables. -/
def wCov (w : ι → ℝ) (f g : ι → ℝ) : ℝ :=
  ∑ x : ι, w x * (f x - wExp w f) * (g x - wExp w g)

/-- Weighted variance over `(ι, w)`. -/
def wVar (w : ι → ℝ) (f : ι → ℝ) : ℝ := wCov w f f

private lemma wVar_nonneg {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x) (f : ι → ℝ) : 0 ≤ wVar w f := by
  unfold wVar wCov
  apply Finset.sum_nonneg
  intro x _
  have : w x * (f x - wExp w f) * (f x - wExp w f) = w x * (f x - wExp w f) ^ 2 := by ring
  rw [this]
  exact mul_nonneg (hw x) (sq_nonneg _)

private lemma wExp_add (w f g : ι → ℝ) : wExp w (fun x ↦ f x + g x) = wExp w f + wExp w g := by
  simp only [wExp, mul_add, Finset.sum_add_distrib]

private lemma wExp_sub (w f g : ι → ℝ) : wExp w (fun x ↦ f x - g x) = wExp w f - wExp w g := by
  simp only [wExp, mul_sub, Finset.sum_sub_distrib]

private lemma wExp_smul (w : ι → ℝ) (c : ℝ) (f : ι → ℝ) :
    wExp w (fun x ↦ c * f x) = c * wExp w f := by
  simp only [wExp, Finset.mul_sum]
  congr 1; ext x; ring

private lemma wExp_sum {κ : Type*} (s : Finset κ) (w : ι → ℝ) (f : κ → ι → ℝ) :
    wExp w (fun x ↦ ∑ k ∈ s, f k x) = ∑ k ∈ s, wExp w (f k) := by
  simp only [wExp, Finset.mul_sum]
  exact Finset.sum_comm

private lemma wExp_const {w : ι → ℝ} (hsum : ∑ x : ι, w x = 1) (c : ℝ) :
    wExp w (fun _ ↦ c) = c := by
  simp only [wExp, ← Finset.sum_mul, hsum, one_mul]

private lemma wCov_add_right (w f g h : ι → ℝ) :
    wCov w f (fun x ↦ g x + h x) = wCov w f g + wCov w f h := by
  simp only [wCov, wExp_add]
  rw [← Finset.sum_add_distrib]
  congr 1; ext x; ring

private lemma wCov_add_left (w f g h : ι → ℝ) :
    wCov w (fun x ↦ f x + g x) h = wCov w f h + wCov w g h := by
  simp only [wCov, wExp_add]
  rw [← Finset.sum_add_distrib]
  congr 1; ext x; ring

private lemma wCov_smul_right (w : ι → ℝ) (c : ℝ) (f g : ι → ℝ) :
    wCov w f (fun x ↦ c * g x) = c * wCov w f g := by
  simp only [wCov, wExp_smul, Finset.mul_sum]
  congr 1; ext x; ring

private lemma wCov_sub_right (w f g h : ι → ℝ) :
    wCov w f (fun x ↦ g x - h x) = wCov w f g - wCov w f h := by
  simp only [wCov, wExp_sub]
  rw [← Finset.sum_sub_distrib]
  congr 1; ext x; ring

private lemma wCov_comm (w f g : ι → ℝ) : wCov w f g = wCov w g f := by
  unfold wCov; congr 1; ext x; ring

private lemma wVar_add (w f g : ι → ℝ) :
    wVar w (fun x ↦ f x + g x) = wVar w f + 2 * wCov w f g + wVar w g := by
  unfold wVar
  rw [wCov_add_left, wCov_add_right, wCov_add_right, wCov_comm w g f]
  ring

private lemma wVar_smul (w : ι → ℝ) (c : ℝ) (f : ι → ℝ) :
    wVar w (fun x ↦ c * f x) = c ^ 2 * wVar w f := by
  unfold wVar wCov
  rw [wExp_smul, Finset.mul_sum]
  congr 1; ext x; ring

private lemma wCov_sum_right {κ : Type*} (s : Finset κ) (w : ι → ℝ) (f : ι → ℝ) (g : κ → ι → ℝ) :
    wCov w f (fun x ↦ ∑ k ∈ s, g k x) = ∑ k ∈ s, wCov w f (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [wCov, wExp]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [wCov_add_right, ih]

/-- **Core Relative-Fluctuation Identity** for any prime-certifying layer-weight certificate
`L(x) = C₁(x) - ∑_{k ∈ S} a_k C_k(x)` with `a_k ≥ 0` and positive mean `μ_L > 0`.
Setting `p_k = a_k μ_k / μ_L ≥ 0` and normalized layers `Z_k(x) = C_k(x) / μ_k`, we have
`L(x) / μ_L = Z₁(x) + ∑_{k ∈ S} p_k (Z₁(x) - Z_k(x))` identically. -/
theorem cone_relative_fluctuation_identity
    {κ : Type*} (S : Finset κ) (w : ι → ℝ)
    (C1 : ι → ℝ) (Ck : κ → ι → ℝ) (a : κ → ℝ)
    (hμ1 : wExp w C1 ≠ 0)
    (hμk : ∀ k ∈ S, wExp w (Ck k) ≠ 0)
    (hμL : wExp w (fun x ↦ C1 x - ∑ k ∈ S, a k * Ck k x) ≠ 0) :
    let μ1 := wExp w C1
    let μk := fun k ↦ wExp w (Ck k)
    let L := fun x ↦ C1 x - ∑ k ∈ S, a k * Ck k x
    let μL := wExp w L
    let p := fun k ↦ a k * μk k / μL
    let Z1 := fun x ↦ C1 x / μ1
    let Zk := fun k x ↦ Ck k x / μk k
    ∀ x : ι, L x / μL = Z1 x + ∑ k ∈ S, p k * (Z1 x - Zk k x) := by
  intro μ1 μk L μL p Z1 Zk x
  have hμL_eq : μL = μ1 - ∑ k ∈ S, a k * μk k := by
    dsimp only [μL, L, μ1, μk]
    rw [wExp_sub, wExp_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact wExp_smul w (a k) (Ck k)
  have hsum_p : 1 + ∑ k ∈ S, p k = μ1 / μL := by
    have hp_sum : ∑ k ∈ S, p k = (∑ k ∈ S, a k * μk k) / μL := by
      dsimp only [p]
      rw [Finset.sum_div]
    rw [hp_sum]
    have hsub : μ1 = μL + ∑ k ∈ S, a k * μk k := by linarith [hμL_eq]
    rw [hsub, add_div, div_self hμL]
  have hterm : ∑ k ∈ S, p k * (Z1 x - Zk k x) =
      (∑ k ∈ S, p k) * Z1 x - (∑ k ∈ S, a k * Ck k x) / μL := by
    have hsplit : ∑ k ∈ S, p k * (Z1 x - Zk k x) =
        ∑ k ∈ S, (p k * Z1 x - p k * Zk k x) :=
      Finset.sum_congr rfl (fun k _ ↦ by ring)
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [p, Zk]
    have hne : μk k ≠ 0 := hμk k hk
    field_simp [hμL, hne]
  rw [hterm]
  rw [show Z1 x + ((∑ k ∈ S, p k) * Z1 x - (∑ k ∈ S, a k * Ck k x) / μL) =
      (1 + ∑ k ∈ S, p k) * Z1 x - (∑ k ∈ S, a k * Ck k x) / μL by ring]
  rw [hsum_p]
  dsimp only [L, Z1]
  have hμ1' : μ1 ≠ 0 := hμ1
  rw [show μ1 / μL * (C1 x / μ1) = C1 x / μL by field_simp [hμ1', hμL]]
  rw [sub_div]

/-- The covariance expansion for a normalized prime-minus-composites statistic. -/
theorem cone_relative_variance_identity
    {κ : Type*} (S : Finset κ) (w : ι → ℝ)
    (Z1 : ι → ℝ) (Zk : κ → ι → ℝ) (p : κ → ℝ) :
    let D := fun x ↦ ∑ k ∈ S, p k * (Z1 x - Zk k x)
    wVar w (fun x ↦ Z1 x + D x) =
      wVar w Z1 + 2 * (∑ k ∈ S, p k * (wVar w Z1 - wCov w Z1 (Zk k))) + wVar w D := by
  intro D
  rw [wVar_add]
  have hcross : wCov w Z1 D = ∑ k ∈ S, p k * (wVar w Z1 - wCov w Z1 (Zk k)) := by
    dsimp only [D]
    rw [wCov_sum_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [wCov_smul_right, wCov_sub_right]
    rfl
  rw [hcross]

/-- **Theorem 1 (Universal Cone Relative-Variance Optimality Theorem).**
Let `L(x) = C₁(x) - ∑_{k ∈ S} a_k C_k(x)` be ANY prime-certifying linear combination
(`W(1) = 1`, `W(k) = -a_k ≤ 0` for `k ∈ S`) with positive mean `μ_L > 0`.
If every composite layer satisfies `Cov(Z₁, Z_k) ≤ Var(Z₁)` (equivalently
`Cov(C₁, C_k) / μ_k ≤ Var(C₁) / μ₁`), then
`Var(L) / μ_L² ≥ Var(C₁) / μ₁²` — pure primes minimize relative variance within this cone. -/
theorem cone_relative_variance_optimality
    {κ : Type*} (S : Finset κ) (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (C1 : ι → ℝ) (Ck : κ → ι → ℝ) (a : κ → ℝ)
    (ha : ∀ k ∈ S, 0 ≤ a k)
    (hμ1 : 0 < wExp w C1)
    (hμk : ∀ k ∈ S, 0 < wExp w (Ck k))
    (hμL : 0 < wExp w (fun x ↦ C1 x - ∑ k ∈ S, a k * Ck k x))
    (hcov : ∀ k ∈ S,
      wCov w (fun x ↦ C1 x / wExp w C1) (fun x ↦ Ck k x / wExp w (Ck k))
        ≤ wVar w (fun x ↦ C1 x / wExp w C1)) :
    let L := fun x ↦ C1 x - ∑ k ∈ S, a k * Ck k x
    wVar w C1 / (wExp w C1) ^ 2 ≤ wVar w L / (wExp w L) ^ 2 := by
  intro L
  set μ1 := wExp w C1
  set μk := fun k ↦ wExp w (Ck k)
  set μL := wExp w L
  set p := fun k ↦ a k * μk k / μL
  set Z1 := fun x ↦ C1 x / μ1
  set Zk := fun k x ↦ Ck k x / μk k
  have hrel : (fun x ↦ L x / μL) = (fun x ↦ Z1 x + ∑ k ∈ S, p k * (Z1 x - Zk k x)) := by
    ext x
    exact cone_relative_fluctuation_identity S w C1 Ck a hμ1.ne'
      (fun k hk ↦ (hμk k hk).ne') hμL.ne' x
  have hLHS : wVar w C1 / μ1 ^ 2 = wVar w Z1 := by
    have : Z1 = fun x ↦ μ1⁻¹ * C1 x := by ext x; simp [Z1, div_eq_inv_mul]
    rw [this, wVar_smul, inv_pow, inv_mul_eq_div]
  have hRHS : wVar w L / μL ^ 2 = wVar w (fun x ↦ L x / μL) := by
    have : (fun x ↦ L x / μL) = fun x ↦ μL⁻¹ * L x := by ext x; simp [div_eq_inv_mul]
    rw [this, wVar_smul, inv_pow, inv_mul_eq_div]
  rw [hLHS, hRHS, hrel, cone_relative_variance_identity]
  have hcross : 0 ≤ ∑ k ∈ S, p k * (wVar w Z1 - wCov w Z1 (Zk k)) := by
    apply Finset.sum_nonneg
    intro k hk
    have hp : 0 ≤ p k := div_nonneg (mul_nonneg (ha k hk) (hμk k hk).le) hμL.le
    have hdiff : 0 ≤ wVar w Z1 - wCov w Z1 (Zk k) := sub_nonneg.mpr (hcov k hk)
    exact mul_nonneg hp hdiff
  have hsq : 0 ≤ wVar w (fun x ↦ ∑ k ∈ S, p k * (Z1 x - Zk k x)) := wVar_nonneg hw _
  linarith

/-- Necessary condition for ANY composite subtraction `L = π - B` (`B ≥ 0`) to strictly beat
the relative variance of `π`: `Cov(Z_π, Z_B) > Var(Z_π)`. -/
theorem composite_subtraction_necessary_positive_corr
    (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x) (pi B : ι → ℝ)
    (hμπ : 0 < wExp w pi) (hμB : 0 < wExp w B)
    (hμL : 0 < wExp w (fun x ↦ pi x - B x))
    (hbeat : wVar w (fun x ↦ pi x - B x) / (wExp w (fun x ↦ pi x - B x)) ^ 2
             < wVar w pi / (wExp w pi) ^ 2) :
    wVar w (fun x ↦ pi x / wExp w pi)
      < wCov w (fun x ↦ pi x / wExp w pi) (fun x ↦ B x / wExp w B) := by
  by_contra hle
  push Not at hle
  have hopt := cone_relative_variance_optimality (S := ({()} : Finset Unit)) w hw
    pi (fun _ ↦ B) (fun _ ↦ 1) (by intro _ _; norm_num) hμπ (by intro _ _; exact hμB)
    (by simpa using hμL) (by intro _ _; exact hle)
  simp only [Finset.sum_singleton, one_mul] at hopt
  linarith

end ConeOptimality

/-! ## Section 2: Universal Real-Axis & Complex Right-Half-Plane Total-Variation Barriers -/

section TVBarriers

/-- Elementary maximum `t · exp(-t) ≤ exp(-1)` for all `t ≥ 0`. -/
private lemma mul_exp_neg_le_inv_e {t : ℝ} : t * Real.exp (-t) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (t - 1)
  have hpos : 0 < Real.exp t := Real.exp_pos t
  have h1 : t * Real.exp (-t) = t / Real.exp t := by rw [Real.exp_neg, div_eq_mul_inv]
  have h2 : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  rw [h1, h2, div_le_div_iff₀ hpos (Real.exp_pos 1), one_mul]
  calc t * Real.exp 1
      ≤ Real.exp (t - 1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos 1).le
    _ = Real.exp t := by rw [← Real.exp_add]; ring_nf

/-- For `t ≥ t₀ ≥ 1`, `t · exp(-t) ≤ t₀ · exp(-t₀)`. -/
private lemma mul_exp_neg_antitone_ge_one {t₀ t : ℝ} (ht₀ : 1 ≤ t₀) (hle : t₀ ≤ t) :
    t * Real.exp (-t) ≤ t₀ * Real.exp (-t₀) := by
  have h := Real.add_one_le_exp (t - t₀)
  have hsub : t / t₀ ≤ Real.exp (t - t₀) := by
    have ht0p : 0 < t₀ := by linarith
    rw [div_le_iff₀ ht0p]
    have : t - t₀ ≤ (t - t₀) * t₀ := le_mul_of_one_le_right (sub_nonneg.mpr hle) ht₀
    nlinarith
  have ht0p : 0 < t₀ := by linarith
  have hexp : Real.exp (-t) = Real.exp (-t₀) * (Real.exp (t - t₀))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  rw [hexp]
  have hpos := Real.exp_pos (t - t₀)
  have hle' : t * (Real.exp (t - t₀))⁻¹ ≤ t₀ := by
    rw [mul_inv_le_iff₀ hpos]
    exact (div_le_iff₀ ht0p).mp hsub |>.trans_eq (mul_comm _ _)
  calc t * (Real.exp (-t₀) * (Real.exp (t - t₀))⁻¹)
      = Real.exp (-t₀) * (t * (Real.exp (t - t₀))⁻¹) := by ring
    _ ≤ Real.exp (-t₀) * t₀ := mul_le_mul_of_nonneg_left hle' (Real.exp_pos _).le
    _ = t₀ * Real.exp (-t₀) := mul_comm _ _

/-- Key power-series identity for `sinh`: `∑_{m=0}^∞ x^{2m+1} / (2m+1)! = (exp x - exp(-x)) / 2`. -/
private lemma hasSum_odd_pow_div_factorial (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ))
      ((Real.exp x - Real.exp (-x)) / 2) := by
  have hpos : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have hneg : HasSum (fun n : ℕ ↦ (-x) ^ n / (n.factorial : ℝ)) (Real.exp (-x)) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-x)
  have hdiff := (hpos.sub hneg).div_const 2
  let g : ℕ → ℝ := fun n ↦ if Odd n then x ^ n / (n.factorial : ℝ) else 0
  have heq : (fun n : ℕ ↦ (x ^ n / (n.factorial : ℝ) - (-x) ^ n / (n.factorial : ℝ)) / 2) = g := by
    ext n
    dsimp only [g]
    by_cases hn : Odd n
    · rcases hn with ⟨m, rfl⟩
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      simp only [hodd, ite_true]
      rw [neg_pow, hodd.neg_one_pow]
      ring
    · simp only [hn, ite_false]
      have hev : Even n := Nat.not_odd_iff_even.mp hn
      rw [neg_pow, Even.neg_one_pow hev]
      ring
  rw [heq] at hdiff
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := by
    intro a b h; dsimp at h; omega
  have hcomp : HasSum (g ∘ (fun m : ℕ ↦ 2 * m + 1)) ((Real.exp x - Real.exp (-x)) / 2) := by
    refine (hinj.hasSum_iff (f := g) ?_).mpr hdiff
    intro n hn
    dsimp only [g]
    have hnot : ¬ Odd n := by
      intro ⟨m, hm⟩
      exact hn ⟨m, hm.symm⟩
    simp [hnot]
  refine hcomp.congr_fun ?_
  intro m
  dsimp only [Function.comp_apply, g]
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  simp [hodd]

/-- **Theorem 2A (Universal Real-Axis Total-Variation Barrier).**
Let `μ = ∑_{j ∈ I} c_j δ_{s_j}` be ANY finite signed measure on `(0, ∞)` and `L > 0` such that:
- `W(2m + 2) := ∑_{j ∈ I} c_j s_j^{2m+2} ≤ 0` for EVERY `m : ℕ` (ONLY even composite layers!),
- `E(L) := ∑_{j ∈ I} c_j s_j exp(s_j L) ≥ η` (with `η > 0`).
Then `∑_{j ∈ I} |c_j| ≥ exp(1) · η · L`. -/
theorem real_tv_barrier_linear {ι : Type*} (I : Finset ι) (c s : ι → ℝ) {L η : ℝ}
    (hL : 0 < L) (hs : ∀ j ∈ I, 0 < s j)
    (heven : ∀ m : ℕ, ∑ j ∈ I, c j * s j ^ (2 * m + 2) ≤ 0)
    (hmain : η ≤ ∑ j ∈ I, c j * (s j * Real.exp (s j * L))) :
    Real.exp 1 * η * L ≤ ∑ j ∈ I, |c j| := by
  have hident : ∀ j ∈ I,
      HasSum (fun m : ℕ ↦
        2 * (L ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) * (c j * s j ^ (2 * m + 2)))
        (c j * (s j * Real.exp (s j * L)) - c j * (s j * Real.exp (-(s j * L)))) := by
    intro j _
    have h0 := (hasSum_odd_pow_div_factorial (s j * L)).mul_left (2 * c j * s j)
    have hval : 2 * c j * s j * ((Real.exp (s j * L) - Real.exp (-(s j * L))) / 2)
        = c j * (s j * Real.exp (s j * L)) - c j * (s j * Real.exp (-(s j * L))) := by ring
    rw [← hval]
    refine h0.congr_fun ?_
    intro m
    rw [mul_pow]
    ring
  have hsum : HasSum
      (fun m : ℕ ↦ 2 * (L ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) *
        (∑ j ∈ I, c j * s j ^ (2 * m + 2)))
      ((∑ j ∈ I, c j * (s j * Real.exp (s j * L))) -
        (∑ j ∈ I, c j * (s j * Real.exp (-(s j * L))))) := by
    rw [← Finset.sum_sub_distrib]
    have h1 := hasSum_sum hident
    refine h1.congr_fun ?_
    intro m
    rw [Finset.mul_sum]
  have hnonpos :
      (∑ j ∈ I, c j * (s j * Real.exp (s j * L))) -
        (∑ j ∈ I, c j * (s j * Real.exp (-(s j * L)))) ≤ 0 := by
    rw [← hsum.tsum_eq]
    apply tsum_nonpos
    intro m
    have hfac : 0 ≤ 2 * (L ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hfac (heven m)
  have hstep : η ≤ ∑ j ∈ I, c j * (s j * Real.exp (-(s j * L))) := by linarith
  have hupper : ∑ j ∈ I, c j * (s j * Real.exp (-(s j * L)))
      ≤ (Real.exp (-1) / L) * ∑ j ∈ I, |c j| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have h1 : c j * (s j * Real.exp (-(s j * L))) ≤ |c j| * (s j * Real.exp (-(s j * L))) := by
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (hs j hj).le (Real.exp_pos _).le)
    have h2 : s j * Real.exp (-(s j * L)) ≤ Real.exp (-1) / L := by
      rw [le_div_iff₀ hL]
      have := mul_exp_neg_le_inv_e (t := s j * L)
      linarith
    calc c j * (s j * Real.exp (-(s j * L)))
        ≤ |c j| * (s j * Real.exp (-(s j * L))) := h1
      _ ≤ |c j| * (Real.exp (-1) / L) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = (Real.exp (-1) / L) * |c j| := mul_comm _ _
  have hcomb : η ≤ (Real.exp (-1) / L) * ∑ j ∈ I, |c j| := hstep.trans hupper
  have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp 1 * η * L
      ≤ Real.exp 1 * ((Real.exp (-1) / L) * ∑ j ∈ I, |c j|) * L := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (Real.exp_pos 1).le) hL.le
    _ = (Real.exp 1 * Real.exp (-1)) * (L / L) * ∑ j ∈ I, |c j| := by ring
    _ = ∑ j ∈ I, |c j| := by rw [hexp1, div_self hL.ne', one_mul, one_mul]

/-- **Theorem 2B (Real-Axis Exponential Barrier When `supp(μ) ⊂ [s_min, ∞)`).**
If in addition `s_j ≥ s_min > 0` and `s_min · L ≥ 1`, then total variation explodes exponentially:
`∑ |c_j| ≥ (η / s_min) · exp(s_min · L)`. -/
theorem real_tv_barrier_exponential {ι : Type*} (I : Finset ι) (c s : ι → ℝ) {L η smin : ℝ}
    (hL : 0 < L) (hsmin : 0 < smin) (hprod : 1 ≤ smin * L)
    (hs : ∀ j ∈ I, smin ≤ s j)
    (heven : ∀ m : ℕ, ∑ j ∈ I, c j * s j ^ (2 * m + 2) ≤ 0)
    (hmain : η ≤ ∑ j ∈ I, c j * (s j * Real.exp (s j * L))) :
    (η / smin) * Real.exp (smin * L) ≤ ∑ j ∈ I, |c j| := by
  have hident : ∀ j ∈ I,
      HasSum (fun m : ℕ ↦
        2 * (L ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) * (c j * s j ^ (2 * m + 2)))
        (c j * (s j * Real.exp (s j * L)) - c j * (s j * Real.exp (-(s j * L)))) := by
    intro j _
    have h0 := (hasSum_odd_pow_div_factorial (s j * L)).mul_left (2 * c j * s j)
    have hval : 2 * c j * s j * ((Real.exp (s j * L) - Real.exp (-(s j * L))) / 2)
        = c j * (s j * Real.exp (s j * L)) - c j * (s j * Real.exp (-(s j * L))) := by ring
    rw [← hval]
    refine h0.congr_fun ?_
    intro m; rw [mul_pow]; ring
  have hsum : HasSum
      (fun m : ℕ ↦ 2 * (L ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) *
        (∑ j ∈ I, c j * s j ^ (2 * m + 2)))
      ((∑ j ∈ I, c j * (s j * Real.exp (s j * L))) -
        (∑ j ∈ I, c j * (s j * Real.exp (-(s j * L))))) := by
    rw [← Finset.sum_sub_distrib]
    exact (hasSum_sum hident).congr_fun (fun m ↦ by rw [Finset.mul_sum])
  have hnonpos :
      (∑ j ∈ I, c j * (s j * Real.exp (s j * L))) -
        (∑ j ∈ I, c j * (s j * Real.exp (-(s j * L)))) ≤ 0 := by
    rw [← hsum.tsum_eq]
    exact tsum_nonpos (fun m ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity) (heven m))
  have hstep : η ≤ ∑ j ∈ I, c j * (s j * Real.exp (-(s j * L))) := by linarith
  have hupper : ∑ j ∈ I, c j * (s j * Real.exp (-(s j * L)))
      ≤ (smin * Real.exp (-(smin * L))) * ∑ j ∈ I, |c j| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hsj_pos : 0 < s j := lt_of_lt_of_le hsmin (hs j hj)
    have h1 : c j * (s j * Real.exp (-(s j * L))) ≤ |c j| * (s j * Real.exp (-(s j * L))) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hsj_pos.le (Real.exp_pos _).le)
    have h2 : s j * Real.exp (-(s j * L)) ≤ smin * Real.exp (-(smin * L)) := by
      have hm := mul_exp_neg_antitone_ge_one hprod
        (mul_le_mul_of_nonneg_right (hs j hj) hL.le)
      have : (s j * Real.exp (-(s j * L))) * L ≤ (smin * Real.exp (-(smin * L))) * L := by
        linarith
      exact le_of_mul_le_mul_right this hL
    calc c j * (s j * Real.exp (-(s j * L)))
        ≤ |c j| * (s j * Real.exp (-(s j * L))) := h1
      _ ≤ |c j| * (smin * Real.exp (-(smin * L))) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = (smin * Real.exp (-(smin * L))) * |c j| := mul_comm _ _
  have hcomb : η ≤ (smin * Real.exp (-(smin * L))) * ∑ j ∈ I, |c j| := hstep.trans hupper
  have hexp : Real.exp (smin * L) * Real.exp (-(smin * L)) = 1 := by rw [← Real.exp_add]; simp
  calc (η / smin) * Real.exp (smin * L)
      ≤ ((smin * Real.exp (-(smin * L))) * ∑ j ∈ I, |c j|) / smin * Real.exp (smin * L) := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hcomb hsmin.le) (Real.exp_pos _).le
    _ = (smin / smin) * (Real.exp (smin * L) * Real.exp (-(smin * L))) * ∑ j ∈ I, |c j| := by ring
    _ = ∑ j ∈ I, |c j| := by rw [div_self hsmin.ne', hexp, one_mul, one_mul]

/-- The exact positive coefficients `c_k(L)` of the right-half-plane dual series
`2/3 L z + 1/3 L z exp(L z) - (1 - exp(-L z)) = ∑_{k ≥ 2} c_k(L) z^k`. -/
def rhpDualCoeff (L : ℝ) (k : ℕ) : ℝ :=
  if k < 2 then 0
  else (L ^ k / ((k - 1).factorial : ℝ)) * ((1 : ℝ) / 3 - ((-1 : ℝ) ^ (k - 1)) / (k : ℝ))

private lemma rhpDualCoeff_nonneg {L : ℝ} (hL : 0 ≤ L) (k : ℕ) : 0 ≤ rhpDualCoeff L k := by
  unfold rhpDualCoeff
  split_ifs with hk
  · exact le_rfl
  · push Not at hk
    apply mul_nonneg (by positivity)
    have h3 : (3 : ℝ) ≤ (k : ℝ) ∨ k = 2 := by
      by_cases h2 : k = 2
      · exact Or.inr h2
      · left; exact_mod_cast (show 3 ≤ k by omega)
    rcases h3 with h3 | rfl
    · have hle : ((-1 : ℝ) ^ (k - 1)) / (k : ℝ) ≤ 1 / 3 := by
        calc ((-1 : ℝ) ^ (k - 1)) / (k : ℝ)
            ≤ 1 / (k : ℝ) := by
              apply div_le_div_of_nonneg_right _ (by linarith)
              rcases Nat.even_or_odd (k - 1) with he | ho
              · rw [Even.neg_one_pow he]
              · rw [Odd.neg_one_pow ho]; norm_num
          _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
      linarith
    · norm_num

/-- Exact complex power-series identity:
`∑_{k=0}^∞ rhpDualCoeff L k · z^k = (2/3) L z + (1/3) L z exp(L z) - (1 - exp(-L z))`. -/
private lemma hasSum_rhpDualCoeff (L : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (rhpDualCoeff L k : ℂ) * z ^ k)
      ((2 / 3 : ℂ) * (L : ℂ) * z + (1 / 3 : ℂ) * (L : ℂ) * z * Complex.exp ((L : ℂ) * z)
        - (1 - Complex.exp (-(L : ℂ) * z))) := by
  have hexpP : HasSum (fun n : ℕ ↦ ((L : ℂ) * z) ^ n / (n.factorial : ℂ))
      (Complex.exp ((L : ℂ) * z)) := by
    simpa [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div] using
      NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) ((L : ℂ) * z)
  have hexpN : HasSum (fun n : ℕ ↦ (-(L : ℂ) * z) ^ n / (n.factorial : ℂ))
      (Complex.exp (-(L : ℂ) * z)) := by
    simpa [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div] using
      NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-(L : ℂ) * z)
  have hexpP_shift : HasSum
      (fun k : ℕ ↦ if k = 0 then (0 : ℂ)
        else (1 / 3 : ℂ) * ((L : ℂ) * z) ^ k / (((k - 1).factorial : ℕ) : ℂ))
      ((1 / 3 : ℂ) * (L : ℂ) * z * Complex.exp ((L : ℂ) * z)) := by
    have hmul := hexpP.mul_left ((1 / 3 : ℂ) * (L : ℂ) * z)
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ite_true, sub_zero]
    refine hmul.congr_fun ?_
    intro n
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    rw [pow_succ']
    ring
  have hlin : HasSum
      (fun k : ℕ ↦ if k = 0 then (-1 : ℂ) else if k = 1 then (2 / 3 : ℂ) * (L : ℂ) * z else 0)
      ((2 / 3 : ℂ) * (L : ℂ) * z - 1) := by
    have h2 : HasSum
        (fun k : ℕ ↦ if k = 0 then (-1 : ℂ) else if k = 1 then (2 / 3 : ℂ) * (L : ℂ) * z else 0)
        (∑ k ∈ Finset.range 2,
          if k = 0 then (-1 : ℂ) else if k = 1 then (2 / 3 : ℂ) * (L : ℂ) * z else 0) :=
      hasSum_sum_of_ne_finset_zero (fun b hb ↦ by
        simp only [Finset.mem_range, not_lt] at hb
        have h0 : b ≠ 0 := by omega
        have h1 : b ≠ 1 := by omega
        simp [h0, h1])
    have hval : (∑ k ∈ Finset.range 2,
        if k = 0 then (-1 : ℂ) else if k = 1 then (2 / 3 : ℂ) * (L : ℂ) * z else 0)
        = (2 / 3 : ℂ) * (L : ℂ) * z - 1 := by
      simp [Finset.sum_range_succ]; ring
    rwa [hval] at h2
  have hcomb := (hlin.add hexpP_shift).add hexpN
  have hsum_val : ((2 / 3 : ℂ) * (L : ℂ) * z - 1)
      + (1 / 3 : ℂ) * (L : ℂ) * z * Complex.exp ((L : ℂ) * z)
      + Complex.exp (-(L : ℂ) * z)
      = (2 / 3 : ℂ) * (L : ℂ) * z + (1 / 3 : ℂ) * (L : ℂ) * z * Complex.exp ((L : ℂ) * z)
        - (1 - Complex.exp (-(L : ℂ) * z)) := by ring
  rw [← hsum_val]
  refine hcomb.congr_fun ?_
  intro k
  unfold rhpDualCoeff
  rcases k with _ | _ | m
  · simp
  · simp; ring
  · have hk2 : ¬ (m + 2 < 2) := by omega
    have h0 : m + 2 ≠ 0 := by omega
    have h1 : m + 2 ≠ 1 := by omega
    simp only [hk2, h0, h1, ite_false]
    have hfac : ((m + 2).factorial : ℂ) = ((m + 2 : ℕ) : ℂ) * ((m + 1).factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub, hfac]
    have hneg : (-(L : ℂ) * z) ^ (m + 2) =
        (-1 : ℂ) ^ (m + 2) * ((L : ℂ) ^ (m + 2) * z ^ (m + 2)) := by
      rw [show -(L : ℂ) * z = (-1 : ℂ) * ((L : ℂ) * z) by ring, mul_pow, mul_pow]
    have hneg' : (-1 : ℂ) ^ (m + 2) = -((-1 : ℂ) ^ (m + 1)) := by
      rw [pow_succ']; ring
    rw [hneg, hneg', mul_pow]
    push_cast
    have h1 : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
    have hinv : ((m : ℂ) + 2) * ((2 : ℂ) + (m : ℂ))⁻¹ = 1 := by
      rw [show (2 : ℂ) + (m : ℂ) = (m : ℂ) + 2 by ring]
      exact mul_inv_cancel₀ h2
    field_simp [h1, h2]
    have hfact :
        (L : ℂ) ^ 2 * (L : ℂ) ^ m * (m : ℂ) * ((2 : ℂ) + (m : ℂ))⁻¹ *
          z ^ 2 * z ^ m * (-1 : ℂ) ^ m * 3
        + (L : ℂ) ^ 2 * (L : ℂ) ^ m * ((2 : ℂ) + (m : ℂ))⁻¹ *
          z ^ 2 * z ^ m * (-1 : ℂ) ^ m * 6
        = (L : ℂ) ^ 2 * (L : ℂ) ^ m * z ^ 2 * z ^ m * (-1 : ℂ) ^ m * 3 *
          (((m : ℂ) + 2) * ((2 : ℂ) + (m : ℂ))⁻¹) := by
      ring
    rw [hinv, mul_one] at hfact
    linear_combination hfact

/-- **Theorem 2C (Universal Complex Right-Half-Plane Total-Variation Barrier).**
Let `μ = ∑_{j ∈ I} c_j δ_{z_j}` be a finitely supported complex measure on the closed right
half-plane `{z ∈ ℂ : Re(z) ≥ 0}` and `L > 0`, `η ≥ 0`. Assume the real layer weights
`W(k) := Re(∑ c_j z_j^k)` satisfy:
- `W(1) = 1`,
- `W(k) ≤ 0` for EVERY `k ≥ 2`,
- `E(L) := Re(∑ c_j z_j exp(L z_j)) ≥ η`.
Then `∑_{j ∈ I} ‖c_j‖ ≥ ((2 + η) / 6) · L`.
(Even at `η = 0`, `∑ ‖c_j‖ ≥ L / 3`!) -/
theorem complex_rhp_tv_barrier {ι : Type*} (I : Finset ι) (c z : ι → ℂ) {L η : ℝ}
    (hL : 0 < L)
    (hre : ∀ j ∈ I, 0 ≤ (z j).re)
    (hW1 : (∑ j ∈ I, c j * z j).re = 1)
    (hWk : ∀ k ≥ 2, (∑ j ∈ I, c j * z j ^ k).re ≤ 0)
    (hmain : η ≤ (∑ j ∈ I, c j * (z j * Complex.exp ((L : ℂ) * z j))).re) :
    ((2 + η) / 6) * L ≤ ∑ j ∈ I, ‖c j‖ := by
  have hterm : ∀ j ∈ I,
      HasSum (fun k : ℕ ↦ (rhpDualCoeff L k : ℂ) * (c j * z j ^ k))
        ((2 / 3 : ℂ) * (L : ℂ) * (c j * z j)
          + (1 / 3 : ℂ) * (L : ℂ) * (c j * (z j * Complex.exp ((L : ℂ) * z j)))
          - c j * (1 - Complex.exp (-(L : ℂ) * z j))) := by
    intro j _
    have h0 := (hasSum_rhpDualCoeff L (z j)).mul_left (c j)
    have hval : c j * ((2 / 3 : ℂ) * (L : ℂ) * z j +
          (1 / 3 : ℂ) * (L : ℂ) * z j * Complex.exp ((L : ℂ) * z j)
          - (1 - Complex.exp (-(L : ℂ) * z j)))
        = (2 / 3 : ℂ) * (L : ℂ) * (c j * z j)
          + (1 / 3 : ℂ) * (L : ℂ) * (c j * (z j * Complex.exp ((L : ℂ) * z j)))
          - c j * (1 - Complex.exp (-(L : ℂ) * z j)) := by ring
    rw [← hval]
    exact h0.congr_fun (fun k ↦ by ring)
  have hsumC : HasSum
      (fun k : ℕ ↦ (rhpDualCoeff L k : ℂ) * ∑ j ∈ I, c j * z j ^ k)
      ((2 / 3 : ℂ) * (L : ℂ) * (∑ j ∈ I, c j * z j)
        + (1 / 3 : ℂ) * (L : ℂ) * (∑ j ∈ I, c j * (z j * Complex.exp ((L : ℂ) * z j)))
        - ∑ j ∈ I, c j * (1 - Complex.exp (-(L : ℂ) * z j))) := by
    have h1 := hasSum_sum hterm
    have hval : ∑ j ∈ I,
          ((2 / 3 : ℂ) * (L : ℂ) * (c j * z j)
            + (1 / 3 : ℂ) * (L : ℂ) * (c j * (z j * Complex.exp ((L : ℂ) * z j)))
            - c j * (1 - Complex.exp (-(L : ℂ) * z j)))
        = (2 / 3 : ℂ) * (L : ℂ) * (∑ j ∈ I, c j * z j)
          + (1 / 3 : ℂ) * (L : ℂ) * (∑ j ∈ I, c j * (z j * Complex.exp ((L : ℂ) * z j)))
          - ∑ j ∈ I, c j * (1 - Complex.exp (-(L : ℂ) * z j)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← hval]
    exact h1.congr_fun (fun k ↦ by rw [Finset.mul_sum])
  have hsumR : HasSum
      (fun k : ℕ ↦ rhpDualCoeff L k * (∑ j ∈ I, c j * z j ^ k).re)
      ((2 / 3) * L * (∑ j ∈ I, c j * z j).re
        + (1 / 3) * L * (∑ j ∈ I, c j * (z j * Complex.exp ((L : ℂ) * z j))).re
        - (∑ j ∈ I, c j * (1 - Complex.exp (-(L : ℂ) * z j))).re) := by
    have hre_map := Complex.reCLM.hasSum hsumC
    have hval : Complex.reCLM
        ((2 / 3 : ℂ) * (L : ℂ) * (∑ j ∈ I, c j * z j)
          + (1 / 3 : ℂ) * (L : ℂ) * (∑ j ∈ I, c j * (z j * Complex.exp ((L : ℂ) * z j)))
          - ∑ j ∈ I, c j * (1 - Complex.exp (-(L : ℂ) * z j)))
        = (2 / 3) * L * (∑ j ∈ I, c j * z j).re
          + (1 / 3) * L * (∑ j ∈ I, c j * (z j * Complex.exp ((L : ℂ) * z j))).re
          - (∑ j ∈ I, c j * (1 - Complex.exp (-(L : ℂ) * z j))).re := by
      simp only [Complex.reCLM_apply, Complex.sub_re, Complex.add_re]
      have hre_mul : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w).re = r * w.re := by intro r w; simp
      have h1 : ((2 / 3 : ℂ) * (L : ℂ) * ∑ j ∈ I, c j * z j).re =
          (2 / 3) * L * (∑ j ∈ I, c j * z j).re := by
        rw [show (2 / 3 : ℂ) * (L : ℂ) = (((2 / 3) * L : ℝ) : ℂ) by push_cast; ring]
        exact hre_mul _ _
      have h2 : ((1 / 3 : ℂ) * (L : ℂ) * ∑ j ∈ I, c j * (z j * Complex.exp ((L : ℂ) * z j))).re =
          (1 / 3) * L * (∑ j ∈ I, c j * (z j * Complex.exp ((L : ℂ) * z j))).re := by
        rw [show (1 / 3 : ℂ) * (L : ℂ) = (((1 / 3) * L : ℝ) : ℂ) by push_cast; ring]
        exact hre_mul _ _
      rw [h1, h2]
    rw [← hval]
    exact hre_map.congr_fun (fun k ↦ by simp [Complex.reCLM_apply])
  have hnonpos :
      (2 / 3) * L * (∑ j ∈ I, c j * z j).re
        + (1 / 3) * L * (∑ j ∈ I, c j * (z j * Complex.exp ((L : ℂ) * z j))).re
        - (∑ j ∈ I, c j * (1 - Complex.exp (-(L : ℂ) * z j))).re ≤ 0 := by
    rw [← hsumR.tsum_eq]
    apply tsum_nonpos
    intro k
    by_cases hk : k < 2
    · simp [rhpDualCoeff, hk]
    · push Not at hk
      exact mul_nonpos_of_nonneg_of_nonpos (rhpDualCoeff_nonneg hL.le k) (hWk k hk)
  have hlow : ((2 + η) / 3) * L ≤ (∑ j ∈ I, c j * (1 - Complex.exp (-(L : ℂ) * z j))).re := by
    rw [hW1] at hnonpos
    nlinarith
  have hup : (∑ j ∈ I, c j * (1 - Complex.exp (-(L : ℂ) * z j))).re ≤ 2 * ∑ j ∈ I, ‖c j‖ := by
    calc (∑ j ∈ I, c j * (1 - Complex.exp (-(L : ℂ) * z j))).re
        ≤ ‖∑ j ∈ I, c j * (1 - Complex.exp (-(L : ℂ) * z j))‖ := Complex.re_le_norm _
      _ ≤ ∑ j ∈ I, ‖c j * (1 - Complex.exp (-(L : ℂ) * z j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ I, ‖c j‖ * 2 := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have hexp_le : ‖Complex.exp (-(L : ℂ) * z j)‖ ≤ 1 := by
            rw [Complex.norm_exp]
            apply Real.exp_le_one_iff.mpr
            have : (-(L : ℂ) * z j).re = -L * (z j).re := by simp
            rw [this]
            nlinarith [hre j hj]
          have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
          calc ‖(1 : ℂ) - Complex.exp (-(L : ℂ) * z j)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(L : ℂ) * z j)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by linarith
            _ = 2 := by norm_num
      _ = 2 * ∑ j ∈ I, ‖c j‖ := by rw [← Finset.sum_mul, mul_comm]
  linarith

end TVBarriers

/-! ## Section 3: Confluent `2m`-Point Prime Certificate & Pointwise Exponential Suppression -/

section ConfluentCertificate

/-- The confluent `2m`-point layer weight:
`W_m^conf(k; r) = r^{k-1} · ∏_{j=1}^{2m-1} (j + 1 - k) / j`. -/
def confluentWeight (m : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  r ^ (k - 1) * ∏ j ∈ Finset.Icc 1 (2 * m - 1), (((j + 1 : ℤ) - (k : ℤ) : ℝ) / (j : ℝ))

theorem confluentWeight_one (m : ℕ) (r : ℝ) : confluentWeight m r 1 = 1 := by
  unfold confluentWeight
  simp only [Nat.sub_self, pow_zero, one_mul]
  apply Finset.prod_eq_one
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hne]
  ring

theorem confluentWeight_zero_range {m k : ℕ} (r : ℝ) (hk1 : 2 ≤ k) (hk2 : k ≤ 2 * m) :
    confluentWeight m r k = 0 := by
  unfold confluentWeight
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (i := k - 1)
  · simp only [Finset.mem_Icc]; omega
  · have hnum : (((k - 1 : ℕ) + 1 : ℤ) - (k : ℤ) : ℝ) = 0 := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      push_cast; rw [hcast]; ring
    rw [hnum, zero_div]

/-- For `k ≥ 2m + 1`, the confluent weight equals `- r^{k-1} · C(k - 2, 2m - 1) ≤ 0`. -/
theorem confluentWeight_eq_neg_choose {m k : ℕ} (hm : 1 ≤ m) (hk : 2 * m + 1 ≤ k) (r : ℝ) :
    confluentWeight m r k = -(r ^ (k - 1) * ((Nat.choose (k - 2) (2 * m - 1) : ℕ) : ℝ)) := by
  unfold confluentWeight
  have hodd : ((-1 : ℝ) ^ (2 * m - 1)) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
  have hprod : ∏ j ∈ Finset.Icc 1 (2 * m - 1), (((j + 1 : ℤ) - (k : ℤ) : ℝ) / (j : ℝ))
      = -((Nat.choose (k - 2) (2 * m - 1) : ℕ) : ℝ) := by
    have hsign : ∀ j ∈ Finset.Icc 1 (2 * m - 1),
        (((j + 1 : ℤ) - (k : ℤ) : ℝ) / (j : ℝ)) =
          (-1 : ℝ) * (((k - 1 - j : ℕ) : ℝ) / (j : ℝ)) := by
      intro j hj
      have hj2 : j ≤ 2 * m - 1 := (Finset.mem_Icc.mp hj).2
      have hcast : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - (j : ℝ) := by
        have hle : 1 + j ≤ k := by omega
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      push_cast
      ring
    rw [Finset.prod_congr rfl hsign, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Finset.Icc 1 (2 * m - 1)).card = 2 * m - 1 := by
      rw [Nat.card_Icc]; omega
    rw [hcard, hodd, neg_one_mul]
    congr 1
    -- Prove ∏_{j=1}^d (n - j + 1) / j = choose n d with n = k - 2, d = 2m - 1
    have hchoose : ∀ (n d : ℕ), d ≤ n →
        (∏ j ∈ Finset.Icc 1 d, (((n + 1 - j : ℕ) : ℝ) / (j : ℝ))) = (Nat.choose n d : ℝ) := by
      intro n d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        rw [show Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.prod_insert (by simp)]
        rw [ih (by omega)]
        have hrec := Nat.choose_succ_right_eq n d
        have hcast_rec : ((Nat.choose n (d + 1) : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)
            = ((Nat.choose n d : ℕ) : ℝ) * ((n - d : ℕ) : ℝ) := by
          exact_mod_cast hrec
        have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub_eq : n + 1 - (d + 1) = n - d := by omega
        rw [hsub_eq]
        field_simp [hd1]
        linarith [hcast_rec]
    have heq_idx : ∀ j ∈ Finset.Icc 1 (2 * m - 1),
        (((k - 1 - j : ℕ) : ℝ) / (j : ℝ)) = ((((k - 2) + 1 - j : ℕ) : ℝ) / (j : ℝ)) := by
      intro j _
      have : k - 1 - j = (k - 2) + 1 - j := by omega
      rw [this]
    rw [Finset.prod_congr rfl heq_idx]
    exact hchoose (k - 2) (2 * m - 1) (by omega)
  rw [hprod]
  ring

theorem confluentWeight_nonpos {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    confluentWeight m r k ≤ 0 := by
  by_cases hle : k ≤ 2 * m
  · rw [confluentWeight_zero_range r hk hle]
  · push Not at hle
    rw [confluentWeight_eq_neg_choose hm hle r]
    have : 0 ≤ r ^ (k - 1) * ((Nat.choose (k - 2) (2 * m - 1) : ℕ) : ℝ) := by positivity
    linarith

/-- **Pointwise Exponential Composite Suppression for `0 ≤ r ≤ 1/2`.**
For every `k ≥ 2m + 1`, `0 ≤ -W_m^conf(k; r) ≤ (1/2) · (2r)^{2m}`. -/
theorem confluentWeight_tail_bound {m k : ℕ} (hm : 1 ≤ m) (hk : 2 * m + 1 ≤ k)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    -confluentWeight m r k ≤ (1 / 2 : ℝ) * (2 * r) ^ (2 * m) := by
  rw [confluentWeight_eq_neg_choose hm hk r, neg_neg]
  have hch_nat : Nat.choose (k - 2) (2 * m - 1) ≤ 2 ^ (k - 2) := by
    calc Nat.choose (k - 2) (2 * m - 1)
        ≤ ∑ i ∈ Finset.range (k - 2 + 1), Nat.choose (k - 2) i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (k - 2) := Nat.sum_range_choose (k - 2)
  have hch : ((Nat.choose (k - 2) (2 * m - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k - 2) := by
    exact_mod_cast hch_nat
  have h2r : 2 * r ≤ 1 := by linarith
  have h2r0 : 0 ≤ 2 * r := by linarith
  have hpow : (2 * r) ^ (k - 1) ≤ (2 * r) ^ (2 * m) :=
    pow_le_pow_of_le_one h2r0 h2r (by omega)
  have hkm : k - 1 = (k - 2) + 1 := by omega
  calc r ^ (k - 1) * ((Nat.choose (k - 2) (2 * m - 1) : ℕ) : ℝ)
      ≤ r ^ (k - 1) * (2 : ℝ) ^ (k - 2) :=
        mul_le_mul_of_nonneg_left hch (pow_nonneg hr0 _)
    _ = (1 / 2 : ℝ) * (2 * r) ^ (k - 1) := by
        rw [hkm, mul_pow, pow_succ, pow_succ]
        ring
    _ ≤ (1 / 2 : ℝ) * (2 * r) ^ (2 * m) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)

/-- **Theorem 3 (Pointwise Certificate Sandwich for `L_m^conf`).**
On ANY finite set `S` of integers `> 1`, letting `π(S) = #{n ∈ S : Ω(n) = 1}`,
`0 ≤ π(S) - ∑_{n ∈ S} W_m^conf(Ω(n); r) ≤ (|S| / 2) · (2r)^{2m}` holds unconditionally! -/
theorem confluent_certificate_sandwich {α : Type*} (S : Finset α) (om : α → ℕ)
    (hom : ∀ a ∈ S, 1 ≤ om a) {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    let piS : ℝ := ((S.filter (fun a ↦ om a = 1)).card : ℝ)
    let L : ℝ := ∑ a ∈ S, confluentWeight m r (om a)
    0 ≤ piS - L ∧ piS - L ≤ ((S.card : ℝ) / 2) * (2 * r) ^ (2 * m) := by
  intro piS L
  have hpi : piS = ∑ a ∈ S, if om a = 1 then (1 : ℝ) else 0 := by
    dsimp only [piS]
    rw [Finset.sum_boole]
  have hdiff : piS - L =
      ∑ a ∈ S, ((if om a = 1 then (1 : ℝ) else 0) - confluentWeight m r (om a)) := by
    rw [hpi, Finset.sum_sub_distrib]
  rw [hdiff]
  constructor
  · apply Finset.sum_nonneg
    intro a ha
    have h1 := hom a ha
    by_cases heq : om a = 1
    · simp only [heq, ite_true, confluentWeight_one]; linarith
    · simp only [heq, ite_false]
      have hge2 : 2 ≤ om a := by omega
      linarith [confluentWeight_nonpos hm hge2 hr0]
  · calc ∑ a ∈ S, ((if om a = 1 then (1 : ℝ) else 0) - confluentWeight m r (om a))
        ≤ ∑ _a ∈ S, (1 / 2 : ℝ) * (2 * r) ^ (2 * m) := by
          apply Finset.sum_le_sum
          intro a ha
          have h1 := hom a ha
          by_cases heq : om a = 1
          · simp only [heq, ite_true, confluentWeight_one, sub_self]; positivity
          · simp only [heq, ite_false, zero_sub]
            by_cases hle : om a ≤ 2 * m
            · rw [confluentWeight_zero_range r (by omega) hle, neg_zero]; positivity
            · push Not at hle
              exact confluentWeight_tail_bound hm hle hr0 hr1
      _ = ((S.card : ℝ) / 2) * (2 * r) ^ (2 * m) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

end ConfluentCertificate

/-! ## Section 4: Divided-Difference Identity & Localized Selberg Chebyshev Reduction -/

section DifferenceAndChebyshev

/-- Exact divided-difference identity for the two-point layer weight:
`W_{a,b}(k) = (b² a^k - a² b^k) / (a b (b - a))` satisfies `W(1) = 1`, `W(2) = 0`, and
`W(k) ≤ 0` for all `k ≥ 3`. -/
theorem two_point_layer_exact {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    let W := fun k : ℕ ↦ (b ^ 2 * a ^ k - a ^ 2 * b ^ k) / (a * b * (b - a))
    W 1 = 1 ∧ W 2 = 0 ∧ ∀ k ≥ 3, W k ≤ 0 := by
  intro W
  have hba : 0 < b - a := sub_pos.mpr hb
  have hbp : 0 < b := ha.trans hb
  have hden : 0 < a * b * (b - a) := mul_pos (mul_pos ha hbp) hba
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [W]; field_simp [hden.ne']
  · dsimp only [W]; rw [show b ^ 2 * a ^ 2 - a ^ 2 * b ^ 2 = 0 by ring, zero_div]
  · intro k hk
    dsimp only [W]
    apply div_nonpos_of_nonpos_of_nonneg _ hden.le
    have hpow : a ^ (k - 2) ≤ b ^ (k - 2) := pow_le_pow_left₀ ha.le hb.le (k - 2)
    have hkm : k = (k - 2) + 2 := by omega
    rw [hkm, pow_add, pow_add]
    have : b ^ 2 * (a ^ (k - 2) * a ^ 2) - a ^ 2 * (b ^ (k - 2) * b ^ 2) =
        a ^ 2 * b ^ 2 * (a ^ (k - 2) - b ^ (k - 2)) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hpow)

/-- **Theorem 4 (Measure-Theoretic Chebyshev Reduction to Selberg's `√X (log X)²` Bound).**
Given a prime-certifying lower bound `L ≤ π` on `[X, 2X]` with smooth center `M(x) ≥ c₀ h / log X`
and localized variance `∫_{x ∈ [X, 2X]} (L(x) - M(x))² dx ≤ C · X · h`, the Lebesgue measure of
the exceptional set `{x ∈ [X, 2X] : π(x) < (1 - ε) c₀ h / log X}` is at most
`(C / (ε² c₀²)) · (X / h) · (log X)²` (which equals `O_ε(√X (log X)²)` at `h = 2√X`). -/
theorem localized_certificate_chebyshev
    {X h C c₀ ε : ℝ} (hX : 1 < X) (hh : 0 < h) (hc₀ : 0 < c₀)
    (hε : 0 < ε)
    {pi L M : ℝ → ℝ}
    (hcert : ∀ x ∈ Icc X (2 * X), L x ≤ pi x)
    (hmain : ∀ x ∈ Icc X (2 * X), c₀ * (h / Real.log X) ≤ M x)
    (hmeas : Measurable (fun x ↦ (L x - M x) ^ 2))
    (hvar : ∫⁻ x in Icc X (2 * X), ENNReal.ofReal ((L x - M x) ^ 2)
              ≤ ENNReal.ofReal (C * X * h)) :
    volume {x ∈ Icc X (2 * X) | pi x < (1 - ε) * (c₀ * (h / Real.log X))}
      ≤ ENNReal.ofReal ((C / (ε ^ 2 * c₀ ^ 2)) * (X / h) * (Real.log X) ^ 2) := by
  have hlog : 0 < Real.log X := Real.log_pos hX
  set δ : ℝ := ε * c₀ * (h / Real.log X)
  have hδ : 0 < δ := by positivity
  have hsub : {x ∈ Icc X (2 * X) | pi x < (1 - ε) * (c₀ * (h / Real.log X))}
      ⊆ {x ∈ Icc X (2 * X) | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((L x - M x) ^ 2)} := by
    intro x ⟨hx, hlt⟩
    refine ⟨hx, ENNReal.ofReal_le_ofReal ?_⟩
    have hLle := hcert x hx
    have hMge := hmain x hx
    have hgap : δ ≤ M x - L x := by
      dsimp only [δ]
      linarith
    have : δ ^ 2 ≤ (M x - L x) ^ 2 := sq_le_sq' (by linarith) hgap
    have hsq : (L x - M x) ^ 2 = (M x - L x) ^ 2 := by ring
    linarith
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Icc X (2 * X)))
    (f := fun x ↦ ENNReal.ofReal ((L x - M x) ^ 2))
    (ENNReal.measurable_ofReal.comp hmeas).aemeasurable (ENNReal.ofReal (δ ^ 2))
  have hvol_eq : volume.restrict (Icc X (2 * X))
      {x | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((L x - M x) ^ 2)}
      = volume {x ∈ Icc X (2 * X) | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((L x - M x) ^ 2)} := by
    rw [Measure.restrict_apply']
    · congr 1; ext x; simp [and_comm]
    · exact measurableSet_Icc
  rw [hvol_eq] at hmarkov
  have hbound : ENNReal.ofReal (δ ^ 2) *
      volume {x ∈ Icc X (2 * X) | pi x < (1 - ε) * (c₀ * (h / Real.log X))}
      ≤ ENNReal.ofReal (C * X * h) := by
    calc ENNReal.ofReal (δ ^ 2) *
            volume {x ∈ Icc X (2 * X) | pi x < (1 - ε) * (c₀ * (h / Real.log X))}
        ≤ ENNReal.ofReal (δ ^ 2) *
            volume {x ∈ Icc X (2 * X) |
              ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((L x - M x) ^ 2)} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ x in Icc X (2 * X), ENNReal.ofReal ((L x - M x) ^ 2) := hmarkov
      _ ≤ ENNReal.ofReal (C * X * h) := hvar
  have hδ2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hδ)
  have hδ2_ne : ENNReal.ofReal (δ ^ 2) ≠ 0 := hδ2_pos.ne'
  have hδ2_top : ENNReal.ofReal (δ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc volume {x ∈ Icc X (2 * X) | pi x < (1 - ε) * (c₀ * (h / Real.log X))}
      ≤ ENNReal.ofReal (C * X * h) / ENNReal.ofReal (δ ^ 2) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hδ2_ne) (Or.inl hδ2_top)).mpr
          (by rw [mul_comm]; exact hbound)
    _ = ENNReal.ofReal ((C * X * h) / δ ^ 2) :=
        (ENNReal.ofReal_div_of_pos (sq_pos_of_pos hδ)).symm
    _ = ENNReal.ofReal ((C / (ε ^ 2 * c₀ ^ 2)) * (X / h) * (Real.log X) ^ 2) := by
        congr 1
        dsimp only [δ]
        field_simp [hε.ne', hc₀.ne', hh.ne', hlog.ne']

end DifferenceAndChebyshev

/-! ## Section 5: Exact Finite-N RMT `U(N/2)` Parity Vanishing Theorem -/

section RMTParityVanishing

/-- Generalized real binomial coefficient `x(x-1)⋯(x-k+1) / k!`. -/
def rChoose (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => rChoose x k * (x - (k : ℝ)) / ((k + 1 : ℕ) : ℝ)

private lemma rChoose_succ_eq (x : ℝ) (k : ℕ) :
    rChoose x (k + 1) = rChoose x k * (x - (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := rfl

private lemma rChoose_pascal (x : ℝ) (k : ℕ) :
    rChoose (x + 1) (k + 1) = rChoose x (k + 1) + rChoose x k := by
  induction k with
  | zero => simp [rChoose]
  | succ k ih =>
    rw [rChoose_succ_eq (x + 1), ih, rChoose_succ_eq x (k + 1), rChoose_succ_eq x k]
    have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [h1, h2]
    ring

/-- Product representation `rChoose x k = ∏_{i=1}^k ((x + 1 - i) / i)`. -/
private lemma rChoose_eq_prod (x : ℝ) (k : ℕ) :
    rChoose x k = ∏ i ∈ Finset.Icc 1 k, ((x + 1 - (i : ℝ)) / (i : ℝ)) := by
  induction k with
  | zero => simp [rChoose]
  | succ k ih =>
    rw [rChoose_succ_eq, ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp)]
    push_cast
    ring

/-- Chu–Vandermonde identity for real arguments:
`∑_{r=0}^n rChoose x r * rChoose y (n - r) = rChoose (x + y) n`. -/
theorem rChoose_chu_vandermonde (x y : ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), rChoose x r * rChoose y (n - r) = rChoose (x + y) n := by
  -- Prove by induction on n via polynomial identity? Even cleaner: induction on n using
  -- the derivative / Pascal shift, OR direct degree-n polynomial identity in x & y!
  -- Wait: use `rChoose` recurrence by multiplying both sides by `(n + 1)`:
  -- `(n + 1) * rChoose (x + y) (n + 1) = (x + y - n) * rChoose (x + y) n`!
  induction n with
  | zero => simp [rChoose]
  | succ n ih =>
    have h1 : ∀ r ∈ Finset.range (n + 2),
        ((n + 1 : ℕ) : ℝ) * (rChoose x r * rChoose y (n + 1 - r))
        = ((r : ℝ) * rChoose x r) * rChoose y (n + 1 - r)
          + rChoose x r * (((n + 1 - r : ℕ) : ℝ) * rChoose y (n + 1 - r)) := by
      intro r hr
      have hle : r ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hcast : ((n + 1 - r : ℕ) : ℝ) = (n + 1 : ℝ) - (r : ℝ) := by
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hcast]; push_cast; ring
    have hmul : ((n + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (n + 2), rChoose x r * rChoose y (n + 1 - r)
        = (∑ r ∈ Finset.range (n + 2), ((r : ℝ) * rChoose x r) * rChoose y (n + 1 - r))
          + (∑ r ∈ Finset.range (n + 2),
              rChoose x r * (((n + 1 - r : ℕ) : ℝ) * rChoose y (n + 1 - r))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    have hstep_r : ∀ (z : ℝ) (m : ℕ),
        ((m + 1 : ℕ) : ℝ) * rChoose z (m + 1) = (z - (m : ℝ)) * rChoose z m := by
      intro z m
      rw [rChoose_succ_eq]
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]
    -- First sum: r = 0 vanishes, reindex r = j + 1 for j ∈ range (n + 1)
    have hsum1 : ∑ r ∈ Finset.range (n + 2), ((r : ℝ) * rChoose x r) * rChoose y (n + 1 - r)
        = ∑ j ∈ Finset.range (n + 1), (x - (j : ℝ)) * (rChoose x j * rChoose y (n - j)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro j _
      have hsub : n + 1 - (j + 1) = n - j := by omega
      rw [hsub]
      have hs := hstep_r x j
      push_cast at hs ⊢
      linarith [congrArg (· * rChoose y (n - j)) hs]
    -- Second sum: r = n + 1 vanishes, keep r ∈ range (n + 1)
    have hsum2 : ∑ r ∈ Finset.range (n + 2),
          rChoose x r * (((n + 1 - r : ℕ) : ℝ) * rChoose y (n + 1 - r))
        = ∑ j ∈ Finset.range (n + 1),
          (y - ((n - j : ℕ) : ℝ)) * (rChoose x j * rChoose y (n - j)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub]
      have hs := hstep_r y (n - j)
      linarith [congrArg (rChoose x j * ·) hs]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib] at hmul
    have hcomb : ∑ j ∈ Finset.range (n + 1),
          ((x - (j : ℝ)) * (rChoose x j * rChoose y (n - j)) +
           (y - ((n - j : ℕ) : ℝ)) * (rChoose x j * rChoose y (n - j)))
        = (x + y - (n : ℝ)) * ∑ j ∈ Finset.range (n + 1), rChoose x j * rChoose y (n - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hle
      rw [hcast]; ring
    rw [hcomb, ih] at hmul
    have hrhs := hstep_r (x + y) n
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_left_cancel₀ hne (hmul.trans hrhs.symm)

private lemma rChoose_neg_two (n : ℕ) : (-1 : ℝ) ^ n * rChoose (-2) n = (n + 1 : ℝ) := by
  induction n with
  | zero => simp [rChoose]
  | succ n ih =>
    rw [rChoose_succ_eq, pow_succ]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (-1 : ℝ) ^ n * (-1) * (rChoose (-2) n * (-2 - (n : ℝ)) / ((n + 1 : ℕ) : ℝ))
        = ((-1 : ℝ) ^ n * rChoose (-2) n) * ((n : ℝ) + 2) / ((n + 1 : ℕ) : ℝ) := by ring
    rw [h1, ih]
    push_cast
    field_simp [hne]
    ring

/-- The hook-product term `g_N(r, b) = (∏_{j=1}^{N-1-r} (1 - b/j)) (∏_{i=1}^r (1 + b/i))`. -/
def hookTerm (N r : ℕ) (b : ℝ) : ℝ :=
  (∏ j ∈ Finset.Icc 1 (N - 1 - r), (1 - b / (j : ℝ))) *
    (∏ i ∈ Finset.Icc 1 r, (1 + b / (i : ℝ)))

private lemma hookTerm_eq_rChoose {N r : ℕ} (hr : r ≤ N - 1) (b : ℝ) :
    hookTerm N r b = (-1 : ℝ) ^ (N - 1) * rChoose (b - 1) (N - 1 - r) * rChoose (-b - 1) r := by
  unfold hookTerm
  have h1 : ∀ j ∈ Finset.Icc 1 (N - 1 - r),
      (1 - b / (j : ℝ)) = (-1 : ℝ) * (((b - 1) + 1 - (j : ℝ)) / (j : ℝ)) := by
    intro j hj
    have hne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    field_simp [hne]; ring
  have h2 : ∀ i ∈ Finset.Icc 1 r,
      (1 + b / (i : ℝ)) = (-1 : ℝ) * (((-b - 1) + 1 - (i : ℝ)) / (i : ℝ)) := by
    intro i hi
    have hne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
    field_simp [hne]; ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const,
      ← rChoose_eq_prod, ← rChoose_eq_prod]
  have hc1 : (Finset.Icc 1 (N - 1 - r)).card = N - 1 - r := by rw [Nat.card_Icc]; omega
  have hc2 : (Finset.Icc 1 r).card = r := by rw [Nat.card_Icc]; omega
  rw [hc1, hc2]
  have hpow : (-1 : ℝ) ^ (N - 1 - r) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (N - 1) := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  calc (-1 : ℝ) ^ (N - 1 - r) * rChoose (b - 1) (N - 1 - r) * ((-1 : ℝ) ^ r * rChoose (-b - 1) r)
      = ((-1 : ℝ) ^ (N - 1 - r) * (-1 : ℝ) ^ r) *
          rChoose (b - 1) (N - 1 - r) * rChoose (-b - 1) r := by
            ring
    _ = (-1 : ℝ) ^ (N - 1) * rChoose (b - 1) (N - 1 - r) * rChoose (-b - 1) r := by rw [hpow]

private lemma sum_hookTerm_eq (N : ℕ) (hN : 1 ≤ N) (b : ℝ) :
    ∑ r ∈ Finset.range N, hookTerm N r b = (N : ℝ) := by
  have hN1 : N = (N - 1) + 1 := by omega
  have hrew : ∑ r ∈ Finset.range N, hookTerm N r b
      = (-1 : ℝ) ^ (N - 1) * ∑ r ∈ Finset.range ((N - 1) + 1),
          rChoose (-b - 1) r * rChoose (b - 1) ((N - 1) - r) := by
    rw [← hN1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrle : r ≤ N - 1 := by have := Finset.mem_range.mp hr; omega
    rw [hookTerm_eq_rChoose hrle b]
    ring
  rw [hrew, rChoose_chu_vandermonde (-b - 1) (b - 1) (N - 1)]
  have hsum_xy : (-b - 1) + (b - 1) = (-2 : ℝ) := by ring
  rw [hsum_xy, rChoose_neg_two (N - 1)]
  have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN1.symm
  exact this

/-- The exact finite-`N` `U(M)` prime-to-`U_b` covariance polynomial at half-cut `N = 2M`:
`P_M(b) = (b / (2M)²) ∑_{r=0}^{M-1} hookTerm (2M) r b`. -/
def rmtHalfCutCov (M : ℕ) (b : ℝ) : ℝ :=
  (b / ((2 * M : ℕ) : ℝ) ^ 2) * ∑ r ∈ Finset.range M, hookTerm (2 * M) r b

/-- The odd part of the finite-dimensional covariance polynomial is linear. -/
theorem rmt_half_cut_parity_vanishing {M : ℕ} (hM : 1 ≤ M) (b : ℝ) :
    rmtHalfCutCov M b - rmtHalfCutCov M (-b) = b / ((2 * M : ℕ) : ℝ) := by
  unfold rmtHalfCutCov
  have hneg : ∀ r ∈ Finset.range M,
      hookTerm (2 * M) r (-b) = hookTerm (2 * M) (2 * M - 1 - r) b := by
    intro r hr
    have hlt : r < M := Finset.mem_range.mp hr
    unfold hookTerm
    have h1 : 2 * M - 1 - (2 * M - 1 - r) = r := by omega
    rw [h1, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro i _; ring
    · apply Finset.prod_congr rfl; intro j _; ring
  have hsum_neg : ∑ r ∈ Finset.range M, hookTerm (2 * M) r (-b)
      = ∑ r ∈ Finset.Ico M (2 * M), hookTerm (2 * M) r b := by
    rw [Finset.sum_congr rfl hneg]
    refine Finset.sum_bij (fun r _ ↦ 2 * M - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr
      have hlt : r < M := Finset.mem_range.mp hr
      simp only [Finset.mem_Ico]; omega
    · intro r1 hr1 r2 hr2 heq
      have h1 : r1 < M := Finset.mem_range.mp hr1
      have h2 : r2 < M := Finset.mem_range.mp hr2
      omega
    · intro y hy
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hy
      refine ⟨2 * M - 1 - y, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hcomb : (∑ r ∈ Finset.range M, hookTerm (2 * M) r b) +
      (∑ r ∈ Finset.range M, hookTerm (2 * M) r (-b))
      = ∑ r ∈ Finset.range (2 * M), hookTerm (2 * M) r b := by
    rw [hsum_neg, ← Finset.sum_union]
    · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro r hr1 hr2
      have := Finset.mem_range.mp hr1
      have := (Finset.mem_Ico.mp hr2).1
      omega
  have htotal : (b / ((2 * M : ℕ) : ℝ) ^ 2) * ∑ r ∈ Finset.range M, hookTerm (2 * M) r b
      - (-b / ((2 * M : ℕ) : ℝ) ^ 2) * ∑ r ∈ Finset.range M, hookTerm (2 * M) r (-b)
      = (b / ((2 * M : ℕ) : ℝ) ^ 2) *
          ((∑ r ∈ Finset.range M, hookTerm (2 * M) r b) +
           (∑ r ∈ Finset.range M, hookTerm (2 * M) r (-b))) := by ring
  rw [htotal, hcomb, sum_hookTerm_eq (2 * M) (by omega) b]
  have hne : ((2 * M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]

end RMTParityVanishing

end LegendreConjecture.SharpRHPrimeFreeConstants

end
end
