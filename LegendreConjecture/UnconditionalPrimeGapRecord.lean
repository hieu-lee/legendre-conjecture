module

public import LegendreConjecture.Frontier.Exceptions
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Large-value algebra and the transfer from dyadic gap mass to Legendre runs

The analytic estimate for the gap mass is a hypothesis of the transfer theorem.
The local algebra does not invoke the external Dirichlet-polynomial theorems.
-/

@[expose] public section

namespace LegendreConjecture.UnconditionalPrimeGapRecord

open Finset Filter Set intervalIntegral GapPacking

/-- Exact soundness of direct-`w` interval inversion for any LVT inequality
`c₀ + k * a * (c₁ + c₂ * ν) ≥ t` with `c₂ > 0`, `c₁ ≤ 0`,
and `a_lo ≤ a`. -/
theorem direct_w_lvt_sound {c₀ c₁ c₂ k a a_lo ν t : ℝ}
    (hc₁ : c₁ ≤ 0) (hc₂ : 0 < c₂) (hk : 0 < k) (ha : a_lo ≤ a)
    (hLVT : t ≤ c₀ + k * a * (c₁ + c₂ * ν)) :
    (t - c₀ - c₁ * k * a_lo) / (c₂ * k) ≤ a * ν := by
  have hden : 0 < c₂ * k := mul_pos hc₂ hk
  rw [div_le_iff₀ hden]
  have h1 : c₁ * k * a ≤ c₁ * k * a_lo := by
    have hck : c₁ * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc₁ hk.le
    exact mul_le_mul_of_nonpos_left ha hck
  nlinarith

/-- Exact soundness of coupled `(2w - a)` interval inversion for any LVT inequality
`c₀ + k * a * (c₁ + c₂ * ν) ≥ t` with `c₂ > 0`, `2 * (-c₁) / c₂ ≤ 1`,
and `a ≤ a_hi`.
The coefficient of `a` in `2aν - a` is `(-2 c₁ / c₂ - 1) ≤ 0`, minimizing at `a_hi`! -/
theorem coupled_u_lvt_sound {c₀ c₁ c₂ k a a_hi ν t : ℝ}
    (hc₂ : 0 < c₂) (hk : 0 < k) (hcoeff : -2 * c₁ ≤ c₂) (ha : a ≤ a_hi)
    (hLVT : t ≤ c₀ + k * a * (c₁ + c₂ * ν)) :
    2 * (t - c₀) / (c₂ * k) - (1 + 2 * c₁ / c₂) * a_hi ≤ 2 * (a * ν) - a := by
  have hden : 0 < c₂ * k := mul_pos hc₂ hk
  have h1 : 2 * (t - c₀) / (c₂ * k) ≤ 2 * a * ν + (2 * c₁ / c₂) * a := by
    rw [div_le_iff₀ hden]
    have hc2ne : c₂ ≠ 0 := hc₂.ne'
    have hexp : (2 * a * ν + 2 * c₁ / c₂ * a) * (c₂ * k) =
        2 * (k * a * (c₁ + c₂ * ν)) := by field_simp; ring
    rw [hexp]
    linarith
  have h2 : 0 ≤ 1 + 2 * c₁ / c₂ := by
    rw [show (1 : ℝ) + 2 * c₁ / c₂ = (c₂ + 2 * c₁) / c₂ by field_simp]
    exact div_nonneg (by linarith) hc₂.le
  have h3 : (1 + 2 * c₁ / c₂) * a ≤ (1 + 2 * c₁ / c₂) * a_hi :=
    mul_le_mul_of_nonneg_left ha h2
  linarith

/-- Exact `Z`-invariance of `2 Z ν_Z - Z` for the zeta 4th moment, 12th moment,
and Bourgain subconvexity bound: the dependence on `Z` cancels identically! -/
theorem zeta_coupled_u_invariance (Z ν τ t : ℝ) :
    (t ≤ τ + Z * (4 * ν - 2) → (t - τ) / 2 ≤ 2 * (Z * ν) - Z) ∧
    (t ≤ 2 * τ + Z * (12 * ν - 6) → (t - 2 * τ) / 6 ≤ 2 * (Z * ν) - Z) ∧
    (Z / 2 - (13 / 84 : ℝ) * τ ≤ Z * ν → -(13 / 42 : ℝ) * τ ≤ 2 * (Z * ν) - Z) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- Continuous monotone `t`-grid certification: if `B` is monotone on `[t_lo, t_hi]`
and `B(t_lo) > t_hi + margin`, then `B(t) > t + margin` for EVERY real `t ∈ [t_lo, t_hi]`. -/
theorem monotone_t_grid_sound {B : ℝ → ℝ} {t_lo t_hi margin : ℝ}
    (hmono : MonotoneOn B (Icc t_lo t_hi))
    (hcert : t_hi + margin < B t_lo) :
    ∀ t ∈ Icc t_lo t_hi, t + margin < B t := by
  intro t ht
  have h1 : B t_lo ≤ B t := hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  linarith [ht.2]

/-- Continuous tiny-`t` Huxley diagonal lemma (eliminating Heath-Brown / Järviniemi Lemma 5.8):
if `k * a ≥ 1/4 + t_diag` and `0 ≤ t ≤ t_diag`, then Huxley's LVT
`t ≤ max (2 k a ν) (1/2 + k a (6 ν - 2))` forces `a ν ≥ t / (2 k)` on the
entire interval `[0, t_diag]`. -/
theorem huxley_tiny_t_diagonal {k a ν t t_diag : ℝ}
    (hk : 0 < k) (hka : 1 / 4 + t_diag ≤ k * a) (ht : t ≤ t_diag)
    (hHux : t ≤ max (2 * k * a * ν) (1 / 2 + k * a * (6 * ν - 2))) :
    t / (2 * k) ≤ a * ν := by
  have h2k : 0 < 2 * k := by linarith
  rw [div_le_iff₀ h2k]
  rcases le_max_iff.mp hHux with hdiag | hoff
  · linarith
  · linarith

/-- Exact Buchstab box integral for `1/x` and `1/x^2`, strictly improving Järviniemi's
`(b - a) / a` and `(b - a) / a^2` bounds. -/
theorem exact_box_integrals {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, x⁻¹) = Real.log (b / a) ∧
    (∫ x in a..b, x ^ (-2 : ℝ)) = a⁻¹ - b⁻¹ ∧
    Real.log (b / a) ≤ (b - a) / a ∧
    a⁻¹ - b⁻¹ ≤ (b - a) / a ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact integral_inv_of_pos ha hb
  · have hzero : (0 : ℝ) ∉ uIcc a b := by
      rw [uIcc_of_le hab]; intro h; linarith [h.1]
    rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
    have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one, Real.rpow_neg_one]
    ring
  · have hpos : 0 < b / a := div_pos hb ha
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hsub : b / a - 1 = (b - a) / a := by field_simp
    linarith
  · have h1 : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
    rw [h1]
    have hden : a ^ 2 ≤ a * b := by nlinarith
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (sq_pos_of_pos ha) hden

/-- The diagonal survives an additive exponent error from length and coefficient factors. -/
theorem huxley_tiny_t_diagonal_with_error {k a w t t₀ e : ℝ}
    (hk : 0 < k) (ha : 1 / 4 + t₀ ≤ k * a) (ht : t ≤ t₀) (he : 0 ≤ e)
    (h : t - e ≤ max (2 * k * w) (1 / 2 - 2 * k * a + 6 * k * w)) :
    (t - e) / (2 * k) ≤ w := by
  rw [div_le_iff₀ (by linarith : 0 < 2 * k)]
  rcases le_max_iff.mp h with h | h
  · linarith
  · linarith

/-- The three Guth--Maynard exponents in length-deficit coordinates. -/
theorem guth_maynard_translation (a w τ : ℝ) :
    (2 * a - 2 * (a - w) = 2 * w) ∧
    ((18 / 5 : ℝ) * a - 4 * (a - w) = 4 * w - 2 / 5 * a) ∧
    (τ + (12 / 5 : ℝ) * a - 4 * (a - w) = τ + 4 * w - 8 / 5 * a) := by
  exact ⟨by ring, by ring, by ring⟩

/-- The mixed term in Guth--Maynard Proposition 12.1. -/
theorem guth_maynard_prop12_1_translation (a ν τ : ℝ) :
    τ * (6 * (1 - ν) - 21 / 5) + a * (46 / 5 - 12 * (1 - ν)) =
      9 / 5 * τ - 14 / 5 * a + (12 * a - 6 * τ) * ν := by
  ring

/-- The remaining Chen--Gupta--Li term after specializing the modulus to one. -/
theorem chen_gupta_li_translation (a w τ : ℝ) (ha : 0 ≤ a) :
    τ / 2 + 3 * a - 4 * (a - w) = τ / 2 + 4 * w - a ∧
    τ + 2 * a - 4 * (a - w) ≤ τ + 4 * w - 8 / 5 * a := by
  constructor <;> linarith

/-- At the same length and height, the newer bounds can improve on Huxley's bound. -/
theorem large_values_improve_huxley :
    max (5 / 24 : ℝ) (max (1 / 4) (1 / 4)) <
      max (5 / 24) (7 / 24) := by
  norm_num

/-- Every point of a box whose exponent sum is one triggers the cofactor guard. -/
theorem cofactor_one_simplex_guard {ι : Type*} (s : Finset ι) {lo x hi : ι → ℝ}
    (hl : ∀ i ∈ s, lo i ≤ x i) (hh : ∀ i ∈ s, x i ≤ hi i)
    (hs : ∑ i ∈ s, x i = 1) :
    (∑ i ∈ s, lo i) ≤ 1 ∧ 1 ≤ ∑ i ∈ s, hi i := by
  exact ⟨hs ▸ sum_le_sum hl, hs ▸ sum_le_sum hh⟩

/-- Four short groups below total length exponent one half cannot contain two large pairs. -/
theorem four_short_pieces_impossible {a b c d : ℝ}
    (h : a + b + c + d < 1 / 2) :
    ¬ ((1 / 4 ≤ a + b ∧ 1 / 4 ≤ c + d) ∨ (1 / 4 ≤ a + c ∧ 1 / 4 ≤ b + d) ∨
      (1 / 4 ≤ a + d ∧ 1 / 4 ≤ b + c)) := by
  rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> linarith

/-- Lower rectangle bounds for the same two positive integrands. -/
theorem box_integral_lower_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ (∫ x in a..b, x⁻¹) ∧
    (b - a) / b ^ 2 ≤ ∫ x in a..b, x ^ (-2 : ℝ) := by
  have hb : 0 < b := ha.trans_le hab
  rw [(exact_box_integrals ha hab).1, (exact_box_integrals ha hab).2.1]
  constructor
  · have hpos : 0 < a / b := div_pos ha hb
    have hl := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div ha.ne' hb.ne'] at hl
    rw [Real.log_div hb.ne' ha.ne']
    have he : a / b - 1 = -((b - a) / b) := by field_simp; ring
    linarith
  · rw [show a⁻¹ - b⁻¹ = (b-a)/(a*b) by field_simp]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (mul_pos ha hb) (by nlinarith)

/-- Any finite bad set with this cardinality budget leaves a contiguous block in `[N,2N)`. -/
theorem pigeonhole_consecutive_run {N L : ℕ} (bad : Finset ℕ)
    (hsize : (bad.card + 1) * L ≤ N) :
    ∃ a : ℕ, N ≤ a ∧ a + L ≤ 2 * N ∧ ∀ n ∈ Finset.Ico a (a + L), n ∉ bad := by
  classical
  by_contra! h
  let start (j : Fin (bad.card + 1)) := N + j.val * L
  have witness (j : Fin (bad.card + 1)) :
      ∃ n ∈ Finset.Ico (start j) (start j + L), n ∈ bad := by
    have hj := (Nat.mul_le_mul_right L j.isLt).trans hsize
    rw [Nat.succ_mul] at hj
    exact h (start j) (by simp [start]) (by dsimp [start]; omega)
  choose f hblock hbad using witness
  let g (j : Fin (bad.card + 1)) : bad := ⟨f j, hbad j⟩
  have hordered {i j : Fin (bad.card + 1)} (hij : i < j) : f i < f j := by
    have hle := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (Fin.lt_def.mp hij))
    rw [Nat.succ_mul] at hle
    have hi := (mem_Ico.mp (hblock i)).2
    have hj := (mem_Ico.mp (hblock j)).1
    dsimp [start] at hi hj
    omega
  have hinj : Function.Injective g := fun i j heq =>
    (lt_trichotomy i j).elim (fun hlt => ((hordered hlt).ne (congrArg Subtype.val heq)).elim)
      (fun hcases => hcases.elim id
        (fun hgt => ((hordered hgt).ne (congrArg Subtype.val heq.symm)).elim))
  have hcard := Fintype.card_le_of_injective g hinj
  simp at hcard

/-- The gap-mass input at exponent `α`, stated with its asymptotic quantifiers. -/
def DyadicGapMassBound (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℝ in atTop, squareRootGapMass x ≤ C * x ^ (α + ε)

/-- Divide the enclosing dyadic mass by the width of one Legendre interval. -/
theorem eventually_bad_count {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hmass : DyadicGapMassBound α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ((emptyIndices N).card : ℝ) ≤ C * (N : ℝ) ^ (2 * α - 1 + ε) := by
  let β := α + ε / 2
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  obtain ⟨C, hC, hmass⟩ := hmass (ε / 2) (by positivity)
  change ∀ᶠ x : ℝ in atTop, squareRootGapMass x ≤ C * x ^ β at hmass
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine ⟨3 * C * (2 : ℝ) ^ β, by positivity, ?_⟩
  filter_upwards [(hlim.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually hmass,
    hlim.eventually hmass, (hlim.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually hmass,
    eventually_ge_atTop (2 : ℕ)] with N h₀ h₁ h₂ hN
  let X : ℝ := (N : ℝ) ^ 2
  have hX : 0 ≤ X := sq_nonneg _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change squareRootGapMass (X / 2) ≤ C * (X / 2) ^ β at h₀
  change squareRootGapMass X ≤ C * X ^ β at h₁
  change squareRootGapMass (2 * X) ≤ C * (2 * X) ^ β at h₂
  have hst {Y : ℝ} (hy0 : 0 ≤ Y) (hy : Y ≤ 2 * X)
      (h : squareRootGapMass Y ≤ C * Y ^ β) :
      squareRootGapMass Y ≤ C * (2 * X) ^ β :=
    h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0 hy hβ) hC.le)
  have hleft := hst (Y := X / 2) (by positivity) (by linarith) h₀
  have hmid := hst hX (by linarith) h₁
  have hbound := missed_count_le_three_gap_masses hN
  change _ ≤ squareRootGapMass (X / 2) + squareRootGapMass X + squareRootGapMass (2 * X)
    at hbound
  apply (le_of_mul_le_mul_right _ hN0)
  calc
    ((emptyIndices N).card : ℝ) * N ≤ ((emptyIndices N).card : ℝ) * (2 * N + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ 3 * C * (2 * X) ^ β := by linarith
    _ = (3 * C * (2 : ℝ) ^ β * (N : ℝ) ^ (2 * α - 1 + ε)) * N := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hX]
      dsimp [X]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      have he : ((2 : ℕ) : ℝ) * β = (2 * α - 1 + ε) + 1 := by dsimp [β]; ring
      rw [he, Real.rpow_add_one hN0.ne']
      ring

/-- An eventual gap-mass bound gives the two exponents and an explicit good run. -/
theorem world_record_exponent_chain {α ε : ℝ} (hα : 1 / 2 ≤ α)
    (hε : 0 < ε) (hε' : ε < 2 - 2 * α)
    (hmass : DyadicGapMassBound α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ((emptyIndices N).card : ℝ) ≤ C * (N : ℝ) ^ (2 * α - 1 + ε) ∧
      ∃ a L : ℕ, N ≤ a ∧ a + L ≤ 2 * N ∧
        c * (N : ℝ) ^ (2 - 2 * α - ε) ≤ L ∧
        ∀ n ∈ Finset.Ico a (a + L), (primesBetweenSquares n).Nonempty := by
  let q := 2 * α - 1 + ε
  let r := 2 - 2 * α - ε
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨C, hC, hcount⟩ := eventually_bad_count (by linarith : 0 ≤ α) hε hmass
  let D := 2 * (C + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  refine ⟨C, 1 / (2 * D), hC, by positivity, ?_⟩
  filter_upwards [hcount, hlim.eventually_ge_atTop (2 * D), eventually_ge_atTop (1 : ℕ)]
    with N hcount hlarge hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  let y := (N : ℝ) ^ r / D
  let L := ⌊y⌋₊
  have hy : 2 ≤ y := (le_div_iff₀ hD).mpr hlarge
  have hfloor : (L : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hceil : y < (L : ℝ) + 1 := Nat.lt_floor_add_one y
  have hM : ((emptyIndices N).card : ℝ) + 1 ≤ (C + 1) * (N : ℝ) ^ q := by
    linarith [Real.one_le_rpow hn hq]
  have hmul :
      ((emptyIndices N).card + 1 : ℝ) * L ≤ (C + 1) * (N : ℝ) ^ q * y := by
    exact mul_le_mul hM hfloor (Nat.cast_nonneg _) (by positivity)
  have heq : (C + 1) * (N : ℝ) ^ q * y = N / 2 := by
    have hDne : C + 1 ≠ 0 := by positivity
    dsimp [y, D]
    calc
      _ = ((N : ℝ) ^ q * (N : ℝ) ^ r) / 2 := by field_simp
      _ = _ := by
        rw [← Real.rpow_add hn0, show q + r = 1 by dsimp [q, r]; ring, Real.rpow_one]
  have hsize : ((emptyIndices N).card + 1) * L ≤ N := by
    exact_mod_cast (show ((emptyIndices N).card + 1 : ℝ) * L ≤ N by linarith)
  obtain ⟨a, ha₁, ha₂, hgood⟩ := exists_run_of_prime_cells hsize
  refine ⟨hcount, ⟨a, L, ha₁, ha₂, ?_, hgood⟩⟩
  have halg : 1 / (2 * D) * (N : ℝ) ^ r = y / 2 := by dsimp [y]; field_simp
  rw [halg]
  linarith

/-- Exact rational exponents at the two proposed gap-mass benchmarks. -/
theorem benchmark_exponents :
    (549 / 1000 : ℝ) < 11 / 20 ∧ (11 / 20 : ℝ) < 57 / 100 ∧
    (2 * (549 / 1000 : ℝ) - 1 = 49 / 500) ∧
    (2 - 2 * (549 / 1000 : ℝ) = 451 / 500) ∧
    (2 * (11 / 20 : ℝ) - 1 = 1 / 10) ∧ (2 - 2 * (11 / 20 : ℝ) = 9 / 10) := by
  norm_num

end LegendreConjecture.UnconditionalPrimeGapRecord

end
