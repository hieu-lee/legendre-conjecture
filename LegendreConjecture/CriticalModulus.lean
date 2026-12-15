module

public import LegendreConjecture.CriticalFactors
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrarily small moduli of continuity above the Lipschitz endpoint

Each stage has a slope bound independent of its location. At large distances use
instead its sup norm, which can be made arbitrarily small by moving it farther out.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Complex Finset Filter Euler

/-- This includes every modulus increasing faster than the identity at zero,
even when the ratio tends to infinity arbitrarily slowly. -/
structure Loss (ω : ℝ → ℝ) : Prop where
  mono : MonotoneOn ω (Set.Ioi 0)
  pos : ∀ d, 0 < d → 0 < ω d
  large : ∀ C : ℝ, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d → C * h ≤ ω h

namespace Move

variable {L q : ℕ} (P : Move L q)

def A := sites L P.b

def B := P.A.image P.f

def row (a : Twist) (s : ℂ) := charge P.A a s - charge P.B a s

theorem source {p : ℕ} (hp : p ∈ P.A) :
    p.Prime ∧ P.N ^ 2 ≤ p ∧ p ≤ (2 * P.N) ^ 2 := by
  obtain ⟨h, hl, hu⟩ := mem_sites.mp hp
  exact ⟨h, Nat.le_sqrt'.mp (P.lower.trans hl),
    (Nat.sqrt_lt'.mp (hu.trans_le P.upper)).le⟩

theorem within {p : ℕ} (hp : p ∈ P.A ∪ P.B) :
    p.Prime ∧ P.N ^ 2 ≤ p ∧ p ≤ (2 * P.N) ^ 2 := by
  rcases mem_union.mp hp with h | h
  · exact P.source h
  obtain ⟨r, hr, rfl⟩ := mem_image.mp h
  obtain ⟨hp, hl, hu, _⟩ := P.target r hr
  exact ⟨hp, hl, hu⟩

theorem distinct : Disjoint P.A P.B := by
  apply disjoint_left.mpr
  intro p hp hp'
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hp'
  exact (P.target _ hr).2.2.2.1 hp

theorem paired (a : Twist) (s : ℂ) :
    P.row a s = ∑ p ∈ P.A, (factor a p s - factor a (P.f p) s) := by
  rw [row, charge, charge, B, A, sum_image P.inj, sum_sub_distrib]
  rfl

private theorem point {p : ℕ} (hp : p ∈ P.A ∪ P.B) :
    p.Prime ∧ 4 ≤ p ∧ size p ≤ 1 / P.N ∧ Real.log p ≤ 4 * Real.log P.N := by
  obtain ⟨hp, hl, hu⟩ := P.within hp
  have hN := P.large
  have hn : 0 < P.N := by omega
  have hn' : 2 ≤ (P.N : ℝ) := by exact_mod_cast (show 2 ≤ P.N by omega)
  refine ⟨hp, by nlinarith, (size_anti (by positivity) hl).trans (exp_square _ hn).le, ?_⟩
  have hlog := Real.log_le_log (by exact_mod_cast hp.pos) (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by positivity)] at hlog
  linarith only [hlog, Real.log_le_log (by norm_num) hn']

theorem mass_le :
    ∑ p ∈ P.A ∪ P.B, size p ≤ 2 * P.A.card / (P.N : ℝ) := by
  refine (sum_le_sum fun p hp ↦ (P.point hp).2.2.1).trans ?_
  rw [sum_const, nsmul_eq_mul, card_union_of_disjoint P.distinct, B, A,
    card_image_of_injOn P.inj,
    Nat.cast_add]
  exact le_of_eq (by ring)

theorem row_size {a : Twist} (ha : unitBound a) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖P.row a s‖ ≤ 4 * P.A.card / (P.N : ℝ) := by
  have step (p : ℕ) (hp : p ∈ P.A ∪ P.B) : ‖factor a p s‖ ≤ 2 * (1 / P.N) := by
    obtain ⟨h, h4, he, _⟩ := P.point hp
    exact (factor_bound ha h h4 hs).trans (by gcongr)
  rw [paired]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ P.A, (2 * (1 / (P.N : ℝ)) + 2 * (1 / P.N)) := by
      refine sum_le_sum fun p hp ↦ (norm_sub_le _ _).trans
        (add_le_add (step p (mem_union_left _ hp))
          (step _ (mem_union_right _ (mem_image_of_mem _ hp))))
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem row_lip {a : Twist} (ha : unitBound a) {s t : ℂ} (hs : 1 / 2 ≤ s.re)
    (ht : 1 / 2 ≤ t.re) :
    ‖P.row a s - P.row a t‖ ≤ 288 * L * ‖s - t‖ := by
  have hn : 0 < (P.N : ℝ) := by exact_mod_cast (show 0 < P.N by have := P.large; omega)
  let c := 8 * Real.log P.N / P.N * ‖s - t‖
  have step (p : ℕ) (hp : p ∈ P.A ∪ P.B) : ‖factor a p s - factor a p t‖ ≤ c := by
    obtain ⟨h, h4, he, hl⟩ := P.point hp
    refine (factor_lip ha h h4 hs ht).trans ?_
    calc
      _ ≤ 2 * (1 / (P.N : ℝ) * (‖s - t‖ * (4 * Real.log P.N))) := by
        have := size_pos p
        have := Real.log_natCast_nonneg p
        gcongr
      _ = c := by unfold c; ring
  rw [paired, paired, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ P.A, (c + c) := by
      refine sum_le_sum fun p hp ↦ ?_
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (add_le_add (step p (mem_union_left _ hp))
        (step _ (mem_union_right _ (mem_image_of_mem _ hp))))
    _ = 16 * (P.A.card * Real.log P.N) / (P.N : ℝ) * ‖s - t‖ := by
      rw [sum_const, nsmul_eq_mul]; unfold c; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mpr ?_) (norm_nonneg _)
      unfold A
      linarith only [P.cost]

/-- The common threshold contains no dependence on the values of the twist. -/
structure Fits (ω : ℝ → ℝ) (ε : ℝ) : Prop where
  mass : 8 * (P.A.card : ℝ) / P.N ≤ ε
  matched : 8 * width L q * P.A.card / (P.N : ℝ) ≤ ε
  regular : ∀ a, unitBound a → ∀ s t : ℂ, 1 / 2 ≤ s.re → 1 / 2 ≤ t.re → s ≠ t →
    ‖P.row a s - P.row a t‖ ≤ ε * ω ‖s - t‖

theorem matched_bound {ω : ℝ → ℝ} {ε : ℝ} (hf : P.Fits ω ε)
    {a : Twist} (ha : unitBound a) {s : ℂ} {δ : ℝ} (hd : 0 < δ)
    (hs : δ ≤ s.re) (hx : 1 ≤ δ * Real.log P.N) (he : ∀ p ∈ P.A, a p = a (P.f p)) :
    ‖P.row a s‖ ≤ ε * (min (P.N : ℝ) ‖s‖ / (P.N : ℝ) ^ (2 * δ)) := by
  have hn : 0 < P.N := by have := P.large; omega
  rw [paired]
  refine (norm_sum_le _ _).trans ?_
  let D := min (4 : ℝ) (8 * width L q * ‖s‖ / P.N)
  calc
    _ ≤ ∑ _p ∈ P.A, D / (P.N : ℝ) ^ (2 * δ) := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨h, hl, _⟩ := P.source hp
      obtain ⟨hr, hl', _⟩ := P.target p hp
      exact paired_bound hn h hr hl hl' (P.near p hp).1
        (P.near p hp).2 ha (he _ hp) hd hs hx
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rcases min_choice (P.N : ℝ) ‖s‖ with hm | hm <;> rw [hm]
      · have ht := (div_le_iff₀ (by positivity : 0 < (P.N : ℝ))).mp hf.mass
        have hl : D ≤ 4 := min_le_left _ _
        nlinarith only [ht, Nat.cast_nonneg (α := ℝ) P.A.card,
          mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) P.A.card)]
      · calc
          _ ≤ P.A.card * (8 * width L q * ‖s‖ / P.N) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
          _ = (8 * width L q * P.A.card / (P.N : ℝ)) * ‖s‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hf.matched (norm_nonneg _)

private theorem small {ε D : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Move L q, N = P.N →
      D * P.A.card / (P.N : ℝ) ≤ ε := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (D * (18 * L) / ε)] with N h P e
  subst N
  have hn := P.large
  have hn' : 0 < (P.N : ℝ) := by positivity
  have hl : 0 < Real.log P.N := Real.log_pos (by exact_mod_cast (show 1 < P.N by omega))
  have hb := (div_le_iff₀ hε).mp (show D * (18 * L) / ε ≤ Real.log P.N from h)
  rw [div_le_iff₀ hn']
  apply le_of_mul_le_mul_right _ hl
  unfold A
  linarith only [mul_le_mul_of_nonneg_left P.cost hD, mul_le_mul_of_nonneg_right hb hn'.le]

theorem exists_fitting {ω : ℝ → ℝ} (hw : Loss ω) {ε : ℝ} (hε : 0 < ε)
    (hL : 0 < L) (hq : 0 < q) (M : ℕ) :
    ∃ P : Move L q, M ≤ P.N ∧ P.Fits ω ε := by
  obtain ⟨d, hd, h⟩ := hw.large (288 * L / ε)
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (((small (L := L) (q := q) (D := 8) (by norm_num) hε).and
      (small (D := 8 * (width L q : ℝ)) (by positivity) hε)).and
      (small (D := 8) (by norm_num) (mul_pos hε (hw.pos d hd))))
  obtain ⟨P, hP⟩ := move_exists hL hq (max M m)
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm _ (le_trans (le_max_right _ _) hP)
  refine ⟨P, le_trans (le_max_left _ _) hP, h1 P rfl, h2 P rfl, ?_⟩
  intro a ha s t hs ht hne
  have hp := norm_sub_pos_iff.mpr hne
  rcases lt_or_ge ‖s - t‖ d with hlt | hle
  · refine (P.row_lip ha hs ht).trans ?_
    rw [mul_comm ε, ← div_le_iff₀ hε, mul_div_right_comm]
    exact h _ hp hlt
  · refine (norm_sub_le _ _).trans ((add_le_add (P.row_size ha hs) (P.row_size ha ht)).trans ?_)
    rw [show 4 * (P.A.card : ℝ) / P.N + 4 * (P.A.card : ℝ) / P.N =
      8 * (P.A.card : ℝ) / P.N by ring]
    exact (h3 P rfl).trans (mul_le_mul_of_nonneg_left (hw.mono hd hp hle) hε.le)

end Move

end LegendreConjecture.Critical
