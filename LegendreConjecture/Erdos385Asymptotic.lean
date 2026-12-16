module

public import LegendreConjecture.Erdos385Narrow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One exceptional set for all relative precisions

The loss in the number of exceptional square cells can grow arbitrarily
slowly. The convergence rate of the overshoot is not effective.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Filter Finset

open Classical in
def indicesInBlock (E : Set ℕ) (T : ℕ) : Finset ℕ :=
  (Ico T (2 * T)).filter (· ∈ E)

private def precision (k : ℕ) : ℝ := 1 - 1 / (k + 1 : ℝ)

private theorem precision_mono : Monotone precision := by
  intro i j hij
  unfold precision
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) _

private def poor (k : ℕ) : Set ℕ :=
  {t | ∃ n ∈ Ico (t ^ 2) ((t + 1) ^ 2), (F n : ℝ) ≤ n + precision k * Real.sqrt n}

private theorem poor_mono {i j : ℕ} (h : i ≤ j) : poor i ⊆ poor j := by
  rintro t ⟨n, hn, he⟩
  exact ⟨n, hn, he.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (precision_mono h) (Real.sqrt_nonneg _)) _)⟩

/-- A precision is eligible at t when the count bound already holds on
every scale large enough to contain t. -/
private def eligible (ω : ℕ → ℝ) (t k : ℕ) : Prop :=
  ∀ T : ℕ, t ≤ 2 * T →
    ((indicesInBlock (poor k) T).card : ℝ) ≤ ω T * (1 + Real.log T)^3

open Classical in
private def level (ω : ℕ → ℝ) (t : ℕ) : ℕ :=
  ((range (t + 1)).filter (eligible ω t)).sup id

private theorem level_mono (ω : ℕ → ℝ) : Monotone (level ω) := by
  classical
  intro t u htu
  apply Finset.sup_mono
  intro k hk
  obtain ⟨hk, he⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨range_mono (Nat.succ_le_succ htu) hk,
    fun T hT => he T (htu.trans hT)⟩

private theorem eventually_eligible (rh : RiemannHypothesis) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) (k : ℕ) : ∀ᶠ t : ℕ in atTop, eligible ω t k := by
  classical
  have h₀ : 0 ≤ precision k := sub_nonneg.mpr
    (div_le_self zero_le_one (by simp))
  have h₁ : precision k < 1 := sub_lt_self _ (by positivity)
  obtain ⟨C, _, hb⟩ := square_interval_gain_of_rh rh h₀ h₁
  have h : ∀ᶠ T : ℕ in atTop,
      ((indicesInBlock (poor k) T).card : ℝ) ≤ ω T * (1 + Real.log T)^3 := by
    filter_upwards [hb, hω.eventually (eventually_ge_atTop C)] with T hT hC
    obtain ⟨B, _, hc, hg⟩ := hT
    have hsub : indicesInBlock (poor k) T ⊆ B := by
      intro t ht
      obtain ⟨ht, n, hn, hfail⟩ := mem_filter.mp ht
      exact of_not_not fun h => hfail.not_gt (hg t ht h n hn)
    have hl := Real.log_natCast_nonneg T
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (hc.trans (mul_le_mul_of_nonneg_right hC (by positivity)))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (2 * T₀)] with t ht T hT
  exact hT₀ T (by omega)

/-- The same omitted set of square indices works for every precision.
For instance, take ω(T) = 1 + log T to omit at most (1 + log T)^4
indices in a late dyadic block. -/
theorem asymptotic_square_gain_of_rh (rh : RiemannHypothesis)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    ∃ E : Set ℕ,
      (∀ᶠ T : ℕ in atTop, ((indicesInBlock E T).card : ℝ) ≤ ω T * (1 + Real.log T)^3) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, n.sqrt ∉ E →
        |((F n : ℝ) - n) - Real.sqrt n| < ε * Real.sqrt n := by
  classical
  let E := {t | t ∈ poor (level ω t)}
  refine ⟨E, ?_, ?_⟩
  · obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (eventually_eligible rh hω 0)
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hsub : indicesInBlock E T ⊆ indicesInBlock (poor (level ω (2 * T))) T := by
      intro t ht
      obtain ⟨ht, he⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨ht, poor_mono (level_mono ω (mem_Ico.mp ht).2.le) he⟩
    let A := (range (2 * T + 1)).filter (eligible ω (2 * T))
    have hA : A.Nonempty :=
      ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), hT₀ _ (by omega)⟩⟩
    obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup A hA id
    have he' : level ω (2 * T) = k := he
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [he']
    exact (mem_filter.mp hk).2 T le_rfl
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hprec : 1 - ε < precision k := by
      have hpos : 0 < (k : ℝ) + 1 := by positivity
      have hlt : 1 / ((k : ℝ) + 1) < ε :=
        (div_lt_iff₀ hpos).mpr (by nlinarith [(div_lt_iff₀ hε).mp hk])
      unfold precision
      linarith
    filter_upwards [tendsto_nat_sqrt_atTop.eventually (eventually_eligible rh hω k),
      tendsto_nat_sqrt_atTop.eventually (eventually_ge_atTop k),
      eventually_gt_atTop (0 : ℕ)] with n he hn hpos hgood
    have hlevel : k ≤ level ω n.sqrt :=
      Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩)
    have hn' : n ∈ Ico (n.sqrt ^ 2) ((n.sqrt + 1) ^ 2) :=
      mem_Ico.mpr ⟨Nat.sqrt_le' n, Nat.lt_succ_sqrt' n⟩
    have hlo : (n : ℝ) + precision k * Real.sqrt n < F n :=
      lt_of_not_ge fun h => hgood (poor_mono hlevel ⟨n, hn', h⟩)
    have hroot : ((n - 1).sqrt : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (Nat.sqrt_le' (n - 1)).trans (Nat.sub_le _ _))
    have hle : (F n : ℝ) ≤ n + Real.sqrt n := by
      have h : F n ≤ n + (n - 1).sqrt :=
        (F_le_window_cap n).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)
      exact (Nat.cast_le.mpr h).trans (by push_cast; linarith)
    rw [abs_of_nonpos (by linarith)]
    linarith [mul_lt_mul_of_pos_right hprec (by positivity : 0 < Real.sqrt n)]

end LegendreConjecture.Erdos385
