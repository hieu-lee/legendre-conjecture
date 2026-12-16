module

public import LegendreConjecture.Erdos385Narrow
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous disjoint prime-pair covers

At a slightly reduced margin, one product works on a whole block of
endpoints. A bounded number of blocks covers the square interval. We can
choose many alternatives in every block simultaneously, with no prime
used in two slots anywhere in the table.
-/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Finset Filter

/-- The last few blocks can be empty. Clamp their anchors to the last
endpoint, so the matching problem has a fixed rectangular index set. -/
def blockAnchor (t B i : ℕ) : ℕ :=
  t ^ 2 + min (i * (t / B + 1)) (2 * t)

def tableSlots (B m : ℕ) : Finset (ℕ × ℕ) := range (2 * B + 1) ×ˢ range m

def primePairAt (a h : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.1 * z.2 < a ∧ a + h < z.1 * z.2 + z.1

def pairFactors (z : ℕ × ℕ) : Finset ℕ := {z.1, z.2}

structure CoverTable (t h B m : ℕ) (f : ℕ × ℕ → ℕ × ℕ) : Prop where
  pos : 0 < B
  valid : ∀ u ∈ tableSlots B m, primePairAt (blockAnchor t B u.1) (h + t / B) (f u)
  disjoint : ∀ u ∈ tableSlots B m, ∀ v ∈ tableSlots B m, u ≠ v →
    Disjoint (pairFactors (f u)) (pairFactors (f v))

private theorem anchor_mem (t B i : ℕ) : blockAnchor t B i ∈ Ico (t ^ 2) ((t + 1) ^ 2) := by
  rw [mem_Ico, blockAnchor, show (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 by ring]
  omega

private theorem anchor_for {t B n : ℕ} (hb : 0 < B)
    (hn : n ∈ Ico (t ^ 2) ((t + 1) ^ 2)) :
    ∃ i ∈ range (2 * B + 1), blockAnchor t B i ≤ n ∧ n ≤ blockAnchor t B i + t / B := by
  rw [mem_Ico, show (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 by ring] at hn
  let u := n - t ^ 2
  let d := t / B + 1
  have hd : 0 < d := Nat.succ_pos _
  have hu : u ≤ 2 * t := by unfold u; omega
  have ht : t < B * d := by
    have he := Nat.div_add_mod t B
    have hr := Nat.mod_lt t hb
    unfold d
    rw [Nat.mul_add, mul_one]
    omega
  let i := u / d
  have hi : i < 2 * B :=
    (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_assoc]; omega)
  have he : d * i + u % d = u := Nat.div_add_mod _ _
  rw [mul_comm d i] at he
  have hr := Nat.mod_lt u hd
  refine ⟨i, mem_range.mpr (by omega), ?_⟩
  have hmin : blockAnchor t B i = t ^ 2 + i * d := by
    unfold blockAnchor
    rw [min_eq_left (by change i * d ≤ 2 * t; omega)]
  rw [hmin]
  unfold d u at *
  omega

/-- Any choice of one slot in each row gives a complete certificate with
at most 2B+1 distinct smaller primes. -/
theorem CoverTable.choose {t h B m : ℕ} {f : ℕ × ℕ → ℕ × ℕ} (ht : CoverTable t h B m f)
    (j : ℕ → ℕ) (hj : ∀ i ∈ range (2 * B + 1), j i < m) :
    let P := (range (2 * B + 1)).image (fun i => (f (i, j i)).1)
    P.card ≤ 2 * B + 1 ∧ ∃ ρ, cellMinors (t ^ 2) (2 * t + 1) h P ρ = 1 := by
  dsimp only
  refine ⟨card_image_le.trans (by rw [card_range]), ?_⟩
  rw [← bridge_iff_unit_minor, show t ^ 2 + (2 * t + 1) = (t + 1) ^ 2 by ring]
  apply bridge_of_hits
  intro n hn
  obtain ⟨i, hi, hlo, hhi⟩ := anchor_for ht.pos hn
  obtain ⟨hp, hq, hpq, hl, hu⟩ := ht.valid (i, j i)
    (mem_product.mpr ⟨hi, mem_range.mpr (hj i hi)⟩)
  dsimp only at hl hu
  exact ⟨_, mem_image_of_mem (fun i => (f (i, j i)).1) hi, primeHit_iff_product.mpr
    ⟨_, hp, hpq, by rwa [hq.minFac_eq], hl.trans_le hlo, by omega⟩⟩

private theorem fill_pairs {t H : ℕ} {κ : ℝ} (ht : SquareSupply t H κ)
    (a : ℕ × ℕ → ℕ) (ha : ∀ i, a i ∈ Ico (t ^ 2) ((t + 1) ^ 2))
    (S : Finset (ℕ × ℕ))
    (hS : 2 * S.card * (Real.log (4 * (t : ℝ))) ^ 2 ≤ κ * t) :
    ∃ f : ℕ × ℕ → ℕ × ℕ, (∀ i ∈ S, primePairAt (a i) H (f i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (pairFactors (f i)) (pairFactors (f j)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => (0, 0), by simp⟩
  | @insert i S hi ih =>
    have hc : (S.card : ℝ) ≤ (↑(insert i S).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (subset_insert _ _))
    have hsmall := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg _)).trans hS
    obtain ⟨f, hf, hd⟩ := ih hsmall
    let used := S.biUnion fun j => pairFactors (f j)
    have hc' : used.card ≤ 2 * S.card := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _j ∈ S, 2 := by
          apply sum_le_sum
          intro j _
          exact (card_insert_le _ _).trans (by simp)
        _ = _ := by simp [mul_comm]
    have hused : (used.card : ℝ) * (Real.log (4 * (t : ℝ))) ^ 2 ≤ κ * t :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc' : (used.card : ℝ) ≤ 2 * S.card)
        (sq_nonneg _)).trans hsmall
    obtain ⟨p, q, hp, hq, hg⟩ := ht.avoid used hused (ha i)
    have hnew (j) (hj : j ∈ S) : Disjoint (pairFactors (p, q)) (pairFactors (f j)) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      have hzU : z ∈ used := mem_biUnion.mpr ⟨j, hj, hz'⟩
      simp only [pairFactors, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hp hzU
      · exact hq hzU
    let g (j : ℕ × ℕ) := if j = i then (p, q) else f j
    have hgi : g i = (p, q) := ite_eq_left rfl
    have hgj (j) (hj : j ∈ S) : g j = f j := ite_eq_right (by rintro rfl; contradiction)
    refine ⟨g, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [hgi]
        exact hg
      · rw [hgj _ hj]
        exact hf _ hj
    · intro j hj k hk hne
      rcases mem_insert.mp hj with rfl | hj' <;> rcases mem_insert.mp hk with rfl | hk
      · exact (hne rfl).elim
      · rw [hgi, hgj _ hk]
        exact hnew _ hk
      · rw [hgj _ hj', hgi]
        exact (hnew _ hj').symm
      · rw [hgj _ hj', hgj _ hk]
        exact hd _ hj' _ hk hne

theorem table_of_supply {t h H B m : ℕ} {κ : ℝ} (ht : SquareSupply t H κ)
    (hB : 0 < B) (hh : h + t / B ≤ H)
    (hm : 2 * (2 * (B : ℝ) + 1) * m * (Real.log (4 * (t : ℝ))) ^ 2 ≤ κ * t) :
    ∃ f, CoverTable t h B m f := by
  obtain ⟨f, hf, hd⟩ := fill_pairs (ht.mono hh) (fun i => blockAnchor t B i.1)
    (fun _ => anchor_mem ..) (tableSlots B m) (by
      rw [tableSlots, card_product, card_range, card_range]
      push_cast
      linarith only [hm])
  exact ⟨f, hB, hf, hd⟩

/-- For fixed c below one, the number of rows is bounded independently
of the square index. Each row has order t / log² t available choices. -/
theorem disjoint_tables_of_rh (rh : RiemannHypothesis) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ B : ℕ, 0 < B ∧ ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∃ E ⊆ Ico T (2 * T), (E.card : ℝ) ≤ C * (1 + Real.log T)^3 ∧
      ∀ t ∈ Ico T (2 * T), t ∉ E → ∀ m : ℕ, (m : ℝ) * (Real.log (4 * (t : ℝ))) ^ 2 ≤ η * t →
        ∃ f, CoverTable t ⌊c * t⌋₊ B m f := by
  classical
  obtain ⟨b, hcb, hb⟩ := exists_between hc'
  obtain ⟨κ, hk, C, hC, hbound⟩ := nearOptimalSquares_of_rh rh hb
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / (b - c))
  have hbc := sub_pos.mpr hcb
  have hBp : 0 < (B : ℝ) := (by positivity : (0 : ℝ) < 1 / (b - c)).trans hB
  have hBp' : 0 < B := Nat.cast_pos.mp hBp
  let R : ℝ := 2 * (2 * (B : ℝ) + 1)
  have hR : 0 < R := by unfold R; positivity
  refine ⟨B, hBp', κ / R, by positivity, C, hC, ?_⟩
  filter_upwards [hbound] with T hT
  refine ⟨_, filter_subset _ _, hT, ?_⟩
  intro t ht hE m hm
  have hs : SquareSupply t ⌊b * t⌋₊ κ :=
    of_not_not fun h => hE (mem_filter.mpr ⟨ht, h⟩)
  refine table_of_supply hs hBp' ?_ ?_
  · apply Nat.le_floor
    push_cast
    have hct := Nat.floor_le (mul_nonneg hc (Nat.cast_nonneg t))
    have hlt := (div_lt_iff₀ hbc).mp hB
    have hd : ((t / B : ℕ) : ℝ) ≤ (b - c) * t := by
      have hm : ((t / B : ℕ) : ℝ) * B ≤ t := by exact_mod_cast Nat.div_mul_le_self t B
      apply le_of_mul_le_mul_right _ hBp
      exact hm.trans (by nlinarith [mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg t)])
    linarith
  · rw [div_mul_eq_mul_div] at hm
    have hw := (le_div_iff₀ hR).mp hm
    unfold R at hw
    linarith only [hw]

end LegendreConjecture.Erdos385
