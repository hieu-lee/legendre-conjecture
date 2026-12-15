module

public import LegendreConjecture.Erdos385Exceptions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Covering the exceptions for Erdős 385 by shorter intervals -/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Finset

/-- Exceptions in an interval specified by its first element and length. -/
def intervalExceptions (a Y h : ℕ) : Finset ℕ :=
  (Ico a (a + Y)).filter fun n => F n ≤ n + h

/-- Pick the leftmost remaining endpoint. The intervals to its right cover the
original set, while the intervals of the same length to the left are disjoint. -/
theorem separated_cover (S : Finset ℕ) {H : ℕ} (hH : 0 < H) :
    ∃ T ⊆ S, (∀ m ∈ T, ∀ n ∈ T, m < n → m + H ≤ n) ∧
      ∀ n ∈ S, ∃ m ∈ T, m ≤ n ∧ n < m + H := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨∅, by simp, by simp, by simp [h]⟩
    let x := S.min' h
    have hx : x ∈ S := min'_mem S h
    let U := S.filter fun n => x + H ≤ n
    have hU : U ⊂ S := by
      refine ⟨filter_subset _ _, fun he => ?_⟩
      have := (mem_filter.mp (he hx)).2
      omega
    obtain ⟨T, hT, hs, hc⟩ := ih U hU
    have ht : ∀ m ∈ T, x + H ≤ m := fun m hm => (mem_filter.mp (hT hm)).2
    refine ⟨insert x T, insert_subset hx (hT.trans hU.1), ?_, ?_⟩
    · intro m hm n hn hmn
      rcases mem_insert.mp hm with rfl | hm <;> rcases mem_insert.mp hn with he | hn
      · omega
      · exact ht n hn
      · have := ht m hm
        omega
      · exact hs m hm n hn hmn
    · intro n hn
      by_cases he : x + H ≤ n
      · obtain ⟨m, hm, hl, hr⟩ := hc n (mem_filter.mpr ⟨hn, he⟩)
        exact ⟨m, mem_insert_of_mem hm, hl, hr⟩
      · exact ⟨x, mem_insert_self _ _, min'_le _ _ hn, lt_of_not_ge he⟩

theorem count_from_cover {S T : Finset ℕ} {h H : ℕ} {B : ℝ}
    (he : ∀ n ∈ S, F n ≤ n + h)
    (hc : ∀ n ∈ S, ∃ m ∈ T, m ≤ n ∧ n < m + H)
    (hb : ∀ m ∈ T, ((intervalExceptions m H h).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ T.card * B := by
  have hsub : S ⊆ T.biUnion (fun m => intervalExceptions m H h) := by
    intro n hn
    obtain ⟨m, hm, hl, hr⟩ := hc n hn
    exact mem_biUnion.mpr ⟨m, hm, mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, hr⟩, he _ hn⟩⟩
  calc
    _ ≤ ∑ m ∈ T, ((intervalExceptions m H h).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _m ∈ T, B := sum_le_sum hb
    _ = _ := by simp

/-- A separated selection spends one full block at the doubled margin per point. -/
theorem separated_cost {a Y H h : ℕ} {T : Finset ℕ} (ha : H ≤ a)
    (hh : h ≤ H) (ht : T ⊆ intervalExceptions a Y h)
    (hs : ∀ m ∈ T, ∀ n ∈ T, m < n → m + H ≤ n) :
    T.card * H ≤ (intervalExceptions (a - H) (Y + H) (2 * H)).card := by
  let block (n : ℕ) := Ico (n + 1 - H) (n + 1)
  have info (n : ℕ) (hn : n ∈ T) := mem_filter.mp (ht hn)
  have hd : (T : Set ℕ).PairwiseDisjoint block := by
    intro m hm n hn hmn
    apply Finset.disjoint_left.mpr
    intro k hkm hkn
    have hm' := mem_Ico.mp hkm
    have hn' := mem_Ico.mp hkn
    rcases lt_or_gt_of_ne hmn with h | h
    · have := hs m hm n hn h
      omega
    · have := hs n hn m hm h
      omega
  have hsub : T.biUnion block ⊆ intervalExceptions (a - H) (Y + H) (2 * H) := by
    intro k hk
    obtain ⟨n, hn, hkn⟩ := mem_biUnion.mp hk
    obtain ⟨hi, he⟩ := info n hn
    have hi' := mem_Ico.mp hi
    have hkn' := mem_Ico.mp hkn
    have := (monotone_F (by omega : k ≤ n)).trans he
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hc (n : ℕ) (hn : n ∈ T) : (block n).card = H := by
    have := (mem_Ico.mp (info n hn).1).1
    rw [show block n = Ico (n + 1 - H) (n + 1) from rfl, Nat.card_Ico]
    omega
  have hbound := card_le_card hsub
  rw [card_biUnion hd, sum_congr rfl hc, sum_const, smul_eq_mul] at hbound
  exact hbound

/-- Exact failure set for the monotone countermodel on a power-of-two block. -/
theorem modelReach_exact {X h k : ℕ} (hpow : X = 2 ^ k) (hX : 64 ≤ X)
    (hh : h ≤ X.sqrt / 4) :
    ((Icc X (2 * X)).filter fun n => modelReach n ≤ n + h) =
      insert X (Icc (2 * X - h) (2 * X)) := by
  have hsmall := Nat.sqrt_le_self X
  have hx : Nat.clog 2 X = k := by rw [hpow, Nat.clog_pow 2 k (by decide)]
  have hp : 2 ^ (k + 1) = 2 * X := by rw [pow_succ, hpow, mul_comm]
  ext n
  simp only [mem_filter, mem_Icc, mem_insert]
  by_cases hn : n = X
  · subst n
    simp [modelReach, hx, ← hpow]
    omega
  by_cases hi : X < n ∧ n ≤ 2 * X
  · have hclog : Nat.clog 2 n = k + 1 := by
      have hl : ¬ Nat.clog 2 n ≤ k := by
        rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), ← hpow]
        omega
      have hu := Nat.clog_le_of_le_pow (show n ≤ 2 ^ (k + 1) by omega)
      omega
    have h₀ : 8 ≤ X.sqrt := Nat.le_sqrt'.mpr hX
    have h₁ : X.sqrt ≤ (n - 1).sqrt := Nat.sqrt_le_sqrt (by omega)
    rw [modelReach, hclog, hp]
    omega
  · omega

theorem modelReach_exact_card {X h k : ℕ} (hpow : X = 2 ^ k) (hX : 64 ≤ X)
    (hh : h ≤ X.sqrt / 4) :
    ((Icc X (2 * X)).filter fun n => modelReach n ≤ n + h).card = h + 2 := by
  have := Nat.sqrt_le_self X
  rw [modelReach_exact hpow hX hh, card_insert_of_notMem, Nat.card_Icc]
  · omega
  · rw [mem_Icc]
    omega

end LegendreConjecture.Erdos385
