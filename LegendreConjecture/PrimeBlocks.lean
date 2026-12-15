module

public import LegendreConjecture.SquareIntervalUpper
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At root scale N = m³ 2ᵐ we group the roots in [N,2N) into m³ runs. -/

@[expose] public section

namespace LegendreConjecture.Euler

open Finset Filter

def base (m : ℕ) : ℕ := m ^ 3 * 2 ^ m

def band (m : ℕ) : Finset ℕ :=
  ((2 * base m) ^ 2).primesLE \ ((base m) ^ 2).primesLE

def label (m p : ℕ) : ℕ := p.sqrt / 2 ^ m

/-- Richness refers to the original primes in the individual square cells of this run. -/
noncomputable def rich (m b : ℕ) : Finset ℕ :=
  {n ∈ Ico (base m) (2 * base m) | n / 2 ^ m = b ∧
    (1 / 2 : ℝ) * base m < (primesBetweenSquares n).card * Real.log (base m)}

noncomputable def occupied (m : ℕ) : Finset ℕ :=
  {b ∈ Ico (m ^ 3) (2 * m ^ 3) | 2 ^ m < 64 * (rich m b).card}

theorem mem_band {m p : ℕ} :
    p ∈ band m ↔ p.Prime ∧ base m ^ 2 < p ∧ p ≤ (2 * base m) ^ 2 := by
  rw [band, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  grind

theorem base_ge {m : ℕ} (hm : 1 ≤ m) : 2 ^ m ≤ base m :=
  Nat.le_mul_of_pos_left _ (by positivity : 0 < m ^ 3)

theorem base_step (m : ℕ) : 2 * base m ≤ base (m + 1) := by
  unfold base
  rw [pow_succ 2 m, mul_comm 2 (m ^ 3 * _), mul_assoc]
  gcongr
  omega

theorem card_band_le {m : ℕ} (hm : 1 ≤ m) : (band m).card ≤ (2 ^ m) ^ 14 := by
  have hs : band m ⊆ Ioc 0 ((2 * base m) ^ 2) := fun p hp ↦
    mem_Ioc.mpr ⟨(mem_band.mp hp).1.pos, (mem_band.mp hp).2.2⟩
  have htop : 2 * base m ≤ (2 ^ m) ^ 5 := by
    have hb : 2 ≤ (2 : ℕ) ^ m := Nat.one_lt_two_pow (by omega)
    unfold base
    rw [show (2 ^ m : ℕ) ^ 5 = 2 ^ m * ((2 ^ m) ^ 3 * 2 ^ m) by ring]
    exact Nat.mul_le_mul hb (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Ioc, Nat.sub_zero]
  exact (Nat.pow_le_pow_left htop 2).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by positivity) (by decide))

theorem label_cell {m b p : ℕ} (hb : b ∈ occupied m) (hp : p.Prime)
    (hlo : (b * 2 ^ m) ^ 2 < p) (hhi : p < ((b + 1) * 2 ^ m) ^ 2) :
    p ∈ band m ∧ label m p = b := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_filter.mp hb).1
  have hd : 0 < (2 : ℕ) ^ m := by positivity
  refine ⟨mem_band.mpr ⟨hp, lt_of_le_of_lt ?_ hlo, le_trans hhi.le ?_⟩, le_antisymm ?_ ?_⟩
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hl) _
  · rw [base, ← mul_assoc]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hu) _
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr (Nat.sqrt_lt'.mpr hhi))
  · exact (Nat.le_div_iff_mul_le hd).mpr (Nat.le_sqrt'.mpr hlo.le)

private theorem rich_capacity (m b : ℕ) : (rich m b).card ≤ 2 ^ m := by
  have h : rich m b ⊆ Ico (b * 2 ^ m) ((b + 1) * 2 ^ m) := by
    intro n hn
    have he := (mem_filter.mp hn).2.1
    rw [mem_Ico, ← Nat.le_div_iff_mul_le (by positivity), ← Nat.div_lt_iff_lt_mul (by positivity)]
    omega
  exact (card_le_card h).trans (by rw [Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left])

/-- A positive fraction of the runs contain a positive fraction of prime-rich cells. -/
theorem many_occupied : ∀ᶠ m : ℕ in atTop, m ^ 3 < 64 * (occupied m).card := by
  have ht : Tendsto base atTop atTop := tendsto_atTop_mono'
    atTop (eventually_ge_atTop 1 |>.mono fun m hm ↦ Nat.lt_two_pow_self.le.trans (base_ge hm))
      tendsto_id
  have hv := ht.eventually (eventually_many_prime_rich_square_intervals
    (b := 1 / 2) (r := 1 / 32) (by norm_num) (by norm_num) (by norm_num))
  filter_upwards [hv] with m hm
  let S := {n ∈ Ico (base m) (2 * base m) |
    (1 / 2 : ℝ) * base m < (primesBetweenSquares n).card * Real.log (base m)}
  let B := Ico (m ^ 3) (2 * m ^ 3)
  have hS : base m < 32 * S.card := by
    change 1 / 32 * (base m : ℝ) < (S.card : ℝ) at hm
    exact_mod_cast (show (base m : ℝ) < 32 * S.card by linarith)
  have hmap (n : ℕ) (hn : n ∈ S) : n / 2 ^ m ∈ B := by
    obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
    rw [mem_Ico, Nat.le_div_iff_mul_le (by positivity), Nat.div_lt_iff_lt_mul (by positivity)]
    exact ⟨hl, by rwa [mul_assoc]⟩
  have he : S.card = ∑ b ∈ B, (rich m b).card := by
    rw [card_eq_sum_card_fiberwise hmap]
    refine sum_congr rfl fun b _ ↦ ?_
    simp [S, rich, filter_filter, and_comm]
  have hb : ∑ b ∈ B, 64 * (rich m b).card ≤
      ∑ b ∈ B, (2 ^ m + if 2 ^ m < 64 * (rich m b).card then 64 * 2 ^ m else 0) := by
    refine sum_le_sum fun b _ ↦ ?_
    split <;> have := rich_capacity m b <;> omega
  rw [← mul_sum, ← he, sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul] at hb
  have hc : B.card = m ^ 3 := by simp [B]; omega
  rw [hc] at hb
  change 64 * S.card ≤ m ^ 3 * 2 ^ m + (occupied m).card * (64 * 2 ^ m) at hb
  unfold base at hS
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (2 : ℕ) ^ m by positivity)
  linarith

end LegendreConjecture.Euler
