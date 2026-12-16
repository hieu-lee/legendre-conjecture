module

public import LegendreConjecture.Erdos385Volume
import Mathlib.Tactic.ByContra

/-! # Short certificates for the height comparison

An ordered cover of a cell yields a unit determinant. A single exception
in the inner cell would force every such determinant to be exponentially
large. The search may use arbitrary prime pairs or rough composite quotients.
-/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Finset Filter

/-- A certificate for a half-open interval. At each step one product
reaches every endpoint from `x` up to, but excluding, `y`. -/
inductive Bridge (P : Finset ℕ) (h b : ℕ) : ℕ → Prop where
  | done {x : ℕ} (hx : b ≤ x) : Bridge P h b x
  | step {x y p q : ℕ} (hmem : p ∈ P) (hp : p.Prime) (hpq : p ≤ q)
      (hq : p ≤ q.minFac) (hl : p * q < x) (hxy : x < y)
      (hu : y + h ≤ p * q + p) (next : Bridge P h b y) : Bridge P h b x

/-- The two-prime specialization used by the interval checker. -/
theorem Bridge.pair {P : Finset ℕ} {x y p q h b : ℕ} (hmem : p ∈ P)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (hl : p * q < x)
    (hxy : x < y) (hu : y + h ≤ p * q + p) (next : Bridge P h b y) : Bridge P h b x :=
  .step hmem hp hpq (by rwa [hq.minFac_eq]) hl hxy hu next

theorem Bridge.hit {P : Finset ℕ} {a h b : ℕ} (hc : Bridge P h b a)
    {n : ℕ} (hn : n ∈ Ico a b) : ∃ p ∈ P, primeHit n h p := by
  induction hc with
  | done hx =>
    rw [mem_Ico] at hn
    omega
  | @step x y p q hmem hp hpq hq hl hxy hu next ih =>
    rw [mem_Ico] at hn
    by_cases hy : n < y
    · exact ⟨p, hmem, primeHit_iff_product.mpr ⟨q, hp, hpq, hq, by omega, by omega⟩⟩
    · exact ih (mem_Ico.mpr ⟨by omega, hn.2⟩)

theorem Bridge.gain {P : Finset ℕ} {a h b : ℕ} (hc : Bridge P h b a)
    {n : ℕ} (hn : n ∈ Ico a b) : n + h < F n := by
  obtain ⟨p, _, hp⟩ := hc.hit hn
  exact (gain_iff_primeHit n h).mpr ⟨p, hp⟩

/-- Greedy continuation is complete when all eligible products are allowed. -/
theorem bridge_of_hits {P : Finset ℕ} {a h b : ℕ}
    (hc : ∀ n ∈ Ico a b, ∃ p ∈ P, primeHit n h p) : Bridge P h b a := by
  by_cases ha : b ≤ a
  · exact .done ha
  obtain ⟨p, hmem, hh⟩ := hc a (mem_Ico.mpr ⟨le_rfl, by omega⟩)
  obtain ⟨q, hp, hpq, hq, hlo, hu⟩ := primeHit_iff_product.mp hh
  let y := p * q + p - h
  have hy : a < y := by unfold y; omega
  refine .step (y := y) hmem hp hpq hq hlo hy (by unfold y; omega) ?_
  apply bridge_of_hits
  intro n hn
  exact hc n (Ico_subset_Ico hy.le le_rfl hn)
termination_by b - a
decreasing_by omega

theorem bridge_iff_no_common_miss {P : Finset ℕ} {a L h : ℕ} :
    Bridge P h (a + L) a ↔ commonMisses a L h P = ∅ := by
  constructor
  · intro hc
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi, hm⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    obtain ⟨p, hp, hh⟩ := hc.hit (n := a + i) (mem_Ico.mpr ⟨by omega, by omega⟩)
    exact hm p hp hh
  · intro he
    apply bridge_of_hits
    intro n hn
    by_contra! hb
    rw [mem_Ico] at hn
    have hm : n - a ∈ commonMisses a L h P := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      rwa [Nat.add_sub_of_le hn.1]
    simp [he] at hm

/-- A unit minor is equivalent to a complete chain. There is no size
restriction on the least prime factors in this equivalence. -/
theorem bridge_iff_unit_minor {P : Finset ℕ} {a L h : ℕ} :
    Bridge P h (a + L) a ↔ ∃ ρ, cellMinors a L h P ρ = 1 := by
  rw [bridge_iff_no_common_miss]
  constructor
  · intro he
    obtain ⟨ρ, hρ⟩ := exists_minimal_minor a L h P
    exact ⟨ρ, by simpa only [he, card_empty, pow_zero] using hρ⟩
  · rintro ⟨ρ, hρ⟩
    by_contra hn
    have hd := common_power_dvd_minor a L h P ρ
    have htwo := (dvd_pow_self (2 : ℤ) (card_pos.mpr (nonempty_iff_ne_empty.mpr hn)).ne').trans hd
    rw [hρ] at htwo
    exact absurd htwo (by decide)

/-- Failure anywhere in the inner interval forces exponential divisibility
of all projected determinants, even when different endpoints are mixed. -/
theorem failure_forces_power {a L h r n : ℕ} (hn : a + r ≤ n) (hi : n < a + L)
    (he : F n ≤ n + h) (P : Finset ℕ) (R : Matrix (CellCols L) (CellRows L P) ℤ) :
    (2 : ℤ) ^ (r + 1) ∣ (R * cellMatrix a L (h + r) P).det :=
  (pow_dvd_pow (2 : ℤ) (commonMisses_lower hn hi he P)).trans (common_power_dvd_det ..)

end LegendreConjecture.Erdos385
