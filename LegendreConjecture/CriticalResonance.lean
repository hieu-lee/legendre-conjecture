module

public import LegendreConjecture.BoxCosine
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Relative density of simultaneous sign alignment, from the finite box
estimate. No linear independence assertion about zeta ordinates is used. -/

public section

namespace LegendreConjecture.Critical

open OrbitResonance Filter Finset
open scoped Topology

private theorem prime_freq_injective (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Function.Injective (fun e : ↥P → ℕ ↦ ∑ i, (e i : ℝ) * Real.log (i.val : ℝ)) := by
  let v (e : ↥P → ℕ) := ∏ i, i.val ^ e i
  have prime (i : ↥P) := hP i.val i.property
  have hpos (e) : 0 < (v e : ℝ) := Nat.cast_pos.mpr
    (prod_pos (fun i _ ↦ pow_pos (prime i).pos _))
  have hlog (e) : Real.log (v e) = ∑ i, (e i : ℝ) * Real.log (i.val : ℝ) := by
    unfold v
    rw [Nat.cast_prod, Real.log_prod (fun i _ ↦ Nat.cast_ne_zero.mpr
      (pow_ne_zero _ (prime i).ne_zero))]
    simp only [Nat.cast_pow, Real.log_pow]
  have recover (e) (i : ↥P) : (v e).factorization i = e i := by
    unfold v
    rw [Nat.factorization_prod_apply (fun j _ ↦ pow_ne_zero _ (prime j).ne_zero)]
    rw [sum_eq_single i]
    · simp [(prime i).factorization_pow]
    · intro j _ hji
      rw [(prime j).factorization_pow, Finsupp.single_apply, ite_eq_right (mt Subtype.ext hji)]
    · simp
  intro e f he
  have eq : v e = v f := Nat.cast_injective (R := ℝ)
    (Real.log_injOn_pos (hpos e) (hpos f) (by rw [hlog, hlog]; exact he))
  funext i
  rw [← recover e i, eq, recover]

private theorem spacing {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i, f i ≠ 0 → d ≤ |f i| := by
  rw [eventually_all]
  intro i
  by_cases h : f i = 0
  · exact Eventually.of_forall fun _ he ↦ (he h).elim
  filter_upwards [(eventually_lt_nhds (abs_pos.mpr h)).filter_mono nhdsWithin_le_nhds]
    with x hx _
  exact hx.le

private theorem align {ι : Type*} [Fintype ι]
    (u θ d : ι → ℝ) (hu : Function.Injective (fun e : ι → ℕ ↦ ∑ i, (e i : ℝ) * u i))
    (hd : ∀ i, 0 ≤ d i) :
    ∃ H > 0, ∀ a : ℝ, ∃ t ∈ Set.Icc a (a + H),
      3 / 4 * (∑ i, d i) ≤ ∑ i, d i * Real.cos (u i * t - θ i) := by
  classical
  let m (_i : ι) := 8
  have hi : Function.Injective (freq (m := m) u) := by
    intro e f he
    have h := hu (a₁ := fun i ↦ (e i).val) (a₂ := fun i ↦ (f i).val) he
    exact funext fun i ↦ Fin.ext (congrFun h i)
  have hr (i : ι) (e f : Box m) : freq u e - freq u f + u i = 0 ↔
      ∀ j, (f j).val = (e j).val + if j = i then 1 else 0 := by
    let g (j) := (e j).val + if j = i then 1 else 0
    have hg : (∑ j, (g j : ℝ) * u j) = freq u e + u i := by
      simp [g, Nat.cast_add, add_mul, sum_add_distrib, ite_mul, freq]
    rw [sub_add_eq_add_sub, sub_eq_zero, eq_comm, ← hg]
    change (∑ j, ((f j).val : ℝ) * u j) = _ ↔ _
    exact hu.eq_iff.trans funext_iff
  have h0 := spacing (fun x : Box m × Box m ↦ freq u x.1 - freq u x.2 + 0)
  have h1 := spacing (fun x : ι × Box m × Box m ↦ freq u x.2.1 - freq u x.2.2 + u x.1)
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hp⟩ := ((h0.and h1).and self_mem_nhdsWithin).exists
  change 0 < δ at hp
  let B := (Fintype.card (Box m) : ℝ)
  have hB : 0 < B := by unfold B; positivity
  let H := 64 * B / δ
  have hH : 0 < H := by unfold H; positivity
  have he : 2 / (H * δ) * B = 1 / 32 := by unfold H; field_simp; ring
  refine ⟨H, hH, fun a ↦ ?_⟩
  have ht : 0 ≤ ∑ i, d i := sum_nonneg (fun i _ ↦ hd i)
  rcases ht.eq_or_lt with hz | hz
  · have hv (i) : d i = 0 := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hd i)).mp hz.symm i
      (mem_univ _)
    exact ⟨a, ⟨le_rfl, by linarith⟩, by simp [hv]⟩
  have hh := exists_box_cosine_gt m u θ d a H δ (3 / 4 * (∑ i, d i)) hH hp
    (by positivity) hd hi hr (fun e f ↦ hδ0 (e, f)) (fun i e f ↦ hδ1 (i, e, f))
  have hc : 3 / 4 * (∑ i, d i) * (1 + 2 / (H * δ) * B) <
      ∑ i, d i * ((m i : ℝ) / (m i + 1) - 2 / (H * δ) * B) := by
    rw [he]
    simp only [m, Nat.cast_ofNat, ← sum_mul]
    linarith
  obtain ⟨t, ht, he⟩ := hh hc
  exact ⟨t, ht, he.le⟩

/-- A single length works for every translate, even with arbitrary real signs. -/
theorem signed_alignment (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (c : ℕ → ℝ) :
    ∃ H > 0, ∀ a : ℝ, ∃ t ∈ Set.Icc a (a + H),
      3 / 4 * (∑ p ∈ P, |c p|) ≤ ∑ p ∈ P, c p * Real.cos (Real.log p * t) := by
  let θ (i : ↥P) := if 0 ≤ c i then 0 else Real.pi
  obtain ⟨H, hH, h⟩ := align (fun i : ↥P ↦ Real.log i.val) θ (fun i ↦ |c i|)
    (prime_freq_injective P hP) (fun _ ↦ abs_nonneg _)
  refine ⟨H, hH, fun a ↦ ?_⟩
  obtain ⟨t, ht, hh⟩ := h a
  refine ⟨t, ht, ?_⟩
  rw [sum_subtype P (fun _ ↦ Iff.rfl), sum_subtype P (fun _ ↦ Iff.rfl)]
  refine hh.trans (le_of_eq (sum_congr rfl ?_))
  intro i _
  by_cases hi : 0 ≤ c i
  · simp [θ, hi, abs_of_nonneg hi]
  · simp [θ, hi, Real.cos_sub_pi, abs_of_neg (not_le.mp hi)]

end LegendreConjecture.Critical
