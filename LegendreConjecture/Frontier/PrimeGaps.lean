module

public import LegendreConjecture.GapPacking
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-! Gap bounds at the square-root scale give sufficient conditions for Legendre's conjecture. -/

@[expose] public section

namespace LegendreConjecture

open Filter

/-- Legendre's conjecture restricted to indices at or below a finite cutoff. -/
def LegendreThrough (N : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ N → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime

/-- Legendre's conjecture in all sufficiently large square intervals. -/
def EventuallyLegendre : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime

theorem legendreThrough_1024 : LegendreThrough 1024 :=
  fun _ hn hN ↦ exists_prime_between_squares_of_le_1024 hn hN

theorem legendre_of_prefix_and_tail {N : ℕ} (hPrefix : LegendreThrough N)
    (hTail : ∀ n : ℕ, N < n → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime) :
    LegendreConjecture := by
  intro n hn
  by_cases h : n ≤ N
  · exact hPrefix n hn h
  · exact hTail n (lt_of_not_ge h)

/-- The gap after the zero-indexed `k`-th prime, in real arithmetic. -/
noncomputable def primeGap (k : ℕ) : ℝ :=
  (Nat.nth Nat.Prime (k + 1) : ℝ) - Nat.nth Nat.Prime k

/-- An empty square interval lies strictly inside one gap between consecutive primes. -/
theorem exists_enclosing_prime_gap {n : ℕ} (hn : 2 ≤ n)
    (hempty : ¬ ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime) :
    ∃ k : ℕ, Nat.nth Nat.Prime k < n ^ 2 ∧ (n + 1) ^ 2 < Nat.nth Nat.Prime (k + 1) := by
  have he : primesBetweenSquares n = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_
    obtain ⟨hpI, hpP⟩ := mem_primesBetweenSquares.mp hp
    exact hempty ⟨p, hpI, hpP⟩
  have hnE : n ∈ GapPacking.emptyIndices n := GapPacking.mem_emptyIndices.2
    ⟨Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, he⟩
  obtain ⟨p, hp, hpL, hpR⟩ := GapPacking.surrounding_gap hn hnE
  have hpP := (GapPacking.mem_longGapStarts.mp hp).2.1
  exact ⟨Nat.count Nat.Prime p, by simpa [Nat.nth_count hpP] using hpL, hpR⟩

private theorem eventually_enclosing_gap_after (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      (n + 1) ^ 2 < Nat.nth Nat.Prime (k + 1) → K ≤ k := by
  filter_upwards [eventually_ge_atTop (Nat.nth Nat.Prime K)] with n hn k hq
  by_contra! hk
  exact hq.not_ge ((Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega : k + 1 ≤ K)).trans
    (hn.trans (n.le_succ.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))))

/-- An eventual gap bound with coefficient two at the square-root scale gives eventual Legendre. -/
theorem eventually_legendre_of_gap_le_sqrt
    (h : ∀ᶠ k : ℕ in atTop, primeGap k ≤ 2 * Real.sqrt (Nat.nth Nat.Prime k)) :
    EventuallyLegendre := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_enclosing_gap_after K] with n hn hNK
  by_contra he
  obtain ⟨k, hp, hq⟩ := exists_enclosing_prime_gap hn he
  have hp' : (Nat.nth Nat.Prime k : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hp
  have hq' : ((n : ℝ) + 1) ^ 2 < (Nat.nth Nat.Prime (k + 1) : ℝ) := by exact_mod_cast hq
  have hs : Real.sqrt (Nat.nth Nat.Prime k) ≤ (n : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hp'.le⟩
  have hgap := hK k (hNK k hq)
  dsimp [primeGap] at hgap
  nlinarith

/-- AlphaProof's sub-square-root gap implication, including an arbitrary fixed multiplier
and the weaker endpoint assumption `θ = 1/2` when the multiplier is at most two. -/
theorem eventually_legendre_of_gap_le_rpow {C θ : ℝ}
    (hθ : θ < 1 / 2 ∨ θ = 1 / 2 ∧ C ≤ 2)
    (h : ∀ᶠ k : ℕ in atTop, primeGap k ≤ C * (Nat.nth Nat.Prime k : ℝ) ^ θ) :
    EventuallyLegendre := by
  apply eventually_legendre_of_gap_le_sqrt
  rcases hθ with hθ | ⟨rfl, hC⟩
  · have hlim : Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) ^ (1 / 2 - θ))
        atTop atTop := (tendsto_rpow_atTop (by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop)
    filter_upwards [h, hlim.eventually (eventually_ge_atTop C)] with k hk hC
    have hp : (0 : ℝ) < Nat.nth Nat.Prime k := by
      exact_mod_cast (Nat.prime_nth_prime k).pos
    change C ≤ (Nat.nth Nat.Prime k : ℝ) ^ (1 / 2 - θ) at hC
    rw [Real.rpow_sub hp] at hC
    have hbound := (le_div_iff₀ (Real.rpow_pos_of_pos hp θ)).1 hC
    rw [← Real.sqrt_eq_rpow] at hbound
    exact hk.trans (hbound.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)))
  · filter_upwards [h] with k hk
    rw [Real.sqrt_eq_rpow]
    exact hk.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) _))

/-- The gap estimate formulated in DeepMind's formal-conjectures statement. -/
theorem eventually_legendre_of_power_saving
    (h : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k : ℕ in atTop, primeGap k < (Nat.nth Nat.Prime k : ℝ) ^ (1 / 2 - c)) :
    EventuallyLegendre := by
  obtain ⟨c, hc, h⟩ := h
  exact eventually_legendre_of_gap_le_rpow (C := 1) (θ := 1 / 2 - c) (Or.inl (by linarith))
    (h.mono fun _ hk ↦ by simpa using hk.le)

/-- Cramér's logarithm-squared upper bound would give eventual Legendre. -/
theorem eventually_legendre_of_cramer
    (h : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      primeGap k ≤ C * Real.log (Nat.nth Nat.Prime k) ^ 2) :
    EventuallyLegendre := by
  obtain ⟨C, hC⟩ := h
  have hlog := Asymptotics.IsLittleO.def
    (isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) 2 (by norm_num))
    (show 0 < (|C| + 1)⁻¹ by positivity)
  have hp : Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  apply eventually_legendre_of_gap_le_sqrt
  filter_upwards [hC, hp.eventually hlog] with k hk hℓ
  change ‖Real.log (Nat.nth Nat.Prime k) ^ (2 : ℝ)‖ ≤
    (|C| + 1)⁻¹ * ‖(Nat.nth Nat.Prime k : ℝ) ^ (1 / 2 : ℝ)‖ at hℓ
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← div_eq_inv_mul] at hℓ
  have hbound := (le_div_iff₀ (by positivity : 0 < |C| + 1)).1 hℓ
  calc
    primeGap k ≤ C * Real.log (Nat.nth Nat.Prime k) ^ 2 := hk
    _ ≤ Real.log (Nat.nth Nat.Prime k) ^ 2 * (|C| + 1) := by
      rw [mul_comm C]
      gcongr
      linarith [le_abs_self C]
    _ ≤ _ := hbound.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num))

/-- Andrica's conjecture implies Legendre's conjecture. -/
theorem legendre_of_andrica
    (h : ∀ k : ℕ, Real.sqrt (Nat.nth Nat.Prime (k + 1)) -
      Real.sqrt (Nat.nth Nat.Prime k) < 1) : LegendreConjecture := by
  intro n hn
  by_cases hn' : 2 ≤ n
  · by_contra he
    obtain ⟨k, hp, hq⟩ := exists_enclosing_prime_gap hn' he
    have hp' : (Nat.nth Nat.Prime k : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hp
    have hq' : ((n : ℝ) + 1) ^ 2 < (Nat.nth Nat.Prime (k + 1) : ℝ) := by exact_mod_cast hq
    have ha := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg n, hp'.le⟩
    have hb := (Real.lt_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)).2 hq'
    linarith [h k]
  · exact legendreThrough_1024 n hn (by omega)

/-- Legendre would bound every consecutive-prime gap by `4√p + 4`. -/
theorem gap_le_four_sqrt_add_four_of_legendre (h : LegendreConjecture) (k : ℕ) :
    primeGap k ≤ 4 * Real.sqrt (Nat.nth Nat.Prime k) + 4 := by
  let p := Nat.nth Nat.Prime k
  let q := Nat.nth Nat.Prime (k + 1)
  let r := p.sqrt
  have hroot : q.sqrt ≤ r + 1 := iff_consecutive_prime_sqrt.1 h k
  have hp : r ^ 2 ≤ p := Nat.le_sqrt'.1 le_rfl
  have hq : q < (r + 2) ^ 2 := Nat.sqrt_lt'.1 (by omega)
  have hp' : (r : ℝ) ^ 2 ≤ p := by exact_mod_cast hp
  have hq' : (q : ℝ) < ((r : ℝ) + 2) ^ 2 := by exact_mod_cast hq
  have hs : (r : ℝ) ≤ Real.sqrt p :=
    (Real.le_sqrt (Nat.cast_nonneg r) (Nat.cast_nonneg p)).2 hp'
  change (q : ℝ) - p ≤ _
  nlinarith

end LegendreConjecture
