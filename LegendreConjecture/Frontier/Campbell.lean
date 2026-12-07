module

public import LegendreConjecture.Frontier.AlmostPrimes
public import LegendreConjecture.Frontier.Oppermann
import Mathlib.Tactic
import Mathlib.Tactic.Primality

/-!
# Campbell's finite range for two-almost-primes

The two multipliers in Lemma 2.1 of Campbell (arXiv:2603.10356v2) have Lucas
certificates. The finite computations of primes in square intervals and of
maximal prime gaps enter as hypotheses.
-/

@[expose] public section

namespace LegendreConjecture

open scoped ArithmeticFunction.Omega

/-- The gap table input in Campbell, in its right-short-interval form. -/
def CampbellGapBound : Prop :=
  ∀ x : ℝ, 0 < x → x < 68_000_000_000_000_000_000 →
    ∃ q : ℕ, q.Prime ∧ (q : ℝ) ∈ Set.Ioc x (x + 1724)

/-- The gap table can be stated in terms of consecutive primes with starting point
below the endpoint. For inputs below the first prime, the witness is two. -/
theorem campbellGapBound_iff :
    CampbellGapBound ↔ ∀ k : ℕ, (Nat.nth Nat.Prime k : ℝ) < 68_000_000_000_000_000_000 →
      primeGap k ≤ 1724 := by
  constructor
  · intro h k hk
    have hp : (0 : ℝ) < Nat.nth Nat.Prime k := by
      exact_mod_cast (Nat.prime_nth_prime k).pos
    obtain ⟨q, hq, hqI⟩ := h _ hp hk
    have hpq : Nat.nth Nat.Prime k < q := by exact_mod_cast hqI.1
    have hnext : Nat.nth Nat.Prime (k + 1) ≤ q := by
      by_contra! h
      exact hpq.not_ge (Nat.le_nth_of_lt_nth_succ h hq)
    have hnextR : (Nat.nth Nat.Prime (k + 1) : ℝ) ≤ q := by exact_mod_cast hnext
    dsimp [primeGap]
    linarith [hqI.2]
  · intro h x hx hX
    by_cases h2 : x < 2
    · exact ⟨2, Nat.prime_two, by exact_mod_cast h2, by norm_num; linarith⟩
    let m := ⌊x⌋₊ + 1
    have hfloor : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx.le).2 (by exact_mod_cast le_of_not_gt h2)
    have hm : 0 < Nat.count Nat.Prime m :=
      Nat.zero_lt_of_lt (Nat.count_strict_mono Nat.prime_two (show 2 < m by dsimp [m]; omega))
    let k := Nat.count Nat.Prime m - 1
    have hk : k + 1 = Nat.count Nat.Prime m := by dsimp [k]; omega
    have hpM : Nat.nth Nat.Prime k < m := Nat.nth_lt_of_lt_count (by omega)
    have hpX : (Nat.nth Nat.Prime k : ℝ) ≤ x :=
      (Nat.le_floor_iff hx.le).1 (Nat.le_of_lt_succ hpM)
    have hqM : m ≤ Nat.nth Nat.Prime (k + 1) := by
      rw [hk]
      exact Nat.le_nth_count Nat.infinite_setOfPred_prime m
    have hqX : x < (Nat.nth Nat.Prime (k + 1) : ℝ) :=
      (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hqM)
    have hgap := h k (hpX.trans_lt hX)
    dsimp [primeGap] at hgap
    exact ⟨_, Nat.prime_nth_prime _, hqX, by linarith⟩

private theorem campbell_first_multiplier_prime : Nat.Prime 14_706_000_011 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 13, 709, 159553] },
    .lucas { root := 5, primeFactors := [2, 3, 277] }])

private theorem campbell_second_multiplier_prime : Nat.Prime 147_058_823_551 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 5, 9059, 108223] },
    .lucas { root := 2, primeFactors := [2, 7, 647] },
    .lucas { root := 3, primeFactors := [2, 3, 17, 1061] },
    .lucas { root := 2, primeFactors := [2, 5, 53] }])

private theorem two_almost_prime_of_rescaled_gap (hGap : CampbellGapBound)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hleft : n ^ 2 < 68_000_000_000_000_000_000 * p) (hwidth : 1724 * p < 2 * n + 1) :
    AlmostPrimeBetweenSquares 2 n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx : (n : ℝ) ^ 2 / p < 68_000_000_000_000_000_000 :=
    (div_lt_iff₀ hpR).2 (by exact_mod_cast hleft)
  obtain ⟨q, hq, hqI⟩ := hGap ((n : ℝ) ^ 2 / p) (by positivity) hx
  have hlo : (n : ℝ) ^ 2 < (q : ℝ) * p := (div_lt_iff₀ hpR).1 hqI.1
  have hhi := mul_le_mul_of_nonneg_right hqI.2 hpR.le
  rw [add_mul, div_mul_cancel₀ _ hpR.ne'] at hhi
  have hwidthR : (1724 : ℝ) * p < 2 * n + 1 := by exact_mod_cast hwidth
  have hopen : (q : ℝ) * p < ((n : ℝ) + 1) ^ 2 := by nlinarith
  refine ⟨q * p, ⟨by exact_mod_cast hlo, by exact_mod_cast hopen⟩, ?_⟩
  rw [ArithmeticFunction.cardFactors_mul hq.ne_zero hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hq, ArithmeticFunction.cardFactors_apply_prime hp]

/-- Campbell's Lemma 2.1 with the two computational inputs made explicit. -/
theorem campbell_almostPrimeBetweenSquares_two_of_sq_le (hSW : SorensonWebsterOppermann)
    (hGap : CampbellGapBound) {n : ℕ} (hn : 1 ≤ n) (hN : n ^ 2 ≤ 10 ^ 31) :
    AlmostPrimeBetweenSquares 2 n := by
  by_cases hnSW : n ≤ 70_500_000_000_000
  · obtain ⟨p, hp, hprime⟩ := legendreThrough_of_sorensonWebster hSW n hn hnSW
    exact ⟨p, hp, (ArithmeticFunction.cardFactors_apply_prime hprime).le.trans (by decide)⟩
  by_cases hcut : n ^ 2 < 10 ^ 30
  · refine two_almost_prime_of_rescaled_gap hGap hn campbell_first_multiplier_prime
      (hcut.trans_le (by norm_num)) ?_
    omega
  · have hnCut : 10 ^ 15 ≤ n := by
      by_contra! h
      have hcutLe := not_lt.mp hcut
      have hsq : n ^ 2 < (10 ^ 15 : ℕ) ^ 2 := by gcongr
      norm_num at hsq hcutLe
      omega
    refine two_almost_prime_of_rescaled_gap hGap hn campbell_second_multiplier_prime
      (hN.trans_lt (by norm_num)) ?_
    omega

end LegendreConjecture
