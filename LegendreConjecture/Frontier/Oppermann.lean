module

public import LegendreConjecture.Frontier.PrimeGaps
import Mathlib.Tactic

/-! The two halves of each square interval give the finite-range input of Sorenson–Webster. -/

@[expose] public section

namespace LegendreConjecture

/-- Each square interval in the prefix has a prime in both pronic halves. The lower half
is closed on the right so that the case `n = 1` includes the prime 2. -/
def OppermannThrough (N : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ N →
    (∃ p ∈ Set.Ioc (n ^ 2) (n * (n + 1)), Nat.Prime p) ∧
    (∃ p ∈ Set.Ioo (n * (n + 1)) ((n + 1) ^ 2), Nat.Prime p)

theorem legendreThrough_of_oppermannThrough {N : ℕ}
    (h : OppermannThrough N) : LegendreThrough N := by
  intro n hn hN
  obtain ⟨p, hp, hprime⟩ := (h n hn hN).2
  exact ⟨p, ⟨(show n ^ 2 ≤ n * (n + 1) by nlinarith).trans_lt hp.1, hp.2⟩, hprime⟩

/-- The published Oppermann computation of Sorenson and Webster, as an input proposition. -/
def SorensonWebsterOppermann : Prop := OppermannThrough 70_500_000_000_000

theorem legendreThrough_of_sorensonWebster (h : SorensonWebsterOppermann) :
    LegendreThrough 70_500_000_000_000 :=
  legendreThrough_of_oppermannThrough h

/-- The pronic split extends finite verification to consecutive squares of real numbers.
The strict cutoff reserves the final right half for the analytic range. -/
theorem prime_between_real_squares_of_oppermannThrough {N : ℕ} (h : OppermannThrough N)
    {x : ℝ} (hx : 1 ≤ x) (hN : x < N) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Icc (x ^ 2) ((x + 1) ^ 2) := by
  let m := ⌊x⌋₊
  have hxm : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hmx : x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : 1 ≤ m := (Nat.le_floor_iff (by linarith)).2 (by simpa using hx)
  have hmN : m < N := by exact_mod_cast hxm.trans_lt hN
  by_cases hsplit : x ^ 2 ≤ (m : ℝ) * ((m : ℝ) + 1)
  · obtain ⟨p, hp, hprime⟩ := (h m hm hmN.le).2
    have hlo : (m : ℝ) * ((m : ℝ) + 1) < p := by exact_mod_cast hp.1
    have hhi : ((p : ℝ)) < ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hp.2
    exact ⟨p, hprime, hsplit.trans hlo.le, hhi.le.trans (by
      gcongr)⟩
  · obtain ⟨p, hp, hprime⟩ := (h (m + 1) (by omega) hmN).1
    have hnp : ¬ ((m + 1) * (m + 1 + 1)).Prime := by
      exact Nat.not_prime_mul (by omega) (by omega)
    have hstrict : p < (m + 1) * (m + 1 + 1) := hp.2.lt_of_ne (by
      intro heq
      exact hnp (heq ▸ hprime))
    have hlo : ((m : ℝ) + 1) ^ 2 < p := by exact_mod_cast hp.1
    have hhi : (p : ℝ) + 1 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) := by
      exact_mod_cast hstrict
    refine ⟨p, hprime, (lt_trans (pow_lt_pow_left₀ hmx (by linarith) (by decide)) hlo).le, ?_⟩
    nlinarith

end LegendreConjecture
