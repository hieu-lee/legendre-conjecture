module

public import LegendreConjecture.Frontier.Oppermann
import Mathlib.Tactic

/-! Small finite prefixes checked through Lean's kernel by bounded witness searches. -/

public section

namespace LegendreConjecture

set_option maxHeartbeats 0 in
-- Kernel reduction checks 48 blocks of 64 intervals against the common factorial.
set_option maxRecDepth 8192 in
/-- Each of the first 4096 open square intervals contains a prime. -/
theorem legendreThrough_4096 : LegendreThrough 4096 := by
  have cert : ∀ b : Fin 48, ∀ i : Fin 64, ∃ d : Fin 128,
      let n := 64 * b.val + i.val + 1025
      let p := n ^ 2 + (d.val + 1)
      p < (n + 1) ^ 2 ∧ p.Coprime (Nat.factorial 4096) := by
    intro b
    fin_cases b <;> decide +kernel
  intro n hn hN
  by_cases hsmall : n ≤ 1024
  · exact legendreThrough_1024 n hn hsmall
  let b : Fin 48 := ⟨(n - 1025) / 64, by omega⟩
  let i : Fin 64 := ⟨(n - 1025) % 64, Nat.mod_lt _ (by decide)⟩
  have hn' : 64 * b.val + i.val + 1025 = n := by
    dsimp [b, i]
    omega
  obtain ⟨d, hd⟩ := cert b i
  dsimp only at hd
  rw [hn'] at hd
  have hm : n ^ 2 + (d.val + 1) ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) := ⟨by omega, hd.1⟩
  have hn_sq : 0 < n ^ 2 := pow_pos (by omega : 0 < n) _
  have hne : n ^ 2 + (d.val + 1) ≠ 1 := by omega
  have hmin := (Nat.coprime_factorial_iff hne).mp hd.2
  exact ⟨_, hm, (prime_iff_lt_minFac hm).2 (hN.trans_lt hmin)⟩

set_option maxHeartbeats 0 in
-- Kernel reduction checks both half-intervals at all 256 indices.
set_option maxRecDepth 8192 in
/-- Both pronic halves of the first 256 square intervals contain a prime,
including the allowed right endpoint 2 in the first lower half. -/
theorem oppermannThrough_256 : OppermannThrough 256 := by
  have cert : ∀ i : Fin 256,
      let n := i.val + 1
      (∃ d : Fin 128, let p := n ^ 2 + (d.val + 1); p ≤ n * (n + 1) ∧ n < p.minFac) ∧
      (∃ d : Fin 128, let p := n * (n + 1) + (d.val + 1); p < (n + 1) ^ 2 ∧ n < p.minFac) := by
    decide +kernel
  intro n hn hN
  have h := cert ⟨n - 1, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel hn] at h
  obtain ⟨⟨d, hd, hdp⟩, ⟨e, he, hep⟩⟩ := h
  have hcell : n * (n + 1) < (n + 1) ^ 2 := by nlinarith
  have htri : n ^ 2 ≤ n * (n + 1) := by nlinarith
  have ha : n ^ 2 + (d.val + 1) ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) :=
    ⟨by omega, hd.trans_lt hcell⟩
  have hb : n * (n + 1) + (e.val + 1) ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) :=
    ⟨htri.trans_lt (by omega), he⟩
  exact ⟨⟨_, ⟨ha.1, hd⟩, (prime_iff_lt_minFac ha).2 hdp⟩,
    ⟨_, ⟨by omega, he⟩, (prime_iff_lt_minFac hb).2 hep⟩⟩

end LegendreConjecture
