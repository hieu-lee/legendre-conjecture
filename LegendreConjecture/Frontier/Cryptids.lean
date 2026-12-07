module

public import LegendreConjecture.Basic
public import LegendreConjecture.Cryptids.Semantics.Legendre21
public import LegendreConjecture.Cryptids.Semantics.Oppermann22
import Mathlib.Tactic

/-! Connect DeepMind's formalized halting equivalences to the open square intervals. -/

public section

namespace LegendreConjecture

/-- Oppermann's two open intervals around each square imply Legendre's conjecture. -/
theorem legendre_of_oppermann (h : ConjectureMachines.OppermannConjecture) :
    LegendreConjecture := by
  intro n hn
  obtain ⟨p, hprime, hlo, hhi⟩ := (h (n + 1) (by omega)).1
  have heq : (n + 1) ^ 2 - (n + 1) = n * (n + 1) := by
    rw [add_comm n 1, Nat.pow_two, ← Nat.mul_sub_one]
    simp [Nat.mul_comm]
  exact ⟨p, ⟨(show n ^ 2 ≤ n * (n + 1) by nlinarith).trans_lt (heq ▸ hlo), hhi⟩,
    hprime⟩

/-- The machine port uses the same open square intervals as this library. -/
theorem legendre21_halts_iff_not_legendre :
    ConjectureMachines.Halts ConjectureMachines.Legendre21.legendre21 ↔ ¬LegendreConjecture := by
  rw [ConjectureMachines.Legendre21.halts_legendre21_iff_not_legendre]
  simp only [ConjectureMachines.LegendreConjecture, LegendreConjecture, Set.mem_Ioo]
  exact not_congr (forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    exists_congr fun _ ↦ and_comm)

theorem legendre_of_oppermann22_does_not_halt
    (h : ¬ConjectureMachines.Halts ConjectureMachines.Oppermann22.oppermann22) :
    LegendreConjecture :=
  legendre_of_oppermann (not_not.mp
    (mt ConjectureMachines.Oppermann22.halts_oppermann22_iff_not_oppermann.mpr h))

end LegendreConjecture
