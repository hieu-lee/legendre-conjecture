module

/- Adapted for Lean 4.36. See the provenance and license in vendor/iwaniec. -/

public import Mathlib.Algebra.Notation.Support

@[expose] public section

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
