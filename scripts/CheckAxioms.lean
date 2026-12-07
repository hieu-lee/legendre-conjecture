import LegendreConjecture
import LegendreConjecture.Frontier.Cryptids
import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of every project declaration imported by the library. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.allImportedModuleNames[idx.toNat]!
    unless (`LegendreConjecture).isPrefixOf mod do continue
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} depends on unexpected axioms {extra}"
    checked := checked + 1
  if checked == 0 then throwError "The library imported no project declarations"
  logInfo m!"Checked the axiom dependencies of {checked} project declarations."
