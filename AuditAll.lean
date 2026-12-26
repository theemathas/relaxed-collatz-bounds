import Lean.Util.CollectAxioms
import Bounds

/-!
Check every declaration stored in a project module, including private
helpers and modules with no named entry in Audit.lean. Also report
the complete list of project modules we actually visited. The shell
driver compares it with the files in the checkout.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut nModules := 0
  let mut nDecls := 0
  let mut nTheorems := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`Bounds).isPrefixOf modName then
      nModules := nModules + 1
      IO.println s!"audit-module {modName}"
      for name in data.constNames do
        let some info := env.checked.get.find? name
          | throwError "missing stored declaration {name}"
        nDecls := nDecls + 1
        if let .thmInfo _ := info then
          nTheorems := nTheorems + 1
        let (_, nextState) := ((CollectAxioms.collect name).run env).run state
        state := nextState
        let unexpected := state.axioms.filter fun a =>
          !([``propext, ``Classical.choice, ``Quot.sound, `Lean.ofReduceBool,
              `Lean.trustCompiler].contains a)
        unless unexpected.isEmpty do
          throwError "{name} has additional assumptions {unexpected.toList}"
  unless nModules > 0 && nTheorems > 0 do
    throwError "no project proofs seen"
  IO.println s!"Checked {nDecls} declarations ({nTheorems} theorem entries) in {nModules} modules."
  IO.println s!"Union of axioms {state.axioms.toList}"
