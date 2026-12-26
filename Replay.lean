import LeanChecker.Replay

/-!
Replay the local declarations as one group over their actual external
imports. This is a second pass through the same Lean kernel. Report
compiler-only entries that replay omits. Require every theorem.
Native evaluation and external modules retain their normal trust.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{ module := `Bounds }] {}
  let mut req : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut repeats := 0
  let mut skipped := 0
  let mut n := 0
  for modName in src.header.moduleNames, data in src.header.moduleData do
    if (`Bounds).isPrefixOf modName then
      n := n + 1
      for imp in data.imports do
        if !(`Bounds).isPrefixOf imp.module && !(req.any fun r => r.module == imp.module) then
          req := req.push imp
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          if let .thmInfo _ := ci then
            throw <| IO.userError s!"replay would skip theorem {ci.name}"
          IO.println s!"compiler omission {ci.name}"
          skipped := skipped + 1
          continue
        if let some prev := cs.get? ci.name then
          match prev, ci with
          | .thmInfo a, .thmInfo b =>
            unless a == b do throw <| IO.userError s!"different theorem copies {ci.name}"
            repeats := repeats + 1
            continue
          | _, _ => throw <| IO.userError s!"duplicate entry {ci.name}"
        cs := cs.insert ci.name ci
  if n == 0 || cs.isEmpty then throw <| IO.userError "empty replay"
  -- The replay API does not round-trip native_decide compiler
  -- implementations. Import the nine modules providing those checks
  -- with their dependencies. Do not alter their statements or uses.
  let native := [`Bounds.Backward, `Bounds.LocalVerified, `Bounds.Loops,
    `Bounds.ReplaceVerified, `Bounds.InvVerified, `Bounds.InvCover,
    `Bounds.DensityDrift, `Bounds.SpeedCanonicalVerified, `Bounds.RejoinSearch]
  for modName in native do
    req := req.push {module := modName}
  let base ← importModules req {}
  let built := base.header.moduleNames.filter fun nm => (`Bounds).isPrefixOf nm
  let total := cs.size
  cs := cs.filter fun key _ => (base.checked.get.find? key).isNone
  IO.println s!"Retained {total-cs.size} constants in {built.size} native-check and prerequisite modules."
  if cs.isEmpty || built.size ≥ n then throw <| IO.userError "no declarations to replay"
  for (key, _) in cs do
    if (base.checked.get.find? key).isSome then
      throw <| IO.userError s!"already imported {key}"
  IO.println s!"Found {repeats} repeated theorem entries."
  IO.println s!"Skipped {skipped} unsafe or partial entries."
  IO.println s!"Replaying {cs.size} constants from {n-built.size} modules"
  (← IO.getStdout).flush
  let checked ← base.replay' cs
  for (key, _) in cs do
    unless (checked.checked.get.find? key).isSome do
      throw <| IO.userError s!"replay omitted {key}"
  IO.println "Kernel replay succeeded."
