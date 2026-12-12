import Lean.Replay
import Lean.Util.Path

/-!
Check the project's compiled declarations once more. Only external imports
are loaded in the starting environment. Shared proof declarations generated
by Lean are accepted only when their entire theorem values match.
-/

open Lean

def project : List Name :=
  [`CLUV.Patterns, `CLUV.Inversions, `CLUV.Core, `CLUV.Lift, `CLUV.Interior,
   `CLUV.Outer, `CLUV.Prefix, `CLUV.Tail, `CLUV.Fibers, `CLUV.B2, `CLUV.Depth, `CLUV.RankBasis,
   `CLUV.SmallDepth, `CLUV.Joint, `CLUV.Ceiling, `CLUV]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut external : Array Import := #[]
  let mut inputs : Array (Name × ModuleData) := #[]
  for name in project do
    let (data, _) ← readModuleData (← findOLean name)
    for imp in data.imports do
      if (`CLUV).isPrefixOf imp.module then
        unless inputs.any (fun p => p.1 == imp.module) do
          throw <| IO.userError s!"Missing earlier import {imp.module}"
      else unless external.contains imp do
        external := external.push imp
    inputs := inputs.push (name, data)
  let mut env ← importModules external {} (trustLevel := 0)
  for name in env.header.moduleNames do
    if (`CLUV).isPrefixOf name then
      throw <| IO.userError "Unexpected project module in dependency base"
  let mut done : NameSet := {}
  for (name, data) in inputs do
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for decl in data.constants do
      -- Recursive definitions get a compiler companion that is outside
      -- the logical environment. Rebuild the proofs in its absence.
      if (decl.isUnsafe || decl.isPartial) && decl.name.toString.endsWith "._unsafe_rec" then
        IO.println s!"Omitting compiler companion {decl.name}"
        continue
      if decl.isUnsafe || decl.isPartial || decl matches .axiomInfo _ then
        throw <| IO.userError s!"Cannot replay {decl.name}"
      match env.find? decl.name with
      | none => batch := batch.insert decl.name decl
      | some old =>
        let (.thmInfo a, .thmInfo b) := (old, decl)
          | throw <| IO.userError s!"Name conflict at {decl.name}"
        unless done.contains decl.name && a == b do
          throw <| IO.userError s!"Inconsistent theorem {decl.name}"
    if batch.isEmpty then throw <| IO.userError s!"Empty module {name}"
    env ← env.replay batch
    for (key, value) in batch do
      unless (env.find? key).any (fun c => c.type == value.type) do
        throw <| IO.userError s!"Failed to restore {key}"
      done := done.insert key
    IO.println s!"Checked {name} ({batch.size} declarations)"
  for key in [`CLUV.injection, `CLUV.monotonicity, `CLUV.problem_8_2, `CLUV.first_rank_sum,
      `CLUV.general_implies_unrestricted, `CLUV.monotonicity_le_two, `CLUV.monotonicity_top] do
    unless done.contains key do throw <| IO.userError s!"Missing {key}"
  IO.println s!"Kernel replay succeeded for {project.length} modules."


