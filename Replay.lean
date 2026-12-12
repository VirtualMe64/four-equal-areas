import Lean.Replay

/-! After lake build, run with lake env lean --run Replay.lean.
Replay the project into a fresh environment containing only its dependencies.
Lean's replay routine checks safe, nonpartial declarations in the kernel. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{ module := `FourEqualAreas }] {}
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for name in project.header.moduleNames, data in project.header.moduleData do
    if !(`FourEqualAreas).isPrefixOf name then continue
    count := count + 1
    for dep in data.imports do
      if !(`FourEqualAreas).isPrefixOf dep.module && !deps.any (·.module == dep.module) then
        deps := deps.push dep
    for info in data.constants do
      if let .axiomInfo _ := info then
        throw <| IO.userError s!"Unexpected axiom {info.name}"
      if !info.isUnsafe && !info.isPartial then
        decls := decls.insert info.name info
  let base ← importModules deps {}
  let goals := #[`FourEqualAreas.minimum, `FourEqualAreas.candidate_exact, `FourEqualAreas.lower_bound]
  for goal in goals do
    if base.contains goal || !decls.contains goal then
      throw <| IO.userError s!"Expected a project declaration for {goal}"
  IO.println s!"Replaying {decls.size} declarations from {count} project modules"
  let checked ← base.replay decls
  for goal in goals do
    unless checked.contains goal do
      throw <| IO.userError s!"Missing result {goal}"
    IO.println s!"Checked {goal}"
