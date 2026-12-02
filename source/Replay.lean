import Lean.Replay

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{module := `TorusCover}] {} 0
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut compilerOnly := 0
  for (name, info) in project.constants.toList do
    unless base.contains name do
      if info.isUnsafe || info.isPartial then
        compilerOnly := compilerOnly+1
      else
        if let .axiomInfo _ := info then throw <| IO.userError s!"Unexpected safe axiom: {name}"
        decls := decls.insert name info
  let checked ← Environment.replay decls base
  let goals := [`TorusCover.private_product_iff, `TorusCover.exact_local_area,
    `TorusCover.exact_radii, `TorusCover.areaN5R1, `TorusCover.areaN5R2,
    `TorusCover.areaN6R1, `TorusCover.areaN6R2]
  for name in goals do
    let some (.thmInfo _) := checked.find? name | throw <| IO.userError s!"Missing theorem: {name}"
  IO.println s!"Replayed {decls.size} safe total declarations over Init and Std."
  IO.println s!"Verified {goals.length} named conclusions. Added safe axioms: 0."
  IO.println s!"Compiler-only unsafe/partial declarations excluded: {compilerOnly}."
