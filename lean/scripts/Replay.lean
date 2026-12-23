/-
Kernel replay of the library `Paper`: `lake env lean --run scripts/Replay.lean <modules>`, run by
`scripts/audit.sh`. Every declaration of the given modules is checked again by Lean's kernel, on
top of the modules they import from outside the library (Mathlib and Lean). This is what
`leanchecker` does, with the same `Kernel.Environment.replay`, but in one environment for the whole
library: `leanchecker` imports Mathlib again for every module, in parallel, which needs far more
memory than the library itself.
-/
import Lean
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  for m in mods do
    let mFile ← findOLean m
    -- All parts of the module data (exported, server, private), as leanchecker reads them.
    let mut fnames := #[mFile]
    let sFile := OLeanLevel.server.adjustFileName mFile
    if ← sFile.pathExists then
      fnames := fnames.push sFile
      let pFile := OLeanLevel.private.adjustFileName mFile
      if ← pFile.pathExists then fnames := fnames.push pFile
    let parts ← readModuleDataParts fnames
    let some (mod, _) := parts[0]? | throw <| IO.userError s!"cannot read the module data of {m}"
    for i in mod.imports do
      unless mods.contains i.module || imports.any (·.module == i.module) do
        imports := imports.push i
    let some (last, _) := parts[parts.size - 1]? | unreachable!
    for name in last.constNames, ci in last.constants do
      newConstants := newConstants.insert name ci
  let (_, s) ← importModulesCore imports |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  discard <| env.toKernelEnv.replay newConstants
  IO.println s!"kernel replay: the kernel accepts all {newConstants.size} declarations of {mods.size} modules"
  return 0
