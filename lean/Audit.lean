import Lean
import TidalCamouflage

/-!
Run after compiling the library. Inspect all imported declarations from
this project's modules. The proof files themselves contain no metaprograms.
-/

open Lean

run_cmd do
  let env ← getEnv
  for file in ← (System.FilePath.mk "TidalCamouflage").readDir do
    if file.path.extension == some "lean" then
      let some stem := file.path.fileStem | throwError "No module name for {file.fileName}"
      let mod := Name.str `TidalCamouflage stem
      unless env.header.moduleNames.contains mod do
        throwError "The library does not import {mod}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TidalCamouflage).isPrefixOf mod then
      if mod != `TidalCamouflage then modules := modules + 1
      for info in data.constants do
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if info.isTheorem then
          count := count + 1
          let axioms ← collectAxioms info.name
          for dep in axioms do
            unless allowed.contains dep do
              throwError "Unexpected dependency of {info.name} on {dep}"
            unless used.contains dep do used := used.push dep
  if count == 0 || modules == 0 then throwError "No TidalCamouflage theorems found"
  logInfo m!"Audited {modules} modules, {count} theorem declarations including generated lemmas. Axioms {used}."
