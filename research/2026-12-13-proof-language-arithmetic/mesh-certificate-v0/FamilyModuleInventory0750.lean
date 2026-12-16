import FamilyDistinction0750
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let byModule := env.constants.fold (fun t n _ =>
    match env.getModuleIdxFor? n with
    | some i => t.insert i.toNat ((t[i.toNat]?).getD 0 + 1)
    | none => t) ({} : Std.HashMap Nat Nat)
  let mut n : Nat := 0
  let mut out := "module\tsource_path\tdeclarations\n"
  for i in [:modules.size] do
    let m := modules[i]!
    let path := String.intercalate "/" (m.toString.splitOn ".") ++ ".lean"
    if ← (System.FilePath.mk path).pathExists then
      n := n + 1
      out := out ++ s!"{m}\t{path}\t{(byModule[i]?).getD 0}\n"
  let output := System.FilePath.mk "family-active-modules-0750.tsv"
  if ← output.pathExists then
    let old ← IO.FS.readFile output
    if old != out then throwError "Refusing to replace a different family inventory"
  else
    IO.FS.writeFile output out
  logInfo m!"FAMILY-INDEX: {n} imported modules have local sources; exact compiled declaration counts written."
