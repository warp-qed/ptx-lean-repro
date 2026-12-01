
/- This suffix runs after the original file has also been checked on its own.
Audit every theorem declared in project modules and the current proof source,
including generated theorem declarations, using Lean's own dependency collector. -/
open Lean Elab Command in
run_cmd do
  let environment ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, information) in environment.constants.toList do
    match information with
    | .thmInfo _ =>
        let owned := match environment.getModuleIdxFor? name with
          | none => true
          | some index =>
              let moduleName := environment.header.moduleNames[index]!.toString
              moduleName == "Common" || moduleName.startsWith "Common." ||
                moduleName == "Frontend" || moduleName.startsWith "Frontend." ||
                moduleName == "Kernels" || moduleName.startsWith "Kernels." ||
                moduleName == "Tests" || moduleName.startsWith "Tests."
        if owned then
          let axioms ← collectAxioms name
          for axiomName in axioms do
            unless allowed.contains axiomName do
              throwError "Project theorem {name} depends on disallowed axiom {axiomName}"
          let command ← `(command| #print axioms $(mkIdent name))
          elabCommand command
          checked := checked + 1
    | _ => pure ()
  logInfo m!"Audited {checked} project theorem declarations."
