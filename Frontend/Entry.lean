import Frontend.Storage

namespace PTX.Model.Source

/-- Flat entry-body indexing retains every register and supported storage
declaration. Nested scopes remain explicit errors. Storage addresses and
actual allocation bounds are checked by the whole-source launch adapter. -/
structure FlatEntryBody where
  declarations : List (List String) := []
  instructions : List PTX.Syntax.Statement := []
  labels : List (String × Nat) := []
  storage : List StorageDecl := []

def indexFlatEntryBody (body : List PTX.Syntax.Statement) : M FlatEntryBody :=
  body.foldlM (fun result statement => do
    match statement with
    | .declaration tokens =>
        if tokens.head? = some ".reg" then
          return {result with declarations := result.declarations ++ [tokens]}
        else
          let declaration←decodeStorageDecl false tokens
          return {result with storage:=result.storage++[declaration]}
    | .instruction .. =>
        return {result with instructions := result.instructions ++ [statement]}
    | .label name =>
        if name.isEmpty ∨ result.labels.any (fun label => label.1 == name) then
          throw s!"empty or duplicate source label {name}"
        return {result with labels := result.labels ++ [(name,result.instructions.length)]}
    | .scope _ => throw "nested lexical scope decoding not implemented"
    | .directive _ => throw "entry directive validation not implemented")
    {}

/-- Symbols are launch/ABI addresses, not values of loads or desired outputs.
A later whole-entry pass must derive and validate them from declarations. -/
noncomputable def decodeFlatEntryBody (entry : PTX.Syntax.Function) (symbols : List AddressSymbol) :
    M (List Instruction) := do
  unless entry.header.contains ".entry" ∧ !entry.header.contains ".func" do
    throw "entry body decoder cannot decode a device function"
  let body ← indexFlatEntryBody entry.body
  let classes ← registerClasses body.declarations
  let env : OperandEnvironment := ⟨classes,symbols⟩
  body.instructions.mapM (decodeEntryInstruction env body.labels)

/-- Extraction requires a Lean proof of successful decoding. Errors have no
default empty program or unsupported-opcode fallback. This does not discharge
the separate whole-entry target/ABI/launch obligations. -/
def checkedDecodedProgram (result : M (List Instruction))
    (success : result.toOption.isSome = true) : List Instruction :=
  match result with
  | .ok program => program
  | .error _ => False.elim (by cases success)

theorem checkedDecodedProgram_eq (result : M (List Instruction))
    (success : result.toOption.isSome = true) :
    result = .ok (checkedDecodedProgram result success) := by
  cases result with
  | ok program => rfl
  | error message => cases success

end PTX.Model.Source
