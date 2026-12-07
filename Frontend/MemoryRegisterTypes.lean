import Frontend.Memory

namespace PTX.Model.Source

/-- The declared register family is retained separately from the width-only
lowering table. Both tables are derived from the same source declaration. -/
structure DeclaredRegClass where
  bank : RegClass
  type : ScalarType

def declaredRegisterClasses (declarations : List (List String)) :
    M (List DeclaredRegClass) := do
  declarations.foldlM (fun result tokens=>do
    let banks←regClass tokens
    let type←match tokens with
      | ".reg"::name::_=>sourceScalarType (String.ofList (name.toList.drop 1))
      | _=>throw "register declaration required"
    unless (match type with | .float .bf16 | .float .tf32=>false | _=>true) do
      throw "alternate float formats require fundamental bit register declarations"
    banks.forM fun bank=>
      unless bank.width=sourceTypeBits type do throw "register declaration type/width mismatch"
    pure (result++banks.map (fun bank=>⟨bank,type⟩))) []

def declaredRegisterType (classes : List DeclaredRegClass) (name : String) : M ScalarType :=
  match classes.filterMap (fun declaration=>
    if (declaration.bank.index? name.toList).isSome then some declaration.type else none) with
  | [type]=>pure type
  | _=>throw s!"undeclared or ambiguous register type {name}"

/-- PTX9.4 §9.4.1, Tables27/28. Signed/unsigned instruction types permit
integer or bit-size registers, while floating types permit matching floating
registers or bit-size registers. Width relaxation does not erase type family. -/
def ordinaryMemoryRegisterTypeAllowed (instruction register : ScalarType) : Bool :=
  decide (sourceTypeBits instruction≤sourceTypeBits register) &&
    match instruction,register with
    | .raw _,.raw _ | .raw _,.unsigned _ | .raw _,.signed _ | .raw _,.float _=>true
    | .unsigned _,.raw _ | .unsigned _,.unsigned _ | .unsigned _,.signed _=>true
    | .signed _,.raw _ | .signed _,.unsigned _ | .signed _,.signed _=>true
    | .float _,.raw _=>true
    | .float first,.float second=>first==second
    | _,_=>false

def validateOrdinaryMemoryScalarRegister (classes : List DeclaredRegClass)
    (type : ScalarType) : PTX.Syntax.Operand → M Unit
  | .register name | .symbol name=>do
      let declared←declaredRegisterType classes name
      unless ordinaryMemoryRegisterTypeAllowed type declared do
        throw s!"ordinary memory register {name} has incompatible declared type"
      pure ()
  | _=>throw "ordinary memory data requires a declared register"

def validateOrdinaryMemoryDataRegister (classes : List DeclaredRegClass)
    (type : ScalarType) : PTX.Syntax.Operand → M Unit
  | .vector operands=>operands.forM (validateOrdinaryMemoryScalarRegister classes type)
  | operand=>validateOrdinaryMemoryScalarRegister classes type operand

/-- Check the original declaration TYPES before width-only lowering. Other
instruction families retain their separate validators; this does not claim
complete all-instruction type or target/ABI validation. -/
def validateOrdinaryMemoryRegisterTypes (classes : List DeclaredRegClass) :
    PTX.Syntax.Statement → M Unit
  | .instruction _ opcode operands=>do
      match opcodeTokens opcode,operands with
      | "ld"::tokens,[destination,_] | "st"::tokens,[_,destination]=>
          let token←match tokens.getLast? with
            | some token=>pure token
            | none=>throw "ordinary memory instruction is missing its type"
          let type←sourceMemoryType token
          validateOrdinaryMemoryDataRegister classes type destination
      | "ld"::_,_ | "st"::_,_=>throw "ordinary memory instruction operand count mismatch"
      | _,_=>pure ()
  | _=>pure ()

end PTX.Model.Source
