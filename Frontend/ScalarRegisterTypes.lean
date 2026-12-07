import Frontend.MemoryRegisterTypes

namespace PTX.Model.Source

/-- PTX9.4 §9.4 Table26: ordinary scalar operations require equal widths.
The ld/st/cvt relaxation has its own check and does not apply here. -/
def scalarRegisterTypeAllowed (instruction register : ScalarType) : Bool :=
  decide (sourceTypeBits instruction=sourceTypeBits register) &&
    match instruction,register with
    | .pred,.pred=>true
    | .raw _,.raw _ | .raw _,.unsigned _ | .raw _,.signed _ | .raw _,.float _=>true
    | .unsigned _,.raw _ | .unsigned _,.unsigned _ | .unsigned _,.signed _=>true
    | .signed _,.raw _ | .signed _,.unsigned _ | .signed _,.signed _=>true
    | .float _,.raw _=>true
    | .float first,.float second=>first==second
    | _,_=>false

def validateScalarDeclaredRegister (classes : List DeclaredRegClass)
    (type : ScalarType) (name : String) : M Unit := do
  let declared←declaredRegisterType classes name
  unless scalarRegisterTypeAllowed type declared do
    throw s!"scalar register {name} has incompatible declared type"
  pure ()

/-- Only register operands are checked here. Immediate syntax, labels,
relocations, special-register availability and operand positions continue
through their actual connected decoders, never through a success fallback. -/
def validateScalarSourceRegister (classes : List DeclaredRegClass)
    (type : ScalarType) : PTX.Syntax.Operand → M Unit
  | .register name=>do
      match sourceSpecialRegister name with
      | some (_,width)=>
          unless scalarRegisterTypeAllowed type (.unsigned
            (if width=64 then .w64 else .w32)) do
            throw "special-register type disagrees with scalar instruction"
      | none=>validateScalarDeclaredRegister classes type name
  | .symbol name=>do
      if classes.any (fun cls=>(cls.bank.index? name.toList).isSome) then
        validateScalarDeclaredRegister classes type name
      else pure ()
  | _=>pure ()

def validateScalarDestinationRegister (classes : List DeclaredRegClass)
    (type : ScalarType) : PTX.Syntax.Operand → M Unit
  | .register name | .symbol name=>validateScalarDeclaredRegister classes type name
  | _=>throw "scalar destination must be a declared register"

def validatePredicateSourceRegister (classes : List DeclaredRegClass) :
    PTX.Syntax.Operand → M Unit
  | .register name | .symbol name=>validateScalarDeclaredRegister classes .pred name
  | .negate (.register name) | .negate (.symbol name)=>
      validateScalarDeclaredRegister classes .pred name
  | _=>throw "predicate source must be a declared predicate register"

def validateSetpDestinationRegisters (classes : List DeclaredRegClass) :
    PTX.Syntax.Operand → M Unit
  | .pair [first,.sink]=>validateScalarDestinationRegister classes .pred first
  | .pair [first,second]=>do
      validateScalarDestinationRegister classes .pred first
      validateScalarDestinationRegister classes .pred second
  | operand=>validateScalarDestinationRegister classes .pred operand

def scalarProductDestinationType (part : String) (type : ScalarType) : M ScalarType:=do
  if part != "wide" then return type
  match type with
  | .unsigned .w16=>pure (.unsigned .w32)
  | .unsigned .w32=>pure (.unsigned .w64)
  | .signed .w16=>pure (.signed .w32)
  | .signed .w32=>pure (.signed .w64)
  | _=>throw "unsupported wide scalar product type"

/-- Original declaration-family validation for the connected scalar source
forms. This supplements existing qualifier, width and position decoding.
It does not certify matrix/atomic/protocol operand kinds or ISA inclusion. -/
def validateScalarInstructionRegisterTypes (classes : List DeclaredRegClass) :
    PTX.Syntax.Statement → M Unit
  | .instruction _ opcode operands=>do
      let tokens:=opcodeTokens opcode
      match tokens,operands with
      | "setp"::qualifiers,destination::first::second::extra=>
          let some token:=qualifiers.getLast? | throw "setp type missing"
          let type←sourceScalarType token
          validateSetpDestinationRegisters classes destination
          [first,second].forM (validateScalarSourceRegister classes type)
          extra.forM (validatePredicateSourceRegister classes)
      | ["selp",token],[destination,first,second,predicate]=>do
          let type←sourceScalarType token
          validateScalarDestinationRegister classes type destination
          [first,second].forM (validateScalarSourceRegister classes type)
          validatePredicateSourceRegister classes predicate
      | ["cvt",destinationToken,sourceToken],[destination,source]
      | ["cvt",_,destinationToken,sourceToken],[destination,source]=>do
          let destinationType←sourceScalarType destinationToken
          let sourceType←sourceScalarType sourceToken
          -- The current decoder requires exact declared widths for cvt.
          validateScalarDestinationRegister classes destinationType destination
          validateScalarSourceRegister classes sourceType source
      | ["shl",token],[destination,first,count]
      | ["shr",token],[destination,first,count]=>do
          let type←sourceScalarType token
          validateScalarDestinationRegister classes type destination
          validateScalarSourceRegister classes type first
          validateScalarSourceRegister classes (.unsigned .w32) count
      | ["mul",part,token],[destination,first,second]=>do
          let type←sourceScalarType token
          let destinationType←scalarProductDestinationType part type
          validateScalarDestinationRegister classes destinationType destination
          [first,second].forM (validateScalarSourceRegister classes type)
      | ["mad",part,token],[destination,first,second,addend]=>do
          let type←sourceScalarType token
          let destinationType←scalarProductDestinationType part type
          validateScalarDestinationRegister classes destinationType destination
          [first,second].forM (validateScalarSourceRegister classes type)
          validateScalarSourceRegister classes destinationType addend
      | operation::qualifiers,destination::sources=>
          if ["mov","add","sub","mul","div","rem","min","max","neg","abs",
              "not","and","or","xor","rcp","sqrt","rsqrt","ex2","lg2","fma"].contains operation then
            let some token:=qualifiers.getLast? | throw "scalar instruction type missing"
            let type←sourceScalarType token
            validateScalarDestinationRegister classes type destination
            if type=.pred then sources.forM (validatePredicateSourceRegister classes)
            else sources.forM (validateScalarSourceRegister classes type)
          else pure ()
      | _,_=>pure ()
  | _=>pure ()

end PTX.Model.Source
