import Frontend.ScalarRegisterTypes

namespace PTX.Model.Source

/-- Register address operands use integer/bit types, with the width still
checked by the address decoder. A same-width floating declaration is not
an address register. Relocations remain checked by actual module ABI rules. -/
def validateAddressRegisterName (classes : List DeclaredRegClass) (name : String) : M Unit := do
  let type←declaredRegisterType classes name
  match type with
  | .raw .w32 | .raw .w64 | .unsigned .w32 | .unsigned .w64
  | .signed .w32 | .signed .w64=>pure ()
  | _=>throw "address register requires a 32/64-bit integer or bit declaration"

def validateAddressBaseRegister (classes : List DeclaredRegClass) :
    PTX.Syntax.Operand → M Unit
  | .register name=>validateAddressRegisterName classes name
  | .symbol name=>do
      if classes.any (fun cls=>(cls.bank.index? name.toList).isSome) then
        validateAddressRegisterName classes name
      else pure ()
  | _=>pure ()

def validateMemoryAddressRegister (classes : List DeclaredRegClass) :
    PTX.Syntax.Operand → M Unit
  | .address [.offset _ base _]=>validateAddressBaseRegister classes base
  | .address [base]=>validateAddressBaseRegister classes base
  | _=>pure ()

/-- Atomic data has exact instruction width under Table26, including the
CAS replacement. Sink destinations are retained by the existing decoder. -/
def validateAtomicDataRegisterTypes (classes : List DeclaredRegClass)
    (type : ScalarType) (destination address : PTX.Syntax.Operand)
    (sources : List PTX.Syntax.Operand) : M Unit := do
  match destination with
  | .sink=>pure ()
  | _=>validateScalarDestinationRegister classes type destination
  validateMemoryAddressRegister classes address
  sources.forM (validateScalarSourceRegister classes type)

/-- Address and atomic operand families for ordinary memory/cvta/atom.
Collective register formats and protocol operand positions have separate
validators and are not silently claimed covered by this function. -/
def validateMemoryOperandRegisterTypes (classes : List DeclaredRegClass) :
    PTX.Syntax.Statement → M Unit
  | .instruction _ opcode operands=>do
      match opcodeTokens opcode,operands with
      | "ld"::_,[_,address] | "st"::_,[address,_]=>
          validateMemoryAddressRegister classes address
      | "atom"::tokens,destination::address::sources=>do
          let some token:=tokens.getLast? | throw "atomic instruction type missing"
          let type←sourceScalarType token
          validateAtomicDataRegisterTypes classes type destination address sources
      | "cvta"::_,[destination,source]=>do
          match destination with
          | .register name | .symbol name=>validateAddressRegisterName classes name
          | _=>throw "cvta destination must be a declared address register"
          validateAddressBaseRegister classes source
      | _,_=>pure ()
  | _=>pure ()

end PTX.Model.Source
