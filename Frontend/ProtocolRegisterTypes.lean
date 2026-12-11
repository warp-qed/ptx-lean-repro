import Frontend.OperandRegisterTypes

namespace PTX.Model.Source

def validateProtocolCount32 (classes : List DeclaredRegClass) (operand : PTX.Syntax.Operand) : M Unit :=
  validateScalarSourceRegister classes (.unsigned .w32) operand

/-- Opaque state tokens and cache policy words use their explicit bit width;
unsigned numeric counts have a separate family check. -/
def validateProtocolWord64 (classes : List DeclaredRegClass) (operand : PTX.Syntax.Operand) : M Unit :=
  validateScalarSourceRegister classes (.raw .w64) operand

def validateProtocolTokenDestination (classes : List DeclaredRegClass) :
    PTX.Syntax.Operand → M Unit
  | .sink=>pure ()
  | operand=>validateScalarDestinationRegister classes (.raw .w64) operand

def validateCopySourceExtentRegister (classes : List DeclaredRegClass) :
    PTX.Syntax.Operand → M Unit
  | operand@(.negate _)=>validatePredicateSourceRegister classes operand
  | operand@(.register name) | operand@(.symbol name)=>do
      let declared←declaredRegisterType classes name
      if declared=.pred then validatePredicateSourceRegister classes operand
      else validateProtocolCount32 classes operand
  | _=>pure ()

/-- Check declaration families at protocol operand positions before the
existing decoder checks spelling, qualifiers, target, width and constants.
Unknown forms still pass to that decoder's explicit rejection, never to a
different semantic instruction. No runtime protocol or memory axiom changes. -/
def validateProtocolRegisterTypes (classes : List DeclaredRegClass) :
    PTX.Syntax.Statement → M Unit
  | .instruction _ opcode operands=>do
      let tokens:=opcodeTokens opcode
      match tokens,operands with
      | "tensormap"::"replace"::_,[address,value]=>do
          validateMemoryAddressRegister classes address
          validateProtocolWord64 classes value
      | ("bar"::_),[resource] | ("barrier"::_),[resource]=>
          validateProtocolCount32 classes resource
      | ("bar"::_),[resource,count] | ("barrier"::_),[resource,count]=>do
          validateProtocolCount32 classes resource
          validateProtocolCount32 classes count
      | "shfl"::_,[destination,input,offset,clamp,members]=>do
          match destination with
          | .pair [word,.sink]=>validateScalarDestinationRegister classes (.raw .w32) word
          | .pair [word,predicate]=>do
              validateScalarDestinationRegister classes (.raw .w32) word
              validateScalarDestinationRegister classes .pred predicate
          | word=>validateScalarDestinationRegister classes (.raw .w32) word
          validateScalarSourceRegister classes (.raw .w32) input
          [offset,clamp,members].forM (validateProtocolCount32 classes)
      | "mbarrier"::operation::qualifiers,_=>
          match operation,operands with
          | "init",[address,count] | "expect_tx",[address,count]
          | "complete_tx",[address,count]=>do
              validateMemoryAddressRegister classes address
              validateProtocolCount32 classes count
          | "inval",[address]=>validateMemoryAddressRegister classes address
          | "arrive",state::address::counts | "arrive_drop",state::address::counts=>do
              validateProtocolTokenDestination classes state
              validateMemoryAddressRegister classes address
              counts.forM (validateProtocolCount32 classes)
          | "test_wait",destination::address::target::hints
          | "try_wait",destination::address::target::hints=>do
              validateScalarDestinationRegister classes .pred destination
              validateMemoryAddressRegister classes address
              if qualifiers.contains "parity" then validateProtocolCount32 classes target
              else validateProtocolWord64 classes target
              hints.forM (validateProtocolCount32 classes)
          | _,_=>pure ()
      | ["cp","async","bulk","commit_group"],_
      | ["cp","async","bulk","wait_group"],_
      | ["cp","async","bulk","wait_group","read"],_
      | ["cp","async","commit_group"],_
      | ["cp","async","wait_group"],_
      | ["cp","async","wait_all"],_=>pure ()
      | "cp"::"async"::"bulk"::"tensor"::qualifiers,destination::source::barrier::extra=>do
          validateMemoryAddressRegister classes destination
          validateMemoryAddressRegister classes barrier
          match source with
          | .address [map,.vector [x,y]]=>do
              validateMemoryAddressRegister classes (.address [map])
              [x,y].forM (validateScalarSourceRegister classes (.signed .w32))
          | _=>pure ()
          extra.forM (validateProtocolWord64 classes)
      | "cp"::"async"::"bulk"::qualifiers,destination::source::size::extra=>do
          validateMemoryAddressRegister classes destination
          validateMemoryAddressRegister classes source
          validateProtocolCount32 classes size
          if qualifiers.contains "bulk_group" then
            extra.forM (validateProtocolWord64 classes)
          else
            match extra with
            | barrier::policies=>do
                validateMemoryAddressRegister classes barrier
                policies.forM (validateProtocolWord64 classes)
            | []=>pure ()
      | "cp"::"async"::"mbarrier"::_,[address]=>
          validateMemoryAddressRegister classes address
      | "cp"::"async"::_,destination::source::_size::extent=>do
          validateMemoryAddressRegister classes destination
          validateMemoryAddressRegister classes source
          extent.forM (validateCopySourceExtentRegister classes)
      | ["fence","proxy","tensormap::generic","acquire",_],[address,_]=>
          validateMemoryAddressRegister classes address
      | _,_=>pure ()
  | _=>pure ()
end PTX.Model.Source
