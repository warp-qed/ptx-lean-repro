import Frontend.Memory
namespace PTX.Model.Tests.RegisterMemorySource
open Source
def env : OperandEnvironment :=
  ⟨[⟨"%r".toList,8,32⟩,⟨"%rd".toList,8,64⟩],[]⟩
def address : PTX.Syntax.Operand:=.address [.register "%rd0"]
def tuple32 : PTX.Syntax.Operand:=
  .vector [.register "%r0",.register "%r1",.register "%r2",.register "%r3"]
def tuple64 : PTX.Syntax.Operand:=
  .vector [.register "%rd1",.register "%rd2"]

noncomputable def transferView (opcode : String) (operands : List PTX.Syntax.Operand) :
    M (Nat × List Nat) := do
  let operation←decodeEntryOpcode env [] opcode operands
  match operation with
  | .registerMemory (.load spec)=>pure (sourceTypeBits spec.load.type,[spec.registerWidth])
  | .registerMemory (.store spec)=>pure (sourceTypeBits spec.store.type,[spec.registerWidth])
  | .registerMemory (.vectorLoad spec)=>pure (sourceTypeBits spec.load.type,
      (List.finRange spec.load.count.lanes).map spec.registerWidth)
  | .registerMemory (.vectorStore spec)=>pure (sourceTypeBits spec.store.type,
      (List.finRange spec.store.count.lanes).map spec.registerWidth)
  | _=>throw "declared-register memory transfer required"

theorem source_keeps_memory_and_declared_register_widths :
    ([("ld.global.u8",[.register "%r0",address]),
      ("ld.global.s16",[.register "%rd1",address]),
      ("st.global.u16",[address,.register "%r0"]),
      ("ld.global.v4.u8",[tuple32,address]),
      ("st.global.v2.s16",[address,tuple64])].mapM
        (fun pair=>transferView pair.1 pair.2))=
      .ok [(8,[32]),(16,[64]),(16,[32]),(8,[32,32,32,32]),(16,[64,64])] := rfl

theorem narrow_register_not_silently_extended :
    (decodeEntryOpcode env [] "ld.global.u64" [.register "%r0",address]).toOption=none := rfl

theorem wider_store_still_requires_register :
    (decodeEntryOpcode env [] "st.global.u8" [address,.literal "7"]).toOption=none := rfl

#print axioms source_keeps_memory_and_declared_register_widths
#print axioms narrow_register_not_silently_extended
#print axioms wider_store_still_requires_register
end PTX.Model.Tests.RegisterMemorySource
