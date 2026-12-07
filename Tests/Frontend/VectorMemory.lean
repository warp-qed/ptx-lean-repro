import Frontend.Memory
import Frontend.ModuleFeatures

namespace PTX.Model.Tests.VectorMemorySource
open Source

def env : OperandEnvironment :=
  ⟨[⟨"%r".toList,8,32⟩,⟨"%rd".toList,8,64⟩],[]⟩
def address : PTX.Syntax.Operand:=.address [.register "%rd0"]
def four : PTX.Syntax.Operand:=
  .vector [.register "%r0",.register "%r1",.register "%r2",.register "%r3"]

/-- Inspect the result constructor and actual component registers rather
than merely testing that some decoder branch succeeds. -/
theorem vector_load_retains_shape_and_components :
    (do
      let operation←decodeEntryOpcode env [] "ld.acquire.gpu.global.v4.u32" [four,address]
      match operation with
      | .vectorLoad spec=>pure (spec.count.lanes,spec.type,spec.space,spec.attributes.semantics,
          spec.attributes.scope,(List.finRange spec.count.lanes).map spec.destination)
      | _=>throw "vector load constructor required" : M _) =
      .ok (4,ScalarType.unsigned .w32,AddressSpace.global,MemorySemantics.acquire,
        some Scope.gpu,[0,1,2,3]) := rfl

theorem vector_store_retains_register_sources :
    (do
      let operation←decodeEntryOpcode env [] "st.release.gpu.global.v4.u32" [address,four]
      match operation with
      | .vectorStore spec=>pure (spec.count.lanes,spec.attributes.semantics,
          (List.finRange spec.count.lanes).all (fun i=>match spec.source i with
            | .register r=>r==i.val | _=>false))
      | _=>throw "vector store constructor required" : M _) =
      .ok (4,MemorySemantics.release,true) := rfl

theorem bad_tuple_arity_rejected :
    (decodeEntryOpcode env [] "ld.global.v2.u32" [four,address]).toOption=none := rfl

theorem vector_store_literal_not_a_register :
    (decodeEntryOpcode env [] "st.global.v2.u32"
      [address,.vector [.register "%r0",.literal "1"]]).toOption=none := rfl

theorem strong_parameter_vector_rejected :
    (decodeEntryOpcode env [] "ld.acquire.gpu.param.v4.u32" [four,address]).toOption=none := rfl

theorem readonly_vector_store_rejected :
    (decodeEntryOpcode env [] "st.const.v4.u32" [address,four]).toOption=none := rfl

theorem unknown_qualifier_not_discarded :
    (decodeEntryOpcode env [] "ld.global.nc.v4.u32" [four,address]).toOption=none := rfl

theorem vector_half_data_requires_raw_memory_type :
    (decodeEntryOpcode env [] "ld.global.v4.f16" [four,address]).toOption=none := rfl

end PTX.Model.Tests.VectorMemorySource
