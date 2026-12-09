import Common.PTX.MemoryModel.Protocols.WgmmaProtocolCore
namespace PTX.Model.ExecutionGraph
theorem wgmma_input_read_access
    (g : ExecutionGraph SymbolicByte) (point : ProgramPoint) (slot : Nat)
    (address : BitVec 64) (format : FloatFormat) (value : ℝ) (read : Nat)
    (input : g.wgmmaInputRead point slot address format value read)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : g.memory? read=some operation) (selected : operation.read=some access) :
    access.footprint.space=.shared point.thread.cta ∧ access.footprint.base=address ∧
      ∃ size : access.footprint.size=format.bytes,
        ∀ i : Fin format.bytes,access.payload (i.cast size.symm)=realBytes format value i := by
  obtain ⟨event,actual,facet,here,origin,memory,owner,kind,attributes,readFacet,
    write,space,base,size,values⟩:=input
  have opEq:=Option.some.inj (memory.symm.trans found)
  subst actual
  have accessEq:=Option.some.inj (readFacet.symm.trans selected)
  subst facet
  exact ⟨space,base,size,values⟩
#print axioms wgmma_input_read_access
end PTX.Model.ExecutionGraph
