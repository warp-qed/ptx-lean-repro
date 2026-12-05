import Kernels.HopperMatmul.DescriptorBootstrapPairProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem AccessPair.distinct {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) :
    pair.writeId≠pair.readId:=by
  intro same
  have w:=pair.write_operation
  rw [same,pair.read_operation] at w
  have equal:=congrArg MemoryOperation.kind (Option.some.inj w)
  change MemoryOperationKind.load=MemoryOperationKind.store at equal
  cases equal

/-- Both actual accesses touch allocation6,byte4098. Physical identity is
checked against the original kernel layout,not inferred just from overlap. -/
theorem AccessPair.physical_conflict {g : ExecutionGraph SymbolicByte} (pair : AccessPair g)
    (layout : g.layout=(memory params).layout) :
    g.toByteGraph.conflictAt ⟨6,4098⟩ pair.writeId pair.readId:=by
  let wi : Fin pair.written.footprint.size:=⟨2,by rw [pair.writeSize];decide⟩
  let ri : Fin pair.read.footprint.size:=⟨0,by rw [pair.readSize];decide⟩
  let address : ByteAddress:=⟨.shared ((geometry params).threadId (coord params 0)).cta,4098⟩
  have wa : pair.written.footprint.byteAt wi=address:=by
    simp only [Footprint.byteAt,pair.writeSpace,pair.writeBase,wi,address]
    rfl
  have ra : pair.read.footprint.byteAt ri=address:=by
    simp only [Footprint.byteAt,pair.readSpace,pair.readBase,ri,address]
    rfl
  have resolved : g.layout address=some ⟨6,4098⟩:=by rw [layout];decide
  have written : pair.written.atPhysical g.layout ⟨6,4098⟩ (pair.written.payload wi):=
    MemoryAccess.atPhysical_iff_index _ _ _ _ |>.mpr ⟨wi,by rw [wa];exact resolved,rfl⟩
  have read : pair.read.atPhysical g.layout ⟨6,4098⟩ (pair.read.payload ri):=
    MemoryAccess.atPhysical_iff_index _ _ _ _ |>.mpr ⟨ri,by rw [ra];exact resolved,rfl⟩
  refine ⟨pair.distinct,?_,Or.inl ⟨?_,Or.inl ?_⟩⟩
  · exact ⟨pair.writeOperation,pair.readOperation,pair.written,pair.read,
      pair.write_operation,pair.read_operation,Or.inr rfl,Or.inl rfl,pair.overlap⟩
  · exact ⟨pair.written.payload wi,pair.writeOperation,pair.write_operation,pair.written,rfl,written⟩
  · exact ⟨pair.read.payload ri,pair.readOperation,pair.read_operation,pair.read,rfl,read⟩

/-- The remaining distinction is precisely actual byte causality. This is
conditional: it supplies no missing protocol witness or absent-order proof. -/
theorem AccessPair.noMixed_requires_cause {g : ExecutionGraph SymbolicByte} (pair : AccessPair g)
    (layout : g.layout=(memory params).layout) (cause : PhysicalByte → Rel Nat)
    (noMixed : g.toByteGraph.noMixedSizeRace g.po cause) :
    cause ⟨6,4098⟩ pair.writeId pair.readId ∨ cause ⟨6,4098⟩ pair.readId pair.writeId:=by
  classical
  by_contra absent
  have forward : ¬cause ⟨6,4098⟩ pair.writeId pair.readId:=fun h=>absent (Or.inl h)
  have backward : ¬cause ⟨6,4098⟩ pair.readId pair.writeId:=fun h=>absent (Or.inr h)
  exact pair.not_uniform (noMixed pair.writeId pair.readId
    ⟨⟨6,4098⟩,pair.physical_conflict layout,forward,backward,pair.not_strong⟩)

#print axioms AccessPair.distinct
#print axioms AccessPair.physical_conflict
#print axioms AccessPair.noMixed_requires_cause
end HopperMatmul.DescriptorBootstrap
