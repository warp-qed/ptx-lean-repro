import Kernels.HopperMatmulParam.MemoryRaceFoundationProof
import Common.Proof.Execution.State.ByteGraphFacetRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Shape of an actual racing endpoint on C/shared storage. Input-only
facets and API observers are excluded by proved storage/order facts. -/
theorem racing_endpoint_shape (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id other : Nat) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (value : SymbolicByte) (byte : PhysicalByte)
    (allocation : byte.allocation=2 ∨ byte.allocation=6)
    (actual : (w.graph e).memory? id=some operation)
    (selected : operation.read=some access ∨ operation.write=some access)
    (physical : access.atPhysical (memory p initial).layout byte value)
    (racing : (w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) id other ∨
      (w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) other id) :
    operation.wellFormed ∧ ∀ facet,(operation.read=some facet ∨ operation.write=some facet) →
      facet.footprint.size=(if byte.allocation=6 then 2 else 4) ∧
      facet.footprint.base.toNat%(if byte.allocation=6 then 2 else 4)=0:=by
  rcases graph_operation_regime p profile initial a b pre e complete w id operation actual with
    ⟨well,regime⟩ | ⟨site,inDomain,observer,eventHere⟩
  · rcases regime with prefixAccess | ⟨readonly,store,write,space,size,aligned⟩
    · rcases prefixAccess access selected with ⟨⟨owner,space⟩,size,aligned⟩ | input
      · have shared:=shared_write_allocation p initial access owner space byte value physical
        refine ⟨well,?_⟩
        simpa only [shared,ite_true] using operation.all_facet_shapes well access selected 2 size aligned
      · obtain ⟨notOutput,notShared⟩:=input byte value physical
        rcases allocation with output | shared
        · exact False.elim (notOutput output)
        · exact False.elim (notShared shared)
    · rcases selected with read | written
      · rw [readonly] at read;cases read
      · have equal:=Option.some.inj (written.symm.trans write)
        subst store
        obtain ⟨address,valueAt,layout⟩:=physical
        have contains : access.footprint.contains address:=by
          by_contra outside
          simp [MemoryAccess.atAddress,outside] at valueAt
        have notShared:=global_layout_not_shared p initial address p.launch.device (contains.1.trans space) byte layout
        refine ⟨well,?_⟩
        simpa only [ite_eq_right notShared] using operation.all_facet_shapes well access (Or.inr written) 4 size aligned
  · have noRace:=observer_operation_no_race p profile initial a b pre e complete w id site inDomain eventHere other
    rcases racing with forward | backward
    · exact False.elim (noRace.1 forward)
    · exact False.elim (noRace.2 backward)

#print axioms racing_endpoint_shape
end HopperMatmulParam
