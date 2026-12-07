import Kernels.HopperMatmulParam.WitnessMatrixSharedReadOriginsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Every shared read in the SAME observed graph has an actual WGMMA
instruction and a bounded input slot. Observer reads are excluded by their
actual global layout, not by an assumed read-coverage constraint. -/
theorem matrix_graph_shared_read_origin
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (read : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (w.graph (matrixObserved p profile initial a b pre)).toByteGraph.reads read byte value)
    (shared : byte.allocation=6) :
    ∃ (id : Nat) (point : ProgramPoint) (record : WgmmaIssueRecord multiplySpec.n)
      (slot : Nat) (event : Event SymbolicByte),
      (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? id=some (point,⟨multiplySpec.n,record⟩) ∧
      slot < 9 ∧ (w.graph (matrixObserved p profile initial a b pre)).event? read=some event ∧
      event.origin=.asynchronous point.thread point.instruction 0 slot := by
  let e := matrixObserved p profile initial a b pre
  obtain ⟨operation,found,access,selected,physical⟩ := reading
  change (w.graph e).memory? read=some operation at found
  rcases graph_memory_cases p profile initial e w read operation found with
    ⟨thread,event,member,here,memoryHere⟩ | ⟨site,inDomain,rfl,here⟩
  · obtain ⟨id,point,record,slot,issueHere,bound,origin⟩ :=
      matrix_execution_shared_read_origins p profile initial a b pre w thread
        event operation access member memoryHere selected byte value physical shared
    exact ⟨id,point,record,slot,event,issueHere,bound,here,origin⟩
  · have accessEq : (⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩ :
        MemoryAccess SymbolicByte)=access := Option.some.inj selected
    subst access
    have same := observer_access_physical_unique (memory p initial).layout site
      (e.observed site.physical) byte value (e.domain.resolved site inDomain) physical
    obtain ⟨device,global⟩ := e.domain.global site inDomain
    have outside := global_layout_not_shared p initial site.address device global
      site.physical (e.domain.resolved site inDomain)
    exact False.elim (outside (same.1.symm ▸ shared))

#print axioms matrix_graph_shared_read_origin
end HopperMatmulParam.Witness
