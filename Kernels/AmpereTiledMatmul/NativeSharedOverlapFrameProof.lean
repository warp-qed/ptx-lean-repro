import Kernels.AmpereTiledMatmul.NativeSharedReadWriteCauseFrameProof
import Kernels.AmpereTiledMatmul.SharedOverlapClassificationProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Every actual virtual-overlap partner of a shared write is recovered
from the full source inventory. Actual Observer events are retained. -/
theorem graph_shared_selected_operation (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte) (cta : CTAId)
    (actual : (w.graph e).memory? id=some operation)
    (selected : operation.read=some access ∨ operation.write=some access)
    (shared : access.footprint.space=.shared cta) :
    ∃ thread : ThreadCoord (geometry p),
      ((w.graph e).memory? id=some
        ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩) ∨
      ((w.graph e).memory? id=some
        ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩) := by
  rcases selected with reading | writing
  · obtain ⟨thread,event,slice,_,_,_,here,classed⟩:=
      graph_shared_read_source p profile initial a b pre larger extension e complete w constraints
        id operation access cta actual reading shared
    refine ⟨thread,Or.inl ?_⟩
    rcases classed with classed | classed <;>
      exact classified_matrix_read_memory p (w.graph e) thread _ id event access here classed
  · obtain ⟨thread,event,slice,_,_,_,here,classed⟩:=
      graph_shared_write_source p profile initial a b pre larger extension e complete w constraints
        id operation access cta actual writing shared
    refine ⟨thread,Or.inr ?_⟩
    rcases classed with classed | classed
    · exact classified_copy_memory p (w.graph e) thread false _ id event access here classed
    · exact classified_copy_memory p (w.graph e) thread true _ id event access here classed

/-- Virtual overlap with a real shared write forces the other actual facet
into the same shared namespace. The canonical endpoint is then recovered
from the complete actual trace, including Observer exclusion by its domain. -/
theorem shared_write_overlap_other_operation (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (write other : Nat) (writeOperation : MemoryOperation SymbolicByte) (writeAccess : MemoryAccess SymbolicByte)
    (cta : CTAId) (writeHere : (w.graph e).memory? write=some writeOperation)
    (written : writeOperation.write=some writeAccess)
    (shared : writeAccess.footprint.space=.shared cta)
    (overlap : (w.graph e).toByteGraph.virtualOverlap write other) :
    ∃ (thread : ThreadCoord (geometry p)) (access : MemoryAccess SymbolicByte),
      access.footprint.space=.shared cta ∧
      (((w.graph e).memory? other=some
        ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩) ∨
       ((w.graph e).memory? other=some
        ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩)) := by
  obtain ⟨writer,writeEvent,writeSlice,_,_,_,writeEventHere,writeClass⟩:=
    graph_shared_write_source p profile initial a b pre larger extension e complete w constraints
      write writeOperation writeAccess cta writeHere written shared
  have canonical : (w.graph e).memory? write=some
      ⟨.gpuThread ((geometry p).threadId writer),.store,⟨.weak,none,.generic⟩,none,some writeAccess⟩:=by
    rcases writeClass with writeClass | writeClass
    · exact classified_copy_memory p (w.graph e) writer false _ write writeEvent writeAccess writeEventHere writeClass
    · exact classified_copy_memory p (w.graph e) writer true _ write writeEvent writeAccess writeEventHere writeClass
  obtain ⟨firstOperation,secondOperation,left,right,firstMemory,secondMemory,leftSelected,rightSelected,overlap⟩:=overlap
  have firstEq:=Option.some.inj (firstMemory.symm.trans canonical)
  rw [firstEq] at leftSelected
  have leftEq:=store_selected_access_unique ((geometry p).threadId writer) writeAccess left leftSelected
  rw [leftEq] at overlap
  obtain ⟨address,leftContains,rightContains⟩:=overlap
  have rightSpace : right.footprint.space=.shared cta:=
    rightContains.1.symm.trans (leftContains.1.trans shared)
  obtain ⟨thread,actual⟩:=graph_shared_selected_operation p profile initial a b pre larger extension e complete w constraints
    other secondOperation right cta secondMemory rightSelected rightSpace
  exact ⟨thread,right,rightSpace,actual⟩

#print axioms graph_shared_selected_operation
#print axioms shared_write_overlap_other_operation
end AmpereTiledMatmul.NativeFrame
