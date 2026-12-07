import Kernels.HopperMatmulParam.SourceCopyRefillSiteProof
import Kernels.HopperMatmulParam.SourceRefillAccessConstructorProof
import Kernels.HopperMatmulParam.TmaStoreByteWitnessProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A real source refill supplies a real write byte of either issued A/B
copy. The byte value is its actual payload; the cycle argument does not
assume an expected WGMMA input or completed matrix result. -/
theorem SourceRefillAccesses.actual_write_byte
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (producer : Bool)
    (iteration : SourceIteration)
    (data : SourceRefillAccesses p profile initial a b e thread tripCount producer iteration)
    (enabled : (refillFlag iteration.1 tripCount && producer)=true)
    (role : Fin 2) (issue : Nat)
    (issueHere : (w.graph e).asyncIssue? issue=some
      (⟨(geometry p).threadId thread,iteration.2+7+role.val,0,0⟩,
        ⟨⟨(geometry p).threadId thread,iteration.2+7+role.val,0⟩,
          .mbarrier (objectAddress p thread (stageIndex iteration.1)) (roleTransferBytes role)⟩)) :
    ∃ (effect : Nat) (byte : PhysicalByte) (value : SymbolicByte) (address : ByteAddress),
      (w.graph e).toByteGraph.writes effect byte value ∧
      (w.graph e).accessesAddress effect address byte ∧
      (w.graph e).memoryProxy effect .async ∧
      (w.graph e).asyncIssueOrder issue effect := by
  obtain ⟨index,entry,snapshot,clock,copies⟩:=data
  obtain ⟨bound,first,second,firstEq,da,db,aWrites,bWrites⟩:=copies enabled
  have firstClock : first.instruction=iteration.2+7 := by
    rw [firstEq]
    change (refillDispatch iteration.1 tripCount producer snapshot.computed.final).instruction+1=_
    rw [snapshot.refill_cta_clock enabled,clock]
  have secondClock : second.instruction=iteration.2+8 := by
    rw [da.instruction,firstClock]
  have refilledInThread:=snapshot.refill_events_in_thread p profile initial e admitted complete
    thread index iteration.1 tripCount producer entry
  have secondInThread : second.events⊆e.execution.threadEvents thread :=
    fun _ member=>refilledInThread (db.events_subset member)
  fin_cases role
  · obtain ⟨payload,access,size,two,made,member⟩:=aWrites (0:Fin 64) (0:Fin 16)
    change (w.graph e).asyncIssue? issue=some
      (⟨(geometry p).threadId thread,iteration.2+7,0,0⟩,
        ⟨⟨(geometry p).threadId thread,iteration.2+7,0⟩,
          .mbarrier (objectAddress p thread (stageIndex iteration.1)) (roleTransferBytes 0)⟩)
      at issueHere
    rw [←firstClock] at issueHere
    exact actual_tma_store_byte_witness p profile initial e w thread first.instruction 2 issue
      (stageIndex iteration.1) 0 issueHere _ payload access made (secondInThread member)
  · obtain ⟨payload,access,size,two,made,member⟩:=bWrites (0:Fin 8) (0:Fin 16)
    change (w.graph e).asyncIssue? issue=some
      (⟨(geometry p).threadId thread,iteration.2+8,0,0⟩,
        ⟨⟨(geometry p).threadId thread,iteration.2+8,0⟩,
          .mbarrier (objectAddress p thread (stageIndex iteration.1)) (roleTransferBytes 1)⟩)
      at issueHere
    rw [←secondClock] at issueHere
    exact actual_tma_store_byte_witness p profile initial e w thread second.instruction 2 issue
      (stageIndex iteration.1) 1 issueHere _ payload access made (refilledInThread member)

#print axioms SourceRefillAccesses.actual_write_byte
end HopperMatmulParam
