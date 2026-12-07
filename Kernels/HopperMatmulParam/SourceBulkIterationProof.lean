import Kernels.HopperMatmulParam.BulkIssueProjectionLoopProof
import Kernels.HopperMatmulParam.EntryDescriptorInvariantProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def sourceCopyIssueAt (p : Params) (thread : ThreadCoord (geometry p))
    (stage role : Fin 2) (clock : Nat) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,clock,0,0⟩,
    .asyncIssue ⟨⟨(geometry p).threadId thread,clock,0⟩,
      .mbarrier (objectAddress p thread stage) (roleTransferBytes role)⟩⟩

def refillCopyIssueLog (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (producer : Bool) (iteration : SourceIteration) : List (Event SymbolicByte) :=
  if refillFlag iteration.1 tripCount && producer then
    [sourceCopyIssueAt p thread (stageIndex iteration.1) 0 (iteration.2+7),
     sourceCopyIssueAt p thread (stageIndex iteration.1) 1 (iteration.2+8)]
  else []

theorem IterationSnapshot.bulk_issue_projection
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (registers : DescriptorRegisters p entry) :
    bulkIssueEvents snapshot.final.events=bulkIssueEvents entry.events++
      refillCopyIssueLog p thread tripCount producer (counter,snapshot.ctaClock) := by
  by_cases enabled : (refillFlag counter tripCount && producer)=true
  · rcases snapshot.refillData with ⟨active,first,second,firstEq,da,db⟩ | ⟨disabled,unchanged⟩
    · have maps:=snapshot.refill_descriptor_pointers p initial profile thread O index
        counter tripCount producer entry registers first second firstEq da
      have firstRegister : first.registers 13=some (.bits 32 (barrierWord counter)) := by
        rw [firstEq]
        exact (refill_dispatch_register_frame counter tripCount producer snapshot.computed.final 13
          (by decide) (by decide) (by decide)).trans snapshot.computed.tma_barrier_register
      have secondRegister : second.registers 13=some (.bits 32 (barrierWord counter)) :=
        (congrFun da.registers 13).trans firstRegister
      have firstClock : first.instruction=snapshot.ctaClock+7 := by
        rw [firstEq]
        change (refillDispatch counter tripCount producer snapshot.computed.final).instruction+1=_
        rw [snapshot.refill_cta_clock enabled]
      have secondClock : second.instruction=snapshot.ctaClock+8 := by
        rw [da.instruction,firstClock]
      have finalEvents : snapshot.final.events=snapshot.refilled.events := by
        cases flag : loopFlag counter tripCount <;>
          simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
            MachineState.advance,MachineState.write]
      have dispatchProjection : bulkIssueEvents
          (refillDispatch counter tripCount producer snapshot.computed.final).events=
          bulkIssueEvents snapshot.computed.final.events := by
        cases flag : refillFlag counter tripCount <;> cases producer <;>
          simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
            refillCompare,refillAdd,flag,MachineState.advance,MachineState.write]
      rw [finalEvents,db.refill_bulk_issue_projection a b pre second snapshot.refilled counter 1 maps.2 secondRegister,
        da.refill_bulk_issue_projection a b pre first second counter 0 maps.1 firstRegister,
        firstEq,expect_bulk_issue_projection,dispatchProjection,snapshot.computed.bulk_issue_projection]
      simp only [refillCopyIssueLog,enabled,ite_true,sourceCopyIssueAt,List.append_assoc,List.singleton_append]
      rw [←firstEq,firstClock,secondClock]
    · rw [disabled] at enabled
      cases enabled
  · have disabled : (refillFlag counter tripCount && producer)=false := by
      cases h : refillFlag counter tripCount && producer <;> simp_all
    rw [iteration_bulk_issue_projection_inactive snapshot disabled]
    simp [refillCopyIssueLog,disabled]

#print axioms IterationSnapshot.bulk_issue_projection
end HopperMatmulParam
