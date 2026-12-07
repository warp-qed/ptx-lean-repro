import Kernels.HopperMatmulParam.SourceProducerWaitProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Distinct source generations reusing a physical stage have ordered async
data effects. The proof uses the earlier copy's own acquiring completion and
the later actual issue-to-data suffix, without an issue-to-complete BC edge. -/
theorem source_ordered_copy_effects_cause
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (first last : SourceCopySite)
    (firstMember : first∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (lastMember : last∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (stage : generationStage first.1=generationStage last.1)
    (ordered : first.1 < last.1)
    (firstIssue lastIssue firstEffect lastEffect : Nat)
    (firstHere : (w.graph e).event? firstIssue=some (first.event p (coord p 0)))
    (lastHere : (w.graph e).event? lastIssue=some (last.event p (coord p 0)))
    (effectOf : (w.graph e).asyncEffectOf firstIssue firstEffect)
    (hasMemory : ((w.graph e).memory? firstEffect).isSome)
    (laterData : (w.graph e).asyncIssueOrder lastIssue lastEffect)
    (byte : PhysicalByte) (address : ByteAddress)
    (firstAccess : (w.graph e).accessesAddress firstEffect address byte)
    (lastAccess : (w.graph e).accessesAddress lastEffect address byte)
    (firstProxy : (w.graph e).memoryProxy firstEffect .async)
    (lastProxy : (w.graph e).memoryProxy lastEffect .async)
    (sameCTA : (w.graph e).sameCTA firstEffect lastEffect) :
    w.cause e byte firstEffect lastEffect := by
  have firstBound:=source_copy_site_tile_bound p profile initial a b pre e w inventory first firstMember
  let counter:=BitVec.ofNat 32 first.1
  have word : counter.toNat=first.1 := by
    change first.1%4294967296=first.1
    apply Nat.mod_eq_of_lt
    have range:=p.slices.isLt
    omega
  obtain ⟨clock,waitId,waitClock,waitIndex,inLog,waitHere,difference,waitPosition,selected⟩:=
    source_producer_wait p profile initial a b pre e w constraints admitted complete snapshot
      inventory counter (by omega)
  obtain ⟨completion,completionIndex,state,own,position,active,phase⟩:=
    source_copy_own_history p profile initial a b pre e w constraints admitted complete snapshot
      inventory first firstMember firstIssue firstHere
  have firstStage : generationStage first.1=stageIndex counter := by
    apply Fin.ext
    change first.1%2=counter.toNat%2
    rw [word]
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),first.2.2,0,0⟩
  let record : AsyncIssueRecord:=
    ⟨⟨(geometry p).threadId (coord p 0),first.2.2,0⟩,
      .mbarrier (objectAddress p (coord p 0) (generationStage first.1)) (roleTransferBytes first.2.1)⟩
  have issueHere : (w.graph e).asyncIssue? firstIssue=some (point,record) := by
    simp only [ExecutionGraph.asyncIssue?,firstHere,SourceCopySite.event,sourceCopyIssueAt,point,record]
  rw [firstStage] at position active
  obtain ⟨observed,inScope⟩:=source_completion_observed_by_matching_wait p profile initial a b pre
    e w constraints complete (coord p 0) (coord p 0) counter firstIssue completion completionIndex
      waitId waitIndex waitClock point record state issueHere rfl own position active waitPosition
      waitHere (by rw [phase,selected,word])
  have acquired:=source_effect_acquiring_completion p profile initial e w (coord p 0) counter
    firstIssue firstEffect waitId waitClock effectOf hasMemory observed inScope waitHere
  have parity:=congrArg Fin.val stage
  change first.1%2=last.1%2 at parity
  have later : 2 ≤ last.1 := by omega
  obtain ⟨lastCounter,lastClock,lastInLog,enabled,lastTile,lastClockEq⟩:=
    source_copy_site_refill p (coord p 0) p.slices inventory.log last lastMember later
  have pointLast : (w.graph e).programPoint lastIssue=some
      ⟨(geometry p).threadId (coord p 0),last.2.2,0,0⟩ :=
    (w.graph e).program_point_of_event lastIssue _ _ lastHere rfl
  have clocks:=source_inventory_clocks_ordered p profile initial a b pre e admitted complete
    inventory.log inventory.cta
  have before:=source_inventory_wait_before_refill_issue p profile initial e w p.slices inventory.log
    inventory.trace clocks counter lastCounter clock lastClock inLog lastInLog (by omega)
      last.2.1 waitId waitClock lastIssue last.2.2 waitHere difference pointLast lastClockEq
  exact (w.graph e).bulk_buffer_reuse_after_acquire w.barriers w.mbarriers byte
    firstEffect waitId lastIssue lastEffect address acquired firstAccess lastAccess firstProxy
      lastProxy sameCTA before laterData

#print axioms source_ordered_copy_effects_cause
end HopperMatmulParam
