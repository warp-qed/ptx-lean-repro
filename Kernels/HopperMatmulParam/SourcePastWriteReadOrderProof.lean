import Kernels.HopperMatmulParam.SourceThreadClockProof
import Kernels.HopperMatmulParam.SourceCopyOwnedHistoryProof
import Common.Proof.Execution.Collectives.BulkWgmmaReadRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Any source copy from an earlier or equal tile is visible to an actual
later consumer WGMMA read of that byte. The consumer's real acquire for the
copy's OWN tile supplies completion; later phase parity is never substituted. -/
theorem source_past_copy_before_wgmma_read
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (siteMember : site∈generationCopySiteLog p (coord p 0) p.slices copies.log)
    (issue effect : Nat)
    (issueHere : (w.graph e).event? issue=some (site.event p (coord p 0)))
    (effectOf : (w.graph e).asyncEffectOf issue effect)
    (hasMemory : ((w.graph e).memory? effect).isSome)
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (inLog : (counter,clock)∈source.log)
    (earlier : site.1 ≤ counter.toNat)
    (operation read operationClock : Nat)
    (operationPoint : (w.graph e).programPoint operation=
      some ⟨(geometry p).threadId thread,operationClock,0,0⟩)
    (operationDifference : operationClock+3=clock)
    (readOf : (w.graph e).wgmmaReadOf operation read)
    (byte : PhysicalByte) (address : ByteAddress)
    (writeAccess : (w.graph e).accessesAddress effect address byte)
    (readAccess : (w.graph e).accessesAddress read address byte)
    (writeProxy : (w.graph e).memoryProxy effect .async)
    (sameCTA : (w.graph e).sameCTA effect read) :
    w.cause e byte effect read := by
  have siteBound:=source_copy_site_tile_bound p profile initial a b pre e w copies site siteMember
  let earlierCounter:=BitVec.ofNat 32 site.1
  have word : earlierCounter.toNat=site.1 := by
    change site.1%4294967296=site.1
    apply Nat.mod_eq_of_lt
    have range:=p.slices.isLt
    omega
  obtain ⟨earlierClock,waitId,waitClock,waitIndex,earlierMember,waitHere,difference,waitPosition,selected⟩:=
    source_thread_successful_wait p profile initial a b pre e w constraints admitted complete
      producerSnapshot thread snapshot source earlierCounter (by omega)
  obtain ⟨completion,completionIndex,state,own,position,active,phase⟩:=
    source_copy_own_history p profile initial a b pre e w constraints admitted complete
      producerSnapshot copies site siteMember issue issueHere
  obtain ⟨observed,inScope⟩:=source_copy_observed_by_consumer_wait p profile initial a b pre
    e w constraints admitted complete producerSnapshot copies site siteMember issue completion
      completionIndex state issueHere own position active thread snapshot source.log source.trace
        (source.cta false) earlierCounter earlierClock earlierMember word.symm waitId waitClock waitIndex
          waitHere difference waitPosition
  have acquired:=source_effect_acquiring_completion p profile initial e w thread earlierCounter
    issue effect waitId waitClock effectOf hasMemory observed inScope waitHere
  have ordered:=source_thread_clocks_ordered p profile initial a b pre e admitted complete thread
    source.log (source.cta false)
  have clocks:=source.trace.ordered_member_clocks ordered earlierCounter counter earlierClock clock
    earlierMember inLog (by omega)
  have waitPoint:=(w.graph e).program_point_of_event waitId
    (successfulAcquireEvent p thread earlierCounter waitClock)
      ⟨(geometry p).threadId thread,waitClock,0,0⟩ waitHere rfl
  have before : (w.graph e).po waitId operation :=
    (w.graph e).po_of_instruction_lt _ _ _ _ waitPoint operationPoint rfl (by
      change waitClock < operationClock
      omega)
  exact (w.graph e).bulk_acquired_before_wgmma_read w.barriers w.mbarriers byte
    effect waitId operation read address acquired readOf writeAccess readAccess writeProxy sameCTA
      ((w.graph e).po_into_wgmma_base w.barriers w.mbarriers before)

#print axioms source_past_copy_before_wgmma_read
end HopperMatmulParam
