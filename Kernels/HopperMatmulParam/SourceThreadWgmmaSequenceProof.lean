import Kernels.HopperMatmulParam.SourceThreadIssueProof
import Common.Proof.Witness.WgmmaSourceOrdinalRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Recover a finite source-ordered inventory of ALL actual WGMMA issues.
The ordinal is the original loop counter, independently of matching labels. -/
theorem source_thread_wgmma_sequence_of_program_points
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (programPoints : (w.graph e).uniqueProgramPoints)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (source : SourceThreadInventory p profile initial e thread) :
    ∃ sequence : ExecutionGraph.WgmmaSourceSequence (w.graph e)
      ((geometry p).threadId thread) p.slices.toNat,
      ∀ i,∃ counter clock,(counter,clock)∈source.log ∧ counter.toNat=i.val ∧
        sequence.point i=sourceComputePoint p thread (counter,clock-3) := by
  classical
  have positive : 0 < p.slices.toNat := by have lower:=pre.atLeastTwoSlices;omega
  have length : source.log.length=p.slices.toNat := by
    simpa only [max_eq_right (show 1≤p.slices.toNat by omega)] using source.trace.from_zero_length
  let index (i : Fin p.slices.toNat) : Fin source.log.length:=⟨i.val,by rw [length];exact i.isLt⟩
  let iteration (i : Fin p.slices.toNat):=source.log[(index i).val]'(index i).isLt
  let point (i : Fin p.slices.toNat):=sourceComputePoint p thread ((iteration i).1,(iteration i).2-3)
  have member (i : Fin p.slices.toNat) : iteration i∈source.log :=
    List.mem_iff_getElem?.mpr ⟨(index i).val,List.getElem?_eq_getElem (index i).isLt⟩
  have actual (i : Fin p.slices.toNat) :
      ∃ (id : Nat) (n : WgmmaN) (record : WgmmaIssueRecord n),
        (w.graph e).wgmmaIssue? id=some (point i,⟨n,record⟩) := by
    apply source_wgmma_point_has_graph_issue p profile initial e w thread
    rw [source.wgmma]
    exact List.mem_map.mpr ⟨iteration i,member i,rfl⟩
  choose id n record found using actual
  have ordered:=source_thread_clocks_ordered p profile initial a b pre e admitted complete
    thread source.log (source.cta false)
  have lower (i : Fin p.slices.toNat) : 3≤(iteration i).2 := by
    have control:=SourceMapControlIteration.to_source_control p initial profile thread
      (e.execution.oracle thread) p.slices (producerFlag p thread) (iteration i) (source.actual _ (member i))
    obtain ⟨start,entry,snapshot,pc,running,cta⟩:=control
    have relation:=snapshot.wgmma_cta_clock
    omega
  have clocks : StrictMono (fun i=>(point i).instruction) := by
    intro first last before
    have strict:=ordered.rel_getElem_of_lt (index first).isLt (index last).isLt before
    change (iteration first).2 < (iteration last).2 at strict
    change (iteration first).2-3 < (iteration last).2-3
    have firstLower:=lower first
    have lastLower:=lower last
    omega
  have covers : ∀ actualId actualPoint m (actualRecord : WgmmaIssueRecord m),
      (w.graph e).wgmmaIssue? actualId=some (actualPoint,⟨m,actualRecord⟩) →
      actualPoint.thread=(geometry p).threadId thread → ∃ i,id i=actualId := by
    intro actualId actualPoint m actualRecord actualFound owner
    have projected:=graph_wgmma_point_in_given_source_thread p profile initial a b pre e w complete
      thread actualId actualPoint m actualRecord actualFound owner
    rw [source.wgmma] at projected
    obtain ⟨entry,inLog,pointEq⟩:=List.mem_map.mp projected
    obtain ⟨j,atIndex⟩:=List.mem_iff_getElem?.mp inLog
    obtain ⟨bound,entryEq⟩:=List.getElem?_eq_some_iff.mp atIndex
    let i : Fin p.slices.toNat:=⟨j,by omega⟩
    have iterationEq : iteration i=entry := by exact entryEq
    have actualPointEq : point i=actualPoint := by
      change sourceComputePoint p thread ((iteration i).1,(iteration i).2-3)=actualPoint
      rw [iterationEq]
      exact pointEq
    have chosenPoint:=(w.graph e).program_point_of_event (id i) _ (point i)
      ((w.graph e).event_of_wgmma_issue (id i) (point i) (n i) (record i) (found i)) rfl
    have actualPointFound:=(w.graph e).program_point_of_event actualId _ actualPoint
      ((w.graph e).event_of_wgmma_issue actualId actualPoint m actualRecord actualFound) rfl
    rw [actualPointEq] at chosenPoint
    exact ⟨i,programPoints (id i) actualId actualPoint chosenPoint actualPointFound⟩
  let sequence : ExecutionGraph.WgmmaSourceSequence (w.graph e)
      ((geometry p).threadId thread) p.slices.toNat:=
    ⟨id,point,(fun i=>⟨n i,record i⟩),found,(fun _=>rfl),clocks,covers⟩
  refine ⟨sequence,?_⟩
  intro i
  exact ⟨(iteration i).1,(iteration i).2,member i,
    source.trace.from_zero_counter_at (index i).val (index i).isLt,rfl⟩

theorem source_thread_wgmma_sequence
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (source : SourceThreadInventory p profile initial e thread) :
    ∃ sequence : ExecutionGraph.WgmmaSourceSequence (w.graph e)
      ((geometry p).threadId thread) p.slices.toNat,
      ∀ i,∃ counter clock,(counter,clock)∈source.log ∧ counter.toNat=i.val ∧
        sequence.point i=sourceComputePoint p thread (counter,clock-3) := by
  exact source_thread_wgmma_sequence_of_program_points p profile initial a b pre e w
    constraints.programPoints admitted complete thread source

#print axioms source_thread_wgmma_sequence

/-- Dynamic WGMMA clocks uniquely select an iteration in one actual trace. -/
theorem source_thread_counter_unique_of_issue_clock
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (source : SourceThreadInventory p profile initial e thread)
    (first last : BitVec 32) (firstClock lastClock : Nat)
    (firstMember : (first,firstClock)∈source.log) (lastMember : (last,lastClock)∈source.log)
    (clock : firstClock-3=lastClock-3) : first=last := by
  have lower (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log) : 3≤clock := by
    have control:=SourceMapControlIteration.to_source_control p initial profile thread
      (e.execution.oracle thread) p.slices (producerFlag p thread) (counter,clock) (source.actual _ member)
    obtain ⟨start,entry,snapshot,pc,running,cta⟩:=control
    have relation:=snapshot.wgmma_cta_clock
    dsimp only [Prod.fst,Prod.snd] at cta
    omega
  have firstLower:=lower first firstClock firstMember
  have lastLower:=lower last lastClock lastMember
  have clocksEqual : firstClock=lastClock := by omega
  have ordered:=source_thread_clocks_ordered p profile initial a b pre e admitted complete
    thread source.log (source.cta false)
  have unique : (source.log.map Prod.snd).Nodup:=
    List.pairwise_map.mpr (ordered.imp (fun h=>Nat.ne_of_lt h))
  exact congrArg Prod.fst (List.inj_on_of_nodup_map unique firstMember lastMember clocksEqual)

/-- Actual equal-generation participants have equal source loop counters.
No constraint is added to Consistent to obtain this application fact. -/
theorem source_wgmma_same_generation_same_counter
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (firstThread lastThread : ThreadCoord (geometry p))
    (firstSource : SourceThreadInventory p profile initial e firstThread)
    (lastSource : SourceThreadInventory p profile initial e lastThread)
    (first last : BitVec 32) (firstClock lastClock : Nat)
    (firstMember : (first,firstClock)∈firstSource.log)
    (lastMember : (last,lastClock)∈lastSource.log)
    (firstId lastId : Nat) (firstPoint lastPoint : ProgramPoint)
    (n m : WgmmaN) (firstRecord : WgmmaIssueRecord n) (lastRecord : WgmmaIssueRecord m)
    (firstFound : (w.graph e).wgmmaIssue? firstId=some (firstPoint,⟨n,firstRecord⟩))
    (lastFound : (w.graph e).wgmmaIssue? lastId=some (lastPoint,⟨m,lastRecord⟩))
    (firstPointEq : firstPoint=sourceComputePoint p firstThread (first,firstClock-3))
    (lastPointEq : lastPoint=sourceComputePoint p lastThread (last,lastClock-3))
    (same : sameWarpgroup firstPoint.thread lastPoint.thread)
    (generation : w.wgmma.generation firstId=w.wgmma.generation lastId) : first=last := by
  obtain ⟨firstSequence,firstMeta⟩:=source_thread_wgmma_sequence p profile initial a b pre e w
    constraints admitted complete firstThread firstSource
  obtain ⟨lastSequence,lastMeta⟩:=source_thread_wgmma_sequence p profile initial a b pre e w
    constraints admitted complete lastThread lastSource
  have firstOwner : firstPoint.thread=(geometry p).threadId firstThread := by rw [firstPointEq];rfl
  have lastOwner : lastPoint.thread=(geometry p).threadId lastThread := by rw [lastPointEq];rfl
  obtain ⟨i,firstIdEq⟩:=firstSequence.covers firstId firstPoint n firstRecord firstFound firstOwner
  obtain ⟨j,lastIdEq⟩:=lastSequence.covers lastId lastPoint m lastRecord lastFound lastOwner
  have sameThread : sameWarpgroup ((geometry p).threadId firstThread) ((geometry p).threadId lastThread) := by
    rw [←firstOwner,←lastOwner]
    exact same
  have sameGeneration : w.wgmma.generation (firstSequence.id i)=w.wgmma.generation (lastSequence.id j) := by
    rw [firstIdEq,lastIdEq]
    exact generation
  have indexEq:=ExecutionGraph.WgmmaSourceSequence.same_generation_same_index
    constraints.wgmma.groups firstSequence lastSequence sameThread i j sameGeneration
  obtain ⟨firstCounter,firstCTA,inFirst,firstRank,firstMetaPoint⟩:=firstMeta i
  obtain ⟨lastCounter,lastCTA,inLast,lastRank,lastMetaPoint⟩:=lastMeta j
  have firstSequenceFound:=firstSequence.found i
  have lastSequenceFound:=lastSequence.found j
  rw [firstIdEq] at firstSequenceFound
  rw [lastIdEq] at lastSequenceFound
  have firstEqual:=congrArg Prod.fst (Option.some.inj (firstSequenceFound.symm.trans firstFound))
  have lastEqual:=congrArg Prod.fst (Option.some.inj (lastSequenceFound.symm.trans lastFound))
  dsimp only [Prod.fst] at firstEqual lastEqual
  rw [firstMetaPoint,firstPointEq] at firstEqual
  rw [lastMetaPoint,lastPointEq] at lastEqual
  have firstClockEq:=congrArg ProgramPoint.instruction firstEqual
  have lastClockEq:=congrArg ProgramPoint.instruction lastEqual
  have firstCounterEq:=source_thread_counter_unique_of_issue_clock p profile initial a b pre e
    admitted complete firstThread firstSource firstCounter first firstCTA firstClock inFirst firstMember firstClockEq
  have lastCounterEq:=source_thread_counter_unique_of_issue_clock p profile initial a b pre e
    admitted complete lastThread lastSource lastCounter last lastCTA lastClock inLast lastMember lastClockEq
  apply BitVec.eq_of_toNat_eq
  rw [←firstCounterEq,←lastCounterEq,firstRank,lastRank,indexEq]

#print axioms source_thread_counter_unique_of_issue_clock
#print axioms source_wgmma_same_generation_same_counter

end HopperMatmulParam
