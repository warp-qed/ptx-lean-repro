import Kernels.HopperMatmulParam.RawExecutionProof
import Common.Proof.Execution.Collectives.TmaProgramEventRules
import Common.Proof.Execution.Collectives.WgmmaInputShapeRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Project actual full-CTA arrival or return events. A return is represented
by its source invocation's base point; its actual slot1/phase1 metadata is
retained in the original event and checked by PairedBarrierReturns. -/
def sourceCta? (returning : Bool) (event : Event SymbolicByte) :
    Option (ProgramPoint×BarrierUse) :=
  match event.origin,event.kind with
  | .program point,.barrierArrive use=>if returning then none else some (point,use)
  | .program point,.barrierReturn use=>if returning then
      some (⟨point.thread,point.instruction,0,0⟩,use) else none
  | _,_=>none

def sourceCtaPoints (returning : Bool) (events : List (Event SymbolicByte)) :
    List (ProgramPoint×BarrierUse) := events.filterMap (sourceCta? returning)

def sourceCtaPoint (p : Params) (thread : ThreadCoord (geometry p))
    (instruction : Nat) : ProgramPoint×BarrierUse :=
  (⟨(geometry p).threadId thread,instruction,0,0⟩,⟨0,none,true⟩)

theorem source_cta_points_append (returning : Bool) (first last : List (Event SymbolicByte)) :
    sourceCtaPoints returning (first++last)=sourceCtaPoints returning first++sourceCtaPoints returning last := by
  exact List.filterMap_append

theorem source_cta_none_of_no_program (returning : Bool) (event : Event SymbolicByte)
    (noProgram : event.programPoint=none) : sourceCta? returning event=none := by
  cases event with
  | mk origin kind=>
    cases origin <;> simp_all [sourceCta?,Event.programPoint,EventOrigin.programPoint]

theorem source_cta_points_empty_of_no_program (returning : Bool) (events : List (Event SymbolicByte))
    (noProgram : ∀ event∈events,event.programPoint=none) : sourceCtaPoints returning events=[] := by
  induction events with
  | nil=>rfl
  | cons event rest ih=>
    have head:=source_cta_none_of_no_program returning event (noProgram event (by simp))
    have tail:=ih (fun e member=>noProgram e (by simp [member]))
    simpa [sourceCtaPoints,head] using tail

theorem source_cta_points_after_tma (returning : Bool) (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (spec : Tma2DInstruction) (state next : MachineState)
    (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    sourceCtaPoints returning next.events=sourceCtaPoints returning state.events := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,
    mapRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_event_provenance state next (geometry p) thread (memory p initial) O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec map descriptor descriptorRead
  have empty:=source_cta_points_empty_of_no_program returning effects
    (MachineState.tma2DElements_no_program state (geometry p) thread (memory p initial) O spec map
      x y destination query effects data)
  rw [events,source_cta_points_append]
  simp only [tma2DEvents,source_cta_points_append,empty]
  simp [sourceCtaPoints,descriptorEq,sourceCta?]

theorem source_cta_points_after_multiply (returning : Bool) (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    sourceCtaPoints returning next.events=sourceCtaPoints returning state.events := by
  have emptyA:=source_cta_points_empty_of_no_program returning data.a.events
    (MachineState.readWgmmaA_form state (geometry p) thread (memory p initial) O multiplySpec
      data.a valid.aInputs).2
  have emptyB : sourceCtaPoints returning (data.bEvents state (geometry p) thread)=[] := by
    apply source_cta_points_empty_of_no_program
    intro event member
    obtain ⟨i,here,rfl⟩:=List.mem_map.mp member
    rfl
  rw [valid.nextState,data.emitted_events]
  simp only [source_cta_points_append,emptyA,emptyB,List.append_nil]
  simp [sourceCtaPoints,MachineState.WgmmaData.operation,MachineState.WgmmaData.issue,sourceCta?]

theorem source_cta_points_poll (returning : Bool) (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (state : MachineState) :
    sourceCtaPoints returning (pollResult p thread counter success state).events=
      sourceCtaPoints returning state.events := by
  cases success <;>
    simp [pollResult,waitResult,MachineState.advance,sourceCtaPoints,sourceCta?]

theorem WaitTrace.source_cta_points {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) (returning : Bool) :
    sourceCtaPoints returning final.events=sourceCtaPoints returning entry.events := by
  induction trace with
  | success state answer=>exact source_cta_points_poll returning p thread counter true state
  | retry state count final answer tail ih=>
    exact ih.trans (source_cta_points_poll returning p thread counter false state)

theorem source_cta_points_computed_controls (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (issued : MachineState) :
    sourceCtaPoints returning (computedState p thread issued).events=
      sourceCtaPoints returning issued.events++[sourceCtaPoint p thread (issued.instruction+2)] := by
  cases returning <;>
    simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,MachineState.emitKinds,
      MachineState.advance,sourceCtaPoints,List.filterMap_append,sourceCta?,sourceCtaPoint,Nat.add_assoc] <;> rfl

theorem ComputeSnapshot.source_cta_points {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (returning : Bool) :
    sourceCtaPoints returning snapshot.final.events=sourceCtaPoints returning entry.events++
      [sourceCtaPoint p thread (snapshot.issued.instruction+2)] := by
  have stageEvents:=(stage_frame counter entry 8 (by decide)).2.2.2.2
  have inputEvents:=(descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2
  change sourceCtaPoints returning (computedState p thread snapshot.issued).events=_
  rw [source_cta_points_computed_controls,
    source_cta_points_after_multiply returning p initial thread O _ _ snapshot.data snapshot.valid,
    inputEvents,snapshot.trace.source_cta_points returning,stageEvents]

#print axioms source_cta_points_append
#print axioms source_cta_none_of_no_program
#print axioms source_cta_points_empty_of_no_program
#print axioms source_cta_points_after_tma
#print axioms source_cta_points_after_multiply
#print axioms source_cta_points_poll
#print axioms WaitTrace.source_cta_points
#print axioms source_cta_points_computed_controls
#print axioms ComputeSnapshot.source_cta_points
end HopperMatmulParam
