import Kernels.HopperMatmulParam.RawExecutionProof
import Common.Proof.Execution.Collectives.TmaProgramEventRules
import Common.Proof.Execution.Collectives.WgmmaInputShapeRules

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Actual WGMMA program points, retaining source order while forgetting
numerical result data. Async identities and operand reads are distinct kinds. -/
def sourceWgmmaPoint? (event : Event SymbolicByte) : Option ProgramPoint :=
  match event.origin,event.kind with
  | .program point,.wgmmaIssue ..=>some point
  | _,_=>none

def sourceWgmmaPoints (events : List (Event SymbolicByte)) : List ProgramPoint :=
  events.filterMap sourceWgmmaPoint?

theorem source_wgmma_points_append (first last : List (Event SymbolicByte)) :
    sourceWgmmaPoints (first++last)=sourceWgmmaPoints first++sourceWgmmaPoints last := by
  exact List.filterMap_append

theorem source_wgmma_point_none_of_no_program (event : Event SymbolicByte)
    (noProgram : event.programPoint=none) : sourceWgmmaPoint? event=none := by
  cases event with
  | mk origin kind=>
    cases origin <;> simp_all [sourceWgmmaPoint?,Event.programPoint,EventOrigin.programPoint]

theorem source_wgmma_points_empty_of_no_program (events : List (Event SymbolicByte))
    (noProgram : ∀ event∈events,event.programPoint=none) : sourceWgmmaPoints events=[] := by
  induction events with
  | nil=>rfl
  | cons event rest ih=>
    have head:=source_wgmma_point_none_of_no_program event (noProgram event (by simp))
    have tail:=ih (fun e member=>noProgram e (by simp [member]))
    simpa [sourceWgmmaPoints,head] using tail

theorem source_wgmma_points_after_tma (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (spec : Tma2DInstruction) (state next : MachineState)
    (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    sourceWgmmaPoints next.events=sourceWgmmaPoints state.events := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,
    mapRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_event_provenance state next (geometry p) thread (memory p initial) O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec map descriptor descriptorRead
  have empty:=source_wgmma_points_empty_of_no_program effects
    (MachineState.tma2DElements_no_program state (geometry p) thread (memory p initial) O spec map
      x y destination query effects data)
  rw [events,source_wgmma_points_append]
  simp only [tma2DEvents,source_wgmma_points_append,empty]
  simp [sourceWgmmaPoints,descriptorEq,sourceWgmmaPoint?]

theorem source_wgmma_points_after_multiply (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    sourceWgmmaPoints next.events=sourceWgmmaPoints state.events++
      [⟨(geometry p).threadId thread,state.instruction,0,0⟩] := by
  have emptyA:=source_wgmma_points_empty_of_no_program data.a.events
    (MachineState.readWgmmaA_form state (geometry p) thread (memory p initial) O multiplySpec
      data.a valid.aInputs).2
  have emptyB : sourceWgmmaPoints (data.bEvents state (geometry p) thread)=[] := by
    apply source_wgmma_points_empty_of_no_program
    intro event member
    obtain ⟨i,here,rfl⟩:=List.mem_map.mp member
    rfl
  rw [valid.nextState,data.emitted_events]
  simp only [source_wgmma_points_append,emptyA,emptyB,List.append_nil]
  simp [sourceWgmmaPoints,MachineState.WgmmaData.operation,MachineState.WgmmaData.issue,sourceWgmmaPoint?]

theorem source_wgmma_points_poll (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (state : MachineState) :
    sourceWgmmaPoints (pollResult p thread counter success state).events=
      sourceWgmmaPoints state.events := by
  cases success <;>
    simp [pollResult,waitResult,MachineState.advance,sourceWgmmaPoints,sourceWgmmaPoint?]

theorem WaitTrace.source_wgmma_points {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    sourceWgmmaPoints final.events=sourceWgmmaPoints entry.events := by
  induction trace with
  | success state answer=>exact source_wgmma_points_poll p thread counter true state
  | retry state count final answer tail ih=>
    exact ih.trans (source_wgmma_points_poll p thread counter false state)

theorem source_wgmma_points_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) :
    sourceWgmmaPoints (computedState p thread issued).events=sourceWgmmaPoints issued.events := by
  simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
    MachineState.emitKinds,MachineState.advance,sourceWgmmaPoints,List.filterMap_append,sourceWgmmaPoint?]

theorem ComputeSnapshot.source_wgmma_points {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) :
    sourceWgmmaPoints snapshot.final.events=sourceWgmmaPoints entry.events++
      [⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩] := by
  have stageEvents:=(stage_frame counter entry 8 (by decide)).2.2.2.2
  have inputEvents:=(descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2
  change sourceWgmmaPoints (computedState p thread snapshot.issued).events=_
  rw [source_wgmma_points_computed_controls,source_wgmma_points_after_multiply p initial thread O _ _ snapshot.data snapshot.valid,
    inputEvents,snapshot.trace.source_wgmma_points,stageEvents]

#print axioms source_wgmma_points_append
#print axioms source_wgmma_point_none_of_no_program
#print axioms source_wgmma_points_empty_of_no_program
#print axioms source_wgmma_points_after_tma
#print axioms source_wgmma_points_after_multiply
#print axioms source_wgmma_points_poll
#print axioms WaitTrace.source_wgmma_points
#print axioms source_wgmma_points_computed_controls
#print axioms ComputeSnapshot.source_wgmma_points
end HopperMatmulParam
