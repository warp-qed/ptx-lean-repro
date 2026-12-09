import Kernels.HopperMatmulParam.RawExecutionProof
import Common.Proof.Execution.Collectives.TmaProgramEventRules
import Common.Proof.Execution.Collectives.WgmmaInputShapeRules

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Proof projection of real program-agent arrive events. Async complete-tx,
waits, WGMMA and ordinary memory events are excluded by their constructors,
not by a guessed instruction index. Retain the actual point and full record. -/
def sourceArrival? (event : Event SymbolicByte) : Option (ProgramPoint×MBarrierRecord) :=
  match event.origin,event.kind with
  | .program point,.mbarrier record=>
      match record.operation with
      | .update (.arrive ..) _=>some (point,record)
      | _=>none
  | _,_=>none

def sourceArrivals (events : List (Event SymbolicByte)) :
    List (ProgramPoint×MBarrierRecord) := events.filterMap sourceArrival?

theorem source_arrivals_append (first last : List (Event SymbolicByte)) :
    sourceArrivals (first++last)=sourceArrivals first++sourceArrivals last := by
  exact List.filterMap_append

theorem source_arrival_none_of_no_program (event : Event SymbolicByte)
    (noProgram : event.programPoint=none) : sourceArrival? event=none := by
  cases event with
  | mk origin kind=>
    cases origin <;> simp_all [sourceArrival?,Event.programPoint,EventOrigin.programPoint]

theorem source_arrivals_empty_of_no_program (events : List (Event SymbolicByte))
    (noProgram : ∀ event∈events,event.programPoint=none) : sourceArrivals events=[] := by
  induction events with
  | nil=>rfl
  | cons event rest ih=>
    have head:=source_arrival_none_of_no_program event (noProgram event (by simp))
    have tail:=ih (fun e member=>noProgram e (by simp [member]))
    simpa [sourceArrivals,head] using tail

/-- A TMA instruction preserves the complete ordered list of program arrivals.
Membership preservation alone would not suffice for later rank/count proofs. -/
theorem source_arrivals_after_tma (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (spec : Tma2DInstruction) (state next : MachineState)
    (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    sourceArrivals next.events=sourceArrivals state.events := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,
    mapRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_event_provenance state next (geometry p) thread (memory p initial) O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec map descriptor descriptorRead
  have empty:=source_arrivals_empty_of_no_program effects
    (MachineState.tma2DElements_no_program state (geometry p) thread (memory p initial) O spec map
      x y destination query effects data)
  rw [events,source_arrivals_append]
  simp only [tma2DEvents,source_arrivals_append,empty]
  simp [sourceArrivals,descriptorEq,sourceArrival?]

theorem source_arrivals_after_multiply (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    sourceArrivals next.events=sourceArrivals state.events := by
  have emptyA:=source_arrivals_empty_of_no_program data.a.events
    (MachineState.readWgmmaA_form state (geometry p) thread (memory p initial) O multiplySpec
      data.a valid.aInputs).2
  have emptyB : sourceArrivals (data.bEvents state (geometry p) thread)=[] := by
    apply source_arrivals_empty_of_no_program
    intro event member
    obtain ⟨i,here,rfl⟩:=List.mem_map.mp member
    rfl
  rw [valid.nextState,data.emitted_events]
  simp only [source_arrivals_append,emptyA,emptyB,List.append_nil]
  simp [sourceArrivals,MachineState.WgmmaData.operation,MachineState.WgmmaData.issue,sourceArrival?]

theorem source_arrivals_poll (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (state : MachineState) :
    sourceArrivals (pollResult p thread counter success state).events=
      sourceArrivals state.events := by
  cases success <;>
    simp [pollResult,waitResult,MachineState.advance,source_arrivals_append,
      sourceArrivals,sourceArrival?]

theorem WaitTrace.source_arrivals {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    sourceArrivals final.events=sourceArrivals entry.events := by
  induction trace with
  | success state answer=>exact source_arrivals_poll p thread counter true state
  | retry state count final answer tail ih=>
    exact ih.trans (source_arrivals_poll p thread counter false state)

theorem source_arrivals_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) :
    sourceArrivals (computedState p thread issued).events=sourceArrivals issued.events := by
  simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
    MachineState.emitKinds,MachineState.advance,sourceArrivals,List.filterMap_append,
    sourceArrival?]

theorem ComputeSnapshot.source_arrivals {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) :
    sourceArrivals snapshot.final.events=sourceArrivals entry.events := by
  have stageEvents:=(stage_frame counter entry 8 (by decide)).2.2.2.2
  have inputEvents:=(descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2
  calc
    sourceArrivals snapshot.final.events=sourceArrivals snapshot.issued.events :=
      source_arrivals_computed_controls p thread snapshot.issued
    _=sourceArrivals (descriptorPrefix counter snapshot.waited 5).events :=
      source_arrivals_after_multiply p initial thread O _ _ snapshot.data snapshot.valid
    _=sourceArrivals snapshot.waited.events := congrArg sourceArrivals inputEvents
    _=sourceArrivals (stagePrefix counter entry 8).events := snapshot.trace.source_arrivals
    _=sourceArrivals entry.events := congrArg sourceArrivals stageEvents

#print axioms source_arrivals_append
#print axioms source_arrival_none_of_no_program
#print axioms source_arrivals_empty_of_no_program
#print axioms source_arrivals_after_tma
#print axioms source_arrivals_after_multiply
#print axioms source_arrivals_poll
#print axioms WaitTrace.source_arrivals
#print axioms source_arrivals_computed_controls
#print axioms ComputeSnapshot.source_arrivals
end HopperMatmulParam
