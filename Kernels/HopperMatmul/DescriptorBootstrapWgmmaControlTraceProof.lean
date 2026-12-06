import Kernels.HopperMatmul.WgmmaControlProjectionLoopProof
import Kernels.HopperMatmul.DescriptorBootstrapWgmmaGroupRulesProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- The five actual collective invocations of each existing source thread.
These are phase0 controls, not their phase1 async notifications. -/
def diagnosticControlClock (thread : ThreadCoord (geometry params)) (site : Fin 5) : Nat:=
  prefillSteps params thread+(if site.val=0 then 6 else if site.val=1 then 23
    else if site.val=2 then 24 else if site.val=3 then 48 else 49)

def diagnosticControlPoint (thread : ThreadCoord (geometry params)) (site : Fin 5) : ProgramPoint:=
  ⟨(geometry params).threadId thread,diagnosticControlClock thread site,0,0⟩

def diagnosticControlRecord (site : Fin 5) : WgmmaControlRecord:=
  if site.val=0 then ⟨23,.fence⟩ else if site.val=1 ∨ site.val=3 then ⟨40,.commit⟩ else ⟨41,.wait 0⟩

def diagnosticControlEvent (thread : ThreadCoord (geometry params)) (site : Fin 5) : Event SymbolicByte:=
  ⟨.program (diagnosticControlPoint thread site),.wgmmaControl (diagnosticControlRecord site)⟩

def diagnosticThreadControlEvents (thread : ThreadCoord (geometry params)) : List (Event SymbolicByte):=
  [diagnosticControlEvent thread 0,diagnosticControlEvent thread 1,diagnosticControlEvent thread 2,
   diagnosticControlEvent thread 3,diagnosticControlEvent thread 4]

theorem ThreadExecutionEvidence.entry_wgmma_control_projection {profile : MachineProfile}
    {thread : ThreadCoord (geometry params)} {O : Oracle} {steps : Nat}
    (trace : ThreadExecutionEvidence profile thread O steps) :
    wgmmaControlEvents trace.entry.events=[diagnosticControlEvent thread 0]:=by
  have complete : (runState params profile thread O steps).status=.exited:=by rw [trace.completedRun];rfl
  obtain ⟨entry,_⟩:=complete_entry params profile thread O steps complete
  have sameEntry : entry.ready=trace.entry:=entry.readyRun.symm.trans trace.entryRun
  have projection:=entry.wgmma_control_projection steps complete
  rw [sameEntry] at projection
  have readyClock:=MachineState.run_instruction_of_running program (geometry params) thread profile (memory params) O
    source_admitted (prefillSteps params thread+6) (by
      change (runState params profile thread O (prefillSteps params thread+6)).status=.running
      rw [entry.readyRun]
      exact entry.readyRunning)
  change (runState params profile thread O (prefillSteps params thread+6)).instruction=_ at readyClock
  rw [entry.readyRun] at readyClock
  change (loopInitPrefix entry.prefill 5).instruction+1=prefillSteps params thread+6+1 at readyClock
  have clock : (loopInitPrefix entry.prefill 5).instruction=prefillSteps params thread+6:=by omega
  have readyPC:=entry.readyPC
  change (loopInitPrefix entry.prefill 5).pc+1=24 at readyPC
  have pc : (loopInitPrefix entry.prefill 5).pc=23:=by omega
  have equal : initializationFenceEvent params thread entry.prefill=diagnosticControlEvent thread 0:=by
    simp [initializationFenceEvent,initializationFencePoint,diagnosticControlEvent,diagnosticControlPoint,
      diagnosticControlClock,diagnosticControlRecord,clock,pc]
  simpa only [equal] using projection

theorem compute_actual_issued_pc {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState} (snapshot : ComputeSnapshot p thread O counter entry)
    (pc : entry.pc=24) : snapshot.issued.pc=40:=by
  have frame:=(multiply_data_frame p thread (descriptorPrefix counter snapshot.waited 5) snapshot.data).1
  rw [←snapshot.valid.nextState] at frame
  rw [(snapshot.input_control pc).1] at frame
  exact frame

theorem ThreadExecutionEvidence.compute_wgmma_control_events {profile : MachineProfile}
    {thread : ThreadCoord (geometry params)} {O : Oracle} {steps : Nat}
    (trace : ThreadExecutionEvidence profile thread O steps) :
    computeWgmmaControlEvents params thread trace.first.computed.issued=
      [diagnosticControlEvent thread 1,diagnosticControlEvent thread 2] ∧
    computeWgmmaControlEvents params thread trace.second.computed.issued=
      [diagnosticControlEvent thread 3,diagnosticControlEvent thread 4]:=by
  have pc0:=compute_actual_issued_pc trace.first.computed trace.entryPC
  have pc1:=compute_actual_issued_pc trace.second.computed trace.firstPC
  have clock0:=trace.first.computed.issued_instruction
  have clock1:=trace.second.computed.issued_instruction
  rw [trace.wgmma_clocks.1] at clock0
  rw [trace.wgmma_clocks.2] at clock1
  constructor <;>
    simp [computeWgmmaControlEvents,pc0,pc1,clock0,clock1,diagnosticControlEvent,diagnosticControlPoint,
      diagnosticControlClock,diagnosticControlRecord,diagnosticWgmmaClock,Nat.add_assoc]

/-- Exact full inventory, through both source iterations, output and ret.
TMA/refill/data events cannot fabricate additional collective controls. -/
theorem ThreadExecutionEvidence.wgmma_control_events {profile : MachineProfile}
    {thread : ThreadCoord (geometry params)} {O : Oracle} {steps : Nat}
    (trace : ThreadExecutionEvidence profile thread O steps) :
    wgmmaControlEvents (runState params profile thread O steps).events=diagnosticThreadControlEvents thread:=by
  have address:=(output_frame (threadWord params thread) params.c trace.second.final 9 (by decide)).2.2.2.2
  rw [trace.completedRun]
  change wgmmaControlEvents (exitState params thread trace.output.written).events=_
  rw [exit_wgmma_control_projection,trace.output.trace.wgmma_control_projection,address,
    trace.second.wgmma_control_projection,trace.first.wgmma_control_projection,trace.entry_wgmma_control_projection,
    trace.compute_wgmma_control_events.1,trace.compute_wgmma_control_events.2]
  rfl

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem investigation_thread_wgmma_control_events (thread : ThreadCoord (geometry params)) :
    wgmmaControlEvents (e.execution.finalState thread).events=diagnosticThreadControlEvents thread:=by
  obtain ⟨trace⟩:=investigation_thread_evidence_exists profile initial a b pre thread (answers thread) (two thread) (tail thread)
  rw [same]
  exact trace.wgmma_control_events
end Actual

#print axioms ThreadExecutionEvidence.entry_wgmma_control_projection
#print axioms compute_actual_issued_pc
#print axioms ThreadExecutionEvidence.compute_wgmma_control_events
#print axioms ThreadExecutionEvidence.wgmma_control_events
#print axioms investigation_thread_wgmma_control_events
end HopperMatmul.DescriptorBootstrap
