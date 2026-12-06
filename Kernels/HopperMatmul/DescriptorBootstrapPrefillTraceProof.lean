import Kernels.HopperMatmul.DescriptorBootstrapMBarrierLifeProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Retains all four already existing producer transfers in one source trace.
This is source evidence for the original candidate, not a new execution
candidate, descriptor assumption or consistency predicate. -/
structure AlternativePrefillTrace (profile : MachineProfile) (thread : ThreadCoord (geometry params)) (tail : Oracle) where
  a0 : MachineState
  b0 : MachineState
  a1 : MachineState
  final : MachineState
  dataA0 : TmaTransfer params thread (alternativePrefillOracle tail) (initialTmaSpec 0 0)
    (expectResult params thread 0 (Witness.prefillStart params thread)) a0
  dataB0 : TmaTransfer params thread (alternativePrefillOracle tail) (initialTmaSpec 0 1) a0 b0
  dataA1 : TmaTransfer params thread (alternativePrefillOracle tail) (initialTmaSpec 1 0)
    (expectResult params thread 1 b0) a1
  dataB1 : TmaTransfer params thread (alternativePrefillOracle tail) (initialTmaSpec 1 1) a1 final
  finalRun : runState params profile thread (alternativePrefillOracle tail) 18=final
  queryA0 : (expectResult params thread 0 (Witness.prefillStart params thread)).query=alternativeMapQuery 0 0
  queryB0 : a0.query=alternativeMapQuery 0 1
  queryA1 : (expectResult params thread 1 b0).query=alternativeMapQuery 1 0
  queryB1 : a1.query=alternativeMapQuery 1 1
  clockA0 : (expectResult params thread 0 (Witness.prefillStart params thread)).instruction=14
  clockB0 : a0.instruction=15
  clockA1 : (expectResult params thread 1 b0).instruction=17
  clockB1 : a1.instruction=18

theorem alternative_prefill_trace_exists
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (producer : producerFlag params thread=true) (tail : Oracle) :
    Nonempty (AlternativePrefillTrace profile thread tail):=by
  let entry:=Witness.prefillStart params thread
  have frame:=Witness.prefill_dispatch_frame params thread
  have maps : ∀ role : Fin 2,entry.registers (20+role.val)=some (.bits 64 (params.pointer (tensorMapBuffer role))):=by
    intro role
    fin_cases role
    · exact frame.2.2.2.2.1
    · exact frame.2.2.2.2.2.1
  have q0 : (expectResult params thread 0 entry).query=alternativeMapQuery 0 0:=frame.2.2.1
  obtain ⟨a0,dataA0,qA0⟩:=alternative_prefill_transfer_exists initial a b pre thread
    (expectResult params thread 0 entry) tail 0 0 (maps 0) q0
  have a0Registers : a0.registers=entry.registers:=dataA0.registers
  have qB0 : a0.query=alternativeMapQuery 0 1:=by simpa [alternativeMapQuery,elementCount] using qA0
  obtain ⟨b0,dataB0,qB0Next⟩:=alternative_prefill_transfer_exists initial a b pre thread a0 tail 0 1
    ((congrFun a0Registers 21).trans (maps 1)) qB0
  have b0Registers : b0.registers=entry.registers:=dataB0.registers.trans a0Registers
  have qA1 : (expectResult params thread 1 b0).query=alternativeMapQuery 1 0:=by
    simpa only [expectResult,MachineState.advance] using
      (show b0.query=alternativeMapQuery 1 0 from by simpa [alternativeMapQuery,elementCount] using qB0Next)
  obtain ⟨a1,dataA1,qA1Next⟩:=alternative_prefill_transfer_exists initial a b pre thread
    (expectResult params thread 1 b0) tail 1 0 ((congrFun b0Registers 20).trans (maps 0)) qA1
  have a1Registers : a1.registers=entry.registers:=dataA1.registers.trans b0Registers
  have qB1 : a1.query=alternativeMapQuery 1 1:=by simpa [alternativeMapQuery,elementCount] using qA1Next
  obtain ⟨final,dataB1,lastQuery⟩:=alternative_prefill_transfer_exists initial a b pre thread a1 tail 1 1
    ((congrFun a1Registers 21).trans (maps 1)) qB1
  have actual:=Witness.producer_prefill_forward params profile thread (alternativePrefillOracle tail) producer
    a0 b0 a1 final dataA0 dataB0 dataA1 dataB1
  have entryClock : entry.instruction=13:=by
    simpa only [firstBarrierSteps,producer,reduceIte] using frame.2.2.2.1
  have firstClock : (expectResult params thread 0 entry).instruction=14:=by
    change entry.instruction+1=14;omega
  have a0Clock : a0.instruction=15:=by rw [dataA0.instruction,firstClock]
  have b0Clock : b0.instruction=16:=by rw [dataB0.instruction,a0Clock]
  have secondClock : (expectResult params thread 1 b0).instruction=17:=by
    change b0.instruction+1=17;omega
  have a1Clock : a1.instruction=18:=by rw [dataA1.instruction,secondClock]
  exact ⟨⟨a0,b0,a1,final,dataA0,dataB0,dataA1,dataB1,actual.1,
    q0,qB0,qA1,qB1,firstClock,a0Clock,secondClock,a1Clock⟩⟩

def AlternativePrefillTrace.source {profile : MachineProfile} {thread : ThreadCoord (geometry params)} {tail : Oracle}
    (trace : AlternativePrefillTrace profile thread tail) (stage role : Fin 2) : MachineState:=
  if stage.val=0 then if role.val=0 then expectResult params thread 0 (Witness.prefillStart params thread) else trace.a0
  else if role.val=0 then expectResult params thread 1 trace.b0 else trace.a1

def AlternativePrefillTrace.next {profile : MachineProfile} {thread : ThreadCoord (geometry params)} {tail : Oracle}
    (trace : AlternativePrefillTrace profile thread tail) (stage role : Fin 2) : MachineState:=
  if stage.val=0 then if role.val=0 then trace.a0 else trace.b0
  else if role.val=0 then trace.a1 else trace.final

theorem AlternativePrefillTrace.transfer {profile : MachineProfile} {thread : ThreadCoord (geometry params)} {tail : Oracle}
    (trace : AlternativePrefillTrace profile thread tail) (stage role : Fin 2) :
    TmaTransfer params thread (alternativePrefillOracle tail) (initialTmaSpec stage role)
      (trace.source stage role) (trace.next stage role):=by
  fin_cases stage <;> fin_cases role
  · exact trace.dataA0
  · exact trace.dataB0
  · exact trace.dataA1
  · exact trace.dataB1

theorem AlternativePrefillTrace.source_query {profile : MachineProfile} {thread : ThreadCoord (geometry params)} {tail : Oracle}
    (trace : AlternativePrefillTrace profile thread tail) (stage role : Fin 2) :
    (trace.source stage role).query=alternativeMapQuery stage role:=by
  fin_cases stage <;> fin_cases role
  · exact trace.queryA0
  · exact trace.queryB0
  · exact trace.queryA1
  · exact trace.queryB1

theorem AlternativePrefillTrace.source_clock {profile : MachineProfile} {thread : ThreadCoord (geometry params)} {tail : Oracle}
    (trace : AlternativePrefillTrace profile thread tail) (stage role : Fin 2) :
    (trace.source stage role).instruction=14+3*stage.val+role.val:=by
  fin_cases stage <;> fin_cases role
  · exact trace.clockA0
  · exact trace.clockB0
  · exact trace.clockA1
  · exact trace.clockB1

theorem AlternativePrefillTrace.next_events_subset {profile : MachineProfile} {thread : ThreadCoord (geometry params)} {tail : Oracle}
    (trace : AlternativePrefillTrace profile thread tail) (stage role : Fin 2) :
    (trace.next stage role).events⊆trace.final.events:=by
  have b0InFinal : trace.b0.events⊆trace.final.events:=by
    intro event member
    exact trace.dataB1.events_subset (trace.dataA1.events_subset (List.mem_append_left _ member))
  fin_cases stage <;> fin_cases role
  · intro event member
    exact b0InFinal (trace.dataB0.events_subset member)
  · exact b0InFinal
  · exact trace.dataB1.events_subset
  · exact fun _ member=>member

#print axioms alternative_prefill_trace_exists
#print axioms AlternativePrefillTrace.transfer
#print axioms AlternativePrefillTrace.source_query
#print axioms AlternativePrefillTrace.source_clock
#print axioms AlternativePrefillTrace.next_events_subset
end HopperMatmul.DescriptorBootstrap
