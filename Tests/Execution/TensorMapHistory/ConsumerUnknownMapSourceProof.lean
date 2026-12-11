import Tests.Execution.TensorMapHistory.ConsumerControlProof
import Common.Proof.Composition.TensorMapSourceProtocolRules
import Common.Proof.Execution.Trace.RunRules
import Common.Proof.Execution.Trace.RunEventRules
import Tests.Execution.TensorMapHistory.SourceProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open MachineState

/-- The descriptor event of this literal consumer, with its value left
arbitrary. The fixed host pointer is distinct from the mutable object. -/
def consumerDescriptorEvent (map : TensorMap2D) : Event SymbolicByte :=
  ⟨.asynchronous (thread 1) 6 1 0,
    .memory ⟨.gpuThread (thread 1),.load,⟨.weak,none,.tensormap⟩,
      some (descriptorAccess map),none⟩⟩

theorem consumer_descriptor_pointer :
    consumerArrived.memoryPointer (geometry 1) (coord 1) tmaSpec.tensorMap=.ok 256 := by
  rfl

/-- Invert ANY successful actual TMA invocation after the Oracle-independent
source prefix. The descriptor, data payloads, number of elements, completion
budget and Oracle are not fixed to the chosen nonvacuity witness.
This is an operational prerequisite for a later memory-law argument;
it neither assumes nor establishes descriptor freshness. -/
theorem consumer_unknown_map_source (oracle : Oracle) (next : MachineState)
    (success : consumerArrived.evalTma2D (geometry 1) (coord 1) (memory 1)
      oracle tmaSpec=.ok next) :
    ∃ map barrier effects query x y destination,
      MachineState.readTensorMap2D oracle 0=.ok map ∧
      consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1)
        oracle tmaSpec map x y destination 1=.ok (query,effects) ∧
      next.events=consumerArrived.events++tma2DEvents (thread 1) 6 barrier map
        (consumerDescriptorEvent map) effects ∧ next.query=query := by
  obtain ⟨raw,map,firstDataQuery,access,descriptor,barrier,effects,query,x,y,destination,
    pointer,input,made,space,read,shape,data,events,queries⟩:=
    MachineState.evalTma2D_source_provenance consumerArrived next
      (geometry 1) (coord 1) (memory 1) oracle tmaSpec success
  have rawValue : raw=256:=Except.ok.inj (pointer.symm.trans consumer_descriptor_pointer)
  subst raw
  have ordinary : MachineState.readTensorMap2D oracle 0=.ok map ∧ firstDataQuery=1 := by
    rcases input with ⟨address,payload,selected,fixed,same⟩ | ⟨selected,chosen,same⟩
    · change (Except.ok none : Except String (Option ByteAddress))=.ok (some address) at selected
      cases selected
    · exact ⟨chosen,same⟩
  obtain ⟨chosen,rfl⟩:=ordinary
  have actualAccess:=descriptor_access 1 true 64 (by decide) (by decide) map
  have equalAccess : access=descriptorAccess map:=Except.ok.inj (made.symm.trans actualAccess)
  subst access
  have descriptorShape : descriptor=consumerDescriptorEvent map:=shape
  refine ⟨map,barrier,effects,query,x,y,destination,chosen,data,?_,queries⟩
  have instruction : consumerArrived.instruction=6:=rfl
  simpa only [thread,instruction,descriptorShape] using events

/-- Validity comes from the actual common instruction guard, after identifying
its arbitrary Oracle descriptor. No validity/freshness condition is added
to the consumer program or any original Kernel Pre. -/
theorem consumer_unknown_map_checked (oracle : Oracle) (next : MachineState)
    (success : consumerArrived.evalTma2D (geometry 1) (coord 1) (memory 1)
      oracle tmaSpec=.ok next) (map : TensorMap2D)
    (chosen : MachineState.readTensorMap2D oracle 0=.ok map) :
    map.element.transportSupported=true ∧ map.valid := by
  obtain ⟨actual,x,y,firstDataQuery,⟨raw,pointer,input⟩,transport,valid,rest⟩:=
    MachineState.evalTma2D_checked_inputs consumerArrived next
      (geometry 1) (coord 1) (memory 1) oracle tmaSpec success
  have rawValue : raw=256:=Except.ok.inj (pointer.symm.trans consumer_descriptor_pointer)
  subst raw
  have ordinary:=MachineState.readTensorMapInput_ordinary_success (memory 1)
    ((geometry 1).threadId (coord 1)) oracle consumerArrived.query .generic 256
    actual firstDataQuery (by rfl) input
  have same : actual=map:=Except.ok.inj (ordinary.1.symm.trans chosen)
  subst actual
  exact ⟨transport,valid⟩

/-- Every completed finite run of the actual consumer,with arbitrary fuel
and Oracle,contains its real opaque descriptor read. Waiting may take any
finite number of iterations;the first-success witness is not assumed. -/
theorem completed_consumer_unknown_map (profile : MachineProfile) (oracle : Oracle)
    (steps : Nat)
    (exited : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle steps).status=.exited) :
    ∃ map,MachineState.readTensorMap2D oracle 0=.ok map ∧
      map.element.transportSupported=true ∧ map.valid ∧
      consumerDescriptorEvent map∈(MachineState.run consumerProgram (geometry 1)
        (coord 1) profile (memory 1) oracle steps).events := by
  have atFive:=consumer_run_before_tma profile oracle
  have running : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle 5).status=.running := by rw [atFive];rfl
  have bound:=MachineState.running_index_before_exit consumerProgram (geometry 1)
    (coord 1) profile (memory 1) oracle steps 5 exited running
  have fetched : consumerProgram[(MachineState.run consumerProgram (geometry 1)
      (coord 1) profile (memory 1) oracle 5).pc]?=some ⟨none,.tma2D tmaSpec⟩ := by
    rw [atFive];rfl
  obtain ⟨next,evaluated,atSix⟩:=MachineState.run_unconditional_opcode_success_of_exit
    consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle steps 5
      (.tma2D tmaSpec) exited bound running fetched
  rw [atFive] at evaluated
  change consumerArrived.evalTma2D (geometry 1) (coord 1) (memory 1) oracle tmaSpec=.ok next at evaluated
  obtain ⟨map,barrier,effects,query,x,y,destination,chosen,data,events,queries⟩:=
    consumer_unknown_map_source oracle next evaluated
  have checked:=consumer_unknown_map_checked oracle next evaluated map chosen
  refine ⟨map,chosen,checked.1,checked.2,?_⟩
  have present : consumerDescriptorEvent map∈(MachineState.run consumerProgram
      (geometry 1) (coord 1) profile (memory 1) oracle 6).events := by
    rw [atSix,events]
    apply List.mem_append_right
    simp [tma2DEvents]
  exact MachineState.run_event_mem_of_le consumerProgram (geometry 1) (coord 1)
    profile (memory 1) oracle consumer_instructions_admitted 6 steps (by omega)
    (consumerDescriptorEvent map) present

#print axioms completed_consumer_unknown_map
#print axioms consumer_unknown_map_checked
#print axioms consumer_descriptor_pointer
#print axioms consumer_unknown_map_source
end PTX.Model.Tests.TensorMapHistory
