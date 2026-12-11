import Tests.Execution.TensorMapHistory.ConsumerUnknownMapSourceProof
import Common.Proof.Execution.Collectives.TmaBarrierEventRules
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The actual implicit complete-tx targets the literal shared object;
the unknown map changes its byte count,not that object's address. -/
theorem consumer_tma_barrier_source (map : TensorMap2D) :
    consumerArrived.mbarrierAddress (geometry 1) (coord 1) (memory 1)
      ⟨tmaSpec.barrierSpace,tmaSpec.barrier,.release,.cluster,
        .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩=.ok barrierAddress := by
  have pointer : consumerArrived.memoryPointer (geometry 1) (coord 1) tmaSpec.barrier=.ok 128:=rfl
  unfold MachineState.mbarrierAddress
  rw [pointer]
  simp only [bind,Except.bind]
  have access : makeMemoryAccess (memory 1) ((geometry 1).threadId (coord 1))
      tmaSpec.barrierSpace 128 ⟨8,by decide,fun _=>.bits 0⟩ 8=.ok barrierAccess:=barrier_access
  rw [access]
  rfl

/-- Exact data/control provenance of ANY successful actual consumer TMA.
Coordinates,shared base and barrier are literal source operands. Map fields,
data values,element count and byte count remain unknown. This derives the
prefix used for later lifecycle and memory-law applicability arguments. -/
theorem consumer_unknown_map_data_source (oracle : Oracle) (next : MachineState)
    (success : consumerArrived.evalTma2D (geometry 1) (coord 1) (memory 1)
      oracle tmaSpec=.ok next) :
    ∃ map effects query,MachineState.readTensorMap2D oracle 0=.ok map ∧
      map.valid ∧ map.element.transportSupported=true ∧
      consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1)
        oracle tmaSpec map 0 0 0 1=.ok (query,effects) ∧
      next.events=consumerArrived.events++tma2DEvents (thread 1) 6 barrierAddress map
        (consumerDescriptorEvent map) effects ∧ next.query=query ∧
      next.pc=6 ∧ next.instruction=7 ∧ next.registers=consumerArrived.registers ∧
      next.status=.running := by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    ⟨raw,pointer,input⟩,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_inputs_and_data_provenance consumerArrived next
      (geometry 1) (coord 1) (memory 1) oracle tmaSpec success
  have rawValue : raw=256:=Except.ok.inj (pointer.symm.trans consumer_descriptor_pointer)
  subst raw
  have ordinary:=MachineState.readTensorMapInput_ordinary_success (memory 1)
    ((geometry 1).threadId (coord 1)) oracle consumerArrived.query .generic 256
    map firstDataQuery (by rfl) input
  obtain ⟨chosen,firstValue⟩:=ordinary
  change firstDataQuery=1 at firstValue
  subst firstDataQuery
  have xValue : x=0:=(Except.ok.inj xRead).symm
  have yValue : y=0:=(Except.ok.inj yRead).symm
  have destinationValue : destination=0:=(Except.ok.inj destinationRead).symm
  have barrierValue : barrier=barrierAddress:=
    Except.ok.inj (barrierRead.symm.trans (consumer_tma_barrier_source map))
  subst x;subst y;subst destination;subst barrier
  obtain ⟨descriptorRaw,access,descriptorPointer,made,space,shape⟩:=
    MachineState.tensorMapRead_source_provenance consumerArrived (geometry 1)
      (coord 1) (memory 1) tmaSpec map descriptor descriptorRead
  have descriptorRawValue : descriptorRaw=256:=
    Except.ok.inj (descriptorPointer.symm.trans consumer_descriptor_pointer)
  subst descriptorRaw
  have accessValue : access=descriptorAccess map:=
    Except.ok.inj (made.symm.trans (descriptor_access 1 true 64 (by decide) (by decide) map))
  subst access
  have descriptorValue : descriptor=consumerDescriptorEvent map:=shape
  have checked:=consumer_unknown_map_checked oracle next success map chosen
  have frame:=MachineState.evalTma2D_control_frame consumerArrived next
    (geometry 1) (coord 1) (memory 1) oracle tmaSpec success
  refine ⟨map,effects,query,chosen,checked.2,checked.1,data,?_,queries,
    frame.1,frame.2.1,frame.2.2.1,frame.2.2.2⟩
  have instruction : consumerArrived.instruction=6:=rfl
  simpa only [thread,instruction,descriptorValue] using events

/-- This exact completion record and its opaque descriptor read come from
the SAME actual TMA call. The completion count is not assumed to be16. -/
def consumerUnknownCompletion (map : TensorMap2D) : Event SymbolicByte :=
  ⟨.asynchronous (thread 1) 6 0 (2*map.elements+1),
    .mbarrier ⟨barrierAddress,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩

theorem completed_consumer_same_map_completion (profile : MachineProfile) (oracle : Oracle)
    (steps : Nat)
    (exited : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle steps).status=.exited) :
    ∃ map,MachineState.readTensorMap2D oracle 0=.ok map ∧ map.valid ∧
      consumerDescriptorEvent map∈(MachineState.run consumerProgram (geometry 1)
        (coord 1) profile (memory 1) oracle steps).events ∧
      consumerUnknownCompletion map∈(MachineState.run consumerProgram (geometry 1)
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
  obtain ⟨map,effects,query,chosen,valid,transport,data,events,rest⟩:=
    consumer_unknown_map_data_source oracle next evaluated
  have descriptor : consumerDescriptorEvent map∈(MachineState.run consumerProgram
      (geometry 1) (coord 1) profile (memory 1) oracle 6).events := by
    rw [atSix,events]
    apply List.mem_append_right
    simp [tma2DEvents]
  have completion : consumerUnknownCompletion map∈(MachineState.run consumerProgram
      (geometry 1) (coord 1) profile (memory 1) oracle 6).events := by
    rw [atSix,events]
    apply List.mem_append_right
    simp [tma2DEvents,consumerUnknownCompletion]
  refine ⟨map,chosen,valid,?_,?_⟩
  · exact MachineState.run_event_mem_of_le consumerProgram (geometry 1) (coord 1)
      profile (memory 1) oracle consumer_instructions_admitted 6 steps (by omega)
      (consumerDescriptorEvent map) descriptor
  · exact MachineState.run_event_mem_of_le consumerProgram (geometry 1) (coord 1)
      profile (memory 1) oracle consumer_instructions_admitted 6 steps (by omega)
      (consumerUnknownCompletion map) completion

#print axioms completed_consumer_same_map_completion
#print axioms consumer_tma_barrier_source
#print axioms consumer_unknown_map_data_source
end PTX.Model.Tests.TensorMapHistory
