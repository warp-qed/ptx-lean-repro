import Kernels.HopperMatmul.DescriptorBootstrapPrefillProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Connect the real alternative prefill to the SAME original accumulator
initialization and loop entry. Fixed host parameters stay direct. This is
operational evidence only,without any Consistent or data-race assertion. -/
theorem alternative_loop_initialization_exists
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (tail : Oracle) :
    let O:=alternativeThreadOracle thread tail
    ∃ entry,runState params profile thread O (prefillSteps params thread+6)=entry ∧
      entry.pc=24 ∧ entry.status=.running ∧ LoopInputs 0 params.slices (producerFlag params thread) entry ∧
      (∀ role : Fin 2,entry.registers (20+role.val)=some (.bits 64 (params.pointer (tensorMapBuffer role)))) ∧
      entry.registers 5=some (.bits 32 (threadWord params thread)) ∧ entry.registers 22=some (.bits 64 params.c) ∧
      (∀ element : Fin 4,entry.registers (30+element.val)=some (.real .f32 0)) ∧
      entry.query=(if producerFlag params thread then 580 else 0) ∧
      (∀ offset,O (entry.query+offset)=tail offset):=by
  dsimp only
  let O:=alternativeThreadOracle thread tail
  obtain ⟨prefill,prefillRun,prefillPC,prefillRunning,prefillQuery,registers⟩:=
    alternative_thread_prefill_exists profile initial a b pre thread tail
  let entry:=loopReady params thread prefill
  have reached:=run_to_loop_ready params profile thread O prefill (prefillSteps params thread)
    prefillPC prefillRunning prefillRun
  have frame:=loop_ready_frame params thread prefill
  have initialized:=loop_ready_registers params thread prefill
  have controls:=loop_ready_control_registers params thread prefill
  have parameters (slot : ParameterSlot) : entry.registers (slotDst slot)=
      (Witness.prefillStart params thread).registers (slotDst slot):=
    (loop_ready_preserves_parameters params thread prefill slot).trans (congrFun registers (slotDst slot))
  obtain ⟨dispatchPC,dispatchRunning,dispatchQuery,dispatchInstruction,mapA,mapB,cWord,tripWord⟩:=
    Witness.prefill_dispatch_frame params thread
  have producerWord : entry.registers 0=some (.predicate (producerFlag params thread)):=
    controls.1.trans ((congrFun registers 0).trans
      (prefill_entry_producer params thread (parameterPrefix params thread (parameterArguments params) 4)))
  have threadIndex : entry.registers 5=some (.bits 32 (threadWord params thread)):=
    controls.2.trans ((congrFun registers 5).trans
      (prefill_entry_thread params thread (parameterPrefix params thread (parameterArguments params) 4)))
  have query : entry.query=(if producerFlag params thread then 580 else 0):=frame.2.2.1.trans prefillQuery
  refine ⟨entry,reached,?_,frame.2.1.trans prefillRunning,
    ⟨initialized.1,(parameters 3).trans tripWord,producerWord⟩,?_,threadIndex,
    (parameters 2).trans cWord,initialized.2,query,?_⟩
  · rw [frame.1,prefillPC]
  · intro role
    fin_cases role
    · exact (parameters 0).trans mapA
    · exact (parameters 1).trans mapB
  · intro offset
    rw [query]
    exact alternative_thread_tail thread tail offset

#print axioms alternative_loop_initialization_exists
end HopperMatmul.DescriptorBootstrap
