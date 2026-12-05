import Kernels.HopperMatmul.WitnessLoopProof
namespace HopperMatmul.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Bind the constructive initialization to every register needed by the
full source loop and final stores. Fixed entry parameters are read directly;
the ordinary-data suffix is left arbitrary and starts at the actual query. -/
theorem original_loop_initialization_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tail : Oracle) :
    let O:=prefillThreadOracle p thread (initialPrefillPayload p initial) tail
    ∃ entry,runState p profile thread O (prefillSteps p thread+6)=entry ∧
      entry.pc=24 ∧ entry.status=.running ∧
      LoopInputs 0 p.slices (producerFlag p thread) entry ∧
      (∀ role : Fin 2,entry.registers (20+role.val)=some (.bits 64 (p.pointer (tensorMapBuffer role)))) ∧
      entry.registers 5=some (.bits 32 (threadWord p thread)) ∧ entry.registers 22=some (.bits 64 p.c) ∧
      (∀ element : Fin 4,entry.registers (30+element.val)=some (.real .f32 0)) ∧
      entry.query=(if producerFlag p thread then 2308 else 0) ∧
      (∀ offset,O (entry.query+offset)=tail offset):=by
  dsimp only
  let payload:=initialPrefillPayload p initial
  let O:=prefillThreadOracle p thread payload tail
  obtain ⟨prefill,prefillRun,data,prefillPC,prefillRunning,prefillQuery,registers⟩:=
    actual_prefill_exists p profile initial a b pre thread payload (by intro stage role element;rfl) tail
  let entry:=loopReady p thread prefill
  have reached:=run_to_loop_ready p profile thread O prefill (prefillSteps p thread) prefillPC prefillRunning prefillRun
  have frame:=loop_ready_frame p thread prefill
  have initialized:=loop_ready_registers p thread prefill
  have controls:=loop_ready_control_registers p thread prefill
  have parameters (slot : ParameterSlot) : entry.registers (slotDst slot)=(prefillStart p thread).registers (slotDst slot):=
    (loop_ready_preserves_parameters p thread prefill slot).trans (congrFun registers (slotDst slot))
  obtain ⟨dispatchPC,dispatchRunning,dispatchQuery,dispatchInstruction,mapA,mapB,cWord,tripWord⟩:=prefill_dispatch_frame p thread
  have producerWord : entry.registers 0=some (.predicate (producerFlag p thread)):=
    controls.1.trans ((congrFun registers 0).trans
      (prefill_entry_producer p thread (parameterPrefix p thread (parameterArguments p) 4)))
  have threadIndex : entry.registers 5=some (.bits 32 (threadWord p thread)):=
    controls.2.trans ((congrFun registers 5).trans
      (prefill_entry_thread p thread (parameterPrefix p thread (parameterArguments p) 4)))
  have query : entry.query=(if producerFlag p thread then 2308 else 0):=frame.2.2.1.trans prefillQuery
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
    exact prefill_thread_oracle_tail p thread payload tail offset

#print axioms original_loop_initialization_exists
end HopperMatmul.Witness
