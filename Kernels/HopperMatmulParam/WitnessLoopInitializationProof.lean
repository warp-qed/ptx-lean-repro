import Kernels.HopperMatmulParam.WitnessLoopProof
namespace HopperMatmulParam.Witness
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
    ∃ entry,runState p profile initial thread O (prefillSteps p thread+6)=entry ∧
      entry.pc=24 ∧ entry.status=.running ∧
      LoopInputs 0 p.slices (producerFlag p thread) entry ∧
      (∀ role : Fin 2,entry.registers (20+role.val)=some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))) ∧
      entry.registers 5=some (.bits 32 (threadWord p thread)) ∧ entry.registers 22=some (.bits 64 p.c) ∧
      (∀ element : Fin 4,entry.registers (30+element.val)=some (.real .f32 0)) ∧
      entry.query=(if producerFlag p thread then 2304 else 0) ∧
      (∀ offset,O (entry.query+offset)=tail offset):=by
  dsimp only
  let payload:=initialPrefillPayload p initial
  let O:=prefillThreadOracle p thread payload tail
  obtain ⟨prefill,prefillRun,data,prefillPC,prefillRunning,prefillQuery,registers⟩:=
    actual_prefill_exists p profile initial a b pre thread payload (by intro stage role element;rfl) tail
  let entry:=loopReady p thread prefill
  have reached:=run_to_loop_ready p initial profile thread O prefill (prefillSteps p thread) prefillPC prefillRunning prefillRun
  have frame:=loop_ready_frame p thread prefill
  have initialized:=loop_ready_registers p thread prefill
  have controls:=loop_ready_control_registers p thread prefill
  have parameters (register : Register) (input : register=4 ∨ register=20 ∨ register=21 ∨ register=22) :
      entry.registers register=(prefillStart p thread).registers register:=
    (loop_ready_preserves_input p thread prefill register input).trans (congrFun registers register)
  obtain ⟨dispatchPC,dispatchRunning,dispatchQuery,dispatchInstruction,mapA,mapB,cWord,tripWord⟩:=prefill_dispatch_frame p thread
  have producerWord : entry.registers 0=some (.predicate (producerFlag p thread)):=
    controls.1.trans ((congrFun registers 0).trans
      (prefill_entry_producer p thread (fixedEntry p thread)))
  have threadIndex : entry.registers 5=some (.bits 32 (threadWord p thread)):=
    controls.2.trans ((congrFun registers 5).trans
      (prefill_entry_thread p thread (fixedEntry p thread)))
  have query : entry.query=(if producerFlag p thread then 2304 else 0):=frame.2.2.1.trans prefillQuery
  refine ⟨entry,reached,?_,frame.2.1.trans prefillRunning,
    ⟨initialized.1,(parameters 4 (by simp)).trans tripWord,producerWord⟩,?_,threadIndex,
    (parameters 22 (by simp)).trans cWord,initialized.2,query,?_⟩
  · rw [frame.1,prefillPC]
  · intro role
    fin_cases role
    · simpa using (parameters 20 (by simp)).trans mapA
    · exact (parameters 21 (by simp)).trans mapB
  · intro offset
    rw [query]
    exact prefill_thread_oracle_tail p thread payload tail offset

#print axioms original_loop_initialization_exists
end HopperMatmulParam.Witness
