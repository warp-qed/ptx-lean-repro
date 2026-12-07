import Kernels.HopperMatmulParam.WitnessPrefillConstructionProof
import Kernels.HopperMatmulParam.LoopReadyProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The actual A row/B column-major offset selected by the source's initial
two slices. These choices belong to this kernel's constructive witness. -/
def prefillInputOffset (p : Params) (stage : Fin 2) (element : Nat) : Nat:=
  2*((element/16)*inner p+16*stage.val+element%16)

/-- Chosen ordinary TMA data answers are bytes of the fixed initial GLOBAL
inputs. This does not change ordinary-read semantics or put entry ld.param
back in the Oracle; entry loads continue to read their fixed host image. -/
def initialPrefillPayload (p : Params) (initial : InitialMemory) : PrefillPayload:=
  fun stage role element=>⟨2,by decide,fun byte=>
    initial ⟨role.val,prefillInputOffset p stage element.val+byte.val⟩⟩

/-- For every original Pre and both source roles, construct the actual
initial copies and execute through accumulator initialization and wgmma.fence.
The state is reached at real PC24 with the original zero accumulator vector.
No Complete, Consistent, expected result or completion-phase premise is used.
The arbitrary Oracle suffix is reserved for the actual computation loop. -/
theorem actual_initialization_to_loop
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tail : Oracle) :
    let O:=prefillThreadOracle p thread (initialPrefillPayload p initial) tail
    ∃ prefill entry,
      runState p profile initial thread O (prefillSteps p thread)=prefill ∧
      runState p profile initial thread O (prefillSteps p thread+6)=entry ∧
      PrefillData p initial thread O (prefillEntry p thread (runState p profile initial thread O 4)) prefill ∧
      entry.pc=24 ∧ entry.status=.running ∧
      entry.query=(if producerFlag p thread then 2304 else 0) ∧
      entry.registers 6=some (.bits 32 0) ∧
      (∀ element : Fin 4,entry.registers (30+element.val)=some (.real .f32 0)) ∧
      ∀ register,register=4 ∨ register=20 ∨ register=21 ∨ register=22 →
        entry.registers register=(prefillStart p thread).registers register:=by
  dsimp only
  let payload:=initialPrefillPayload p initial
  let O:=prefillThreadOracle p thread payload tail
  obtain ⟨prefill,reached,data,pc,running,query,registers⟩:=actual_prefill_exists p profile initial
    a b pre thread payload (by intro stage role element;rfl) tail
  have loopRun:=run_to_loop_ready p initial profile thread O prefill (prefillSteps p thread) pc running reached
  have frame:=loop_ready_frame p thread prefill
  have initialized:=loop_ready_registers p thread prefill
  refine ⟨prefill,loopReady p thread prefill,reached,loopRun,data,?_,?_,?_,initialized.1,initialized.2,?_⟩
  · rw [frame.1,pc]
  · exact frame.2.1.trans running
  · exact frame.2.2.1.trans query
  · intro register input
    exact (loop_ready_preserves_input p thread prefill register input).trans (congrFun registers register)

#print axioms actual_initialization_to_loop
end HopperMatmulParam.Witness
