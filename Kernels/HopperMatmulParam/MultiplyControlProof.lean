import Kernels.HopperMatmulParam.MultiplyIssueProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def afterCommit (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (s.emitKinds (geometry p) thread
    [.wgmmaControl ⟨s.pc,.commit⟩,.asyncCommit .wgmma]).advance

def afterWaitGroup (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (s.emitKinds (geometry p) thread
    [.wgmmaControl ⟨s.pc,.wait 0⟩,.asyncWait ⟨.wgmma,0,.full⟩]).advance

def afterMultiplyBarrier (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (s.emitKinds (geometry p) thread
    [.barrierArrive ⟨0,none,true⟩,.barrierReturn ⟨0,none,true⟩]).advance

theorem multiply_commit_source : program[40]?=some ⟨none,.asyncCommit .wgmma⟩ := rfl
theorem multiply_wait_group_source : program[41]?=some ⟨none,.asyncWait ⟨.wgmma,0,.full⟩⟩ := rfl
theorem multiply_barrier_source :
    program[42]?=some ⟨none,.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩⟩ := rfl

theorem multiply_data_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (data : MachineState.WgmmaData multiplySpec) :
    (data.next s (geometry p) thread).pc=s.pc+1 ∧
    (data.next s (geometry p) thread).status=s.status ∧
    (∀ register : Fin 30,(data.next s (geometry p) thread).registers register.val=s.registers register.val) := by
  simp only [MachineState.WgmmaData.next,multiplySpec,WgmmaN.accumulators]
  constructor
  · rfl
  constructor
  · rfl
  intro register
  have bound:=register.isLt
  simp [MachineState.writeRegisters,List.finRange_succ,MachineState.advance,
    MachineState.write,PTX.put,show register.val≠30 by omega,
    show register.val≠31 by omega,show register.val≠32 by omega,show register.val≠33 by omega]

/-- These are candidate control events emitted by the actual instruction
machine. Legality/completion still require the existing global protocols. -/
theorem run_multiply_controls (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (index : Nat) (s : MachineState)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=40) (running : s.status=.running) :
    runState p profile initial thread O (index+3)=
      afterMultiplyBarrier p thread (afterWaitGroup p thread (afterCommit p thread s)) := by
  have committed:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O index
    s (afterCommit p thread s) (.asyncCommit .wgmma) reached running
    (by rw [pc];exact multiply_commit_source) rfl
  have waited:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+1)
    (afterCommit p thread s) (afterWaitGroup p thread (afterCommit p thread s))
    (.asyncWait ⟨.wgmma,0,.full⟩) committed running
    (by change program[s.pc+1]?=_;rw [pc];exact multiply_wait_group_source) rfl
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+2)
    (afterWaitGroup p thread (afterCommit p thread s))
    (afterMultiplyBarrier p thread (afterWaitGroup p thread (afterCommit p thread s)))
    (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩) waited running
    (by change program[s.pc+1+1]?=_;rw [pc];exact multiply_barrier_source) rfl

theorem multiply_controls_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    (afterMultiplyBarrier p thread (afterWaitGroup p thread (afterCommit p thread s))).pc=s.pc+3 ∧
    (afterMultiplyBarrier p thread (afterWaitGroup p thread (afterCommit p thread s))).status=s.status ∧
    (afterMultiplyBarrier p thread (afterWaitGroup p thread (afterCommit p thread s))).query=s.query ∧
    (afterMultiplyBarrier p thread (afterWaitGroup p thread (afterCommit p thread s))).instruction=s.instruction+3 ∧
    (afterMultiplyBarrier p thread (afterWaitGroup p thread (afterCommit p thread s))).registers=s.registers := by
  simp [afterMultiplyBarrier,afterWaitGroup,afterCommit,MachineState.emitKinds,MachineState.advance]

#print axioms multiply_commit_source
#print axioms multiply_wait_group_source
#print axioms multiply_barrier_source
#print axioms multiply_data_frame
#print axioms run_multiply_controls
#print axioms multiply_controls_frame
end HopperMatmulParam
