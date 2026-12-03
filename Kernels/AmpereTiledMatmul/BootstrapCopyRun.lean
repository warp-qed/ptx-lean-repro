import Kernels.AmpereTiledMatmul.BootstrapCopy
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

def copyTail (tail : Oracle) : Oracle := fun q=>
  if q=6 then .bytes 16 (zeroPayload 16 (by decide)).bytes
  else if q=7 then .bytes 8 (zeroPayload 8 (by decide)).bytes
  else tail q

def afterCopyA (lane : Fin 32) : MachineState :=
  let s:=guarded 1 lane
  ({ s with
      query := s.query + 1
      events := s.events ++ (cpAsyncEvents ((geometry params).threadId (thread 1 lane))
        s.instruction (some (copyReadA lane)) (copyWriteA lane)) }).advance

def afterCopyB (lane : Fin 32) : MachineState :=
  let s:=afterCopyA lane
  ({ s with
      query := s.query + 1
      events := s.events ++ (cpAsyncEvents ((geometry params).threadId (thread 1 lane))
        s.instruction (some (copyReadB lane)) (copyWriteB lane)) }).advance

set_option trace.profiler true in
theorem padded_zero (size : Nat) (positive : 0<size) :
    paddedBytes (zeroPayload size positive).bytes size=(zeroPayload size positive).bytes := by
  funext i
  simp [paddedBytes,zeroPayload,i.isLt]

set_option trace.profiler true in
theorem eval_copy_a (lane : Fin 32) (tail : Oracle) :
    (guarded 1 lane).evalCpAsync (geometry params) (thread 1 lane) (memory params)
      (oracle 1 (copyTail tail)) copyAInstruction=.ok (afterCopyA lane) := by
  have ptrs:=copy_pointers params (thread 1 lane) params.n (inputs 1).k params.a params.b
    (guarded 1 lane) (guarded_registers 1 lane)
  have concrete:=concrete_copy_pointers lane
  have count : (guarded 1 lane).cpAsyncSourceCount (geometry params) (thread 1 lane)
      copyAInstruction=.ok 16 := rfl
  have data : MachineState.readOracleBytes (oracle 1 (copyTail tail))
      (guarded 1 lane).query 16 (by decide)=.ok (zeroPayload 16 (by decide)) := by
    rw [(guarded_control 1 lane).2.2.1]
    rfl
  have write : MachineState.makeMemoryAccess (memory params)
      ((geometry params).threadId (thread 1 lane)) .sharedCTA (aDestination lane)
      ⟨16,by decide,paddedBytes (zeroPayload 16 (by decide)).bytes 16⟩ 16
      =.ok (copyWriteA lane) := by
    rw [padded_zero]
    exact valid_write_a lane
  exact (MachineState.evalCpAsync_nonempty (guarded 1 lane) (geometry params) (thread 1 lane)
    (memory params) (oracle 1 (copyTail tail)) copyAInstruction
    (aSource lane) (aDestination lane) 16 (by decide)
    (zeroPayload 16 (by decide)) (copyReadA lane) (copyWriteA lane) (by rfl)
    (ptrs.1.trans (congrArg Except.ok concrete.1))
    (ptrs.2.1.trans (congrArg Except.ok concrete.2.2.1)) count (by decide)
    data (valid_read_a lane) write)

set_option trace.profiler true in
theorem actual_copy_a (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 1 lane) (oracle 1 (copyTail tail)) 78=afterCopyA lane := by
  exact MachineState.run_step_of_eval program (geometry params) (thread 1 lane) profile
    (memory params) (oracle 1 (copyTail tail)) 77 _ _ (.cpAsync copyAInstruction)
    (actual_guarded profile 1 lane (copyTail tail)) (guarded_control 1 lane).2.1
    (by rw [(guarded_control 1 lane).1];exact copy_a_source_fetch)
    (eval_copy_a lane tail)

set_option trace.profiler true in
theorem after_a_control (lane : Fin 32) :
    (afterCopyA lane).pc=78 ∧ (afterCopyA lane).status=.running ∧
    (afterCopyA lane).query=7 ∧ (afterCopyA lane).instruction=79 := by
  have h:=guarded_control 1 lane
  have pc : (afterCopyA lane).pc=(guarded 1 lane).pc+1 := by simp only [afterCopyA,MachineState.advance]
  have status : (afterCopyA lane).status=(guarded 1 lane).status := by simp only [afterCopyA,MachineState.advance]
  have query : (afterCopyA lane).query=(guarded 1 lane).query+1 := by simp only [afterCopyA,MachineState.advance]
  have clock : (afterCopyA lane).instruction=(guarded 1 lane).instruction+1 := by simp only [afterCopyA,MachineState.advance]
  exact ⟨pc.trans (congrArg (fun n : Nat=>n+1) h.1),status.trans h.2.1,
    query.trans (congrArg (fun n : Nat=>n+1) h.2.2.1),
    clock.trans (congrArg (fun n : Nat=>n+1) h.2.2.2)⟩

set_option trace.profiler true in
theorem after_a_registers (lane : Fin 32) :
    InitialLoopRegisters params (thread 1 lane) params.n (inputs 1).k params.a params.b
      (afterCopyA lane) := by
  have regs:=guarded_registers 1 lane
  constructor
  · simpa only [afterCopyA,MachineState.advance] using regs.aSource
  · simpa only [afterCopyA,MachineState.advance] using regs.bSource
  · simpa only [afterCopyA,MachineState.advance] using regs.aCopy
  · simpa only [afterCopyA,MachineState.advance] using regs.bCopy
  · simpa only [afterCopyA,MachineState.advance] using regs.aRow
  · simpa only [afterCopyA,MachineState.advance] using regs.bRow
  · simpa only [afterCopyA,MachineState.advance] using regs.inner
  · simpa only [afterCopyA,MachineState.advance] using regs.counter
  · simpa only [afterCopyA,MachineState.advance] using regs.accumulators

set_option trace.profiler true in
theorem eval_copy_b (lane : Fin 32) (tail : Oracle) :
    (afterCopyA lane).evalCpAsync (geometry params) (thread 1 lane) (memory params)
      (oracle 1 (copyTail tail)) copyBInstruction=.ok (afterCopyB lane) := by
  have ptrs:=copy_pointers params (thread 1 lane) params.n (inputs 1).k params.a params.b
    (afterCopyA lane) (after_a_registers lane)
  have concrete:=concrete_copy_pointers lane
  have count : (afterCopyA lane).cpAsyncSourceCount (geometry params) (thread 1 lane)
      copyBInstruction=.ok 8 := rfl
  have data : MachineState.readOracleBytes (oracle 1 (copyTail tail))
      (afterCopyA lane).query 8 (by decide)=.ok (zeroPayload 8 (by decide)) := by
    rw [(after_a_control lane).2.2.1]
    rfl
  have write : MachineState.makeMemoryAccess (memory params)
      ((geometry params).threadId (thread 1 lane)) .sharedCTA (bDestination lane)
      ⟨8,by decide,paddedBytes (zeroPayload 8 (by decide)).bytes 8⟩ 8
      =.ok (copyWriteB lane) := by
    rw [padded_zero]
    exact valid_write_b lane
  exact (MachineState.evalCpAsync_nonempty (afterCopyA lane) (geometry params) (thread 1 lane)
    (memory params) (oracle 1 (copyTail tail)) copyBInstruction
    (bSource lane) (bDestination lane) 8 (by decide)
    (zeroPayload 8 (by decide)) (copyReadB lane) (copyWriteB lane) (by rfl)
    (ptrs.2.2.1.trans (congrArg Except.ok concrete.2.1))
    (ptrs.2.2.2.trans (congrArg Except.ok concrete.2.2.2)) count (by decide)
    data (valid_read_b lane) write)

set_option trace.profiler true in
theorem actual_copy_b (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 1 lane) (oracle 1 (copyTail tail)) 79=afterCopyB lane := by
  exact MachineState.run_step_of_eval program (geometry params) (thread 1 lane) profile
    (memory params) (oracle 1 (copyTail tail)) 78 _ _ (.cpAsync copyBInstruction)
    (actual_copy_a profile lane tail) (after_a_control lane).2.1
    (by rw [(after_a_control lane).1];exact copy_b_source_fetch)
    (eval_copy_b lane tail)

#print axioms padded_zero
#print axioms eval_copy_a
#print axioms actual_copy_a
#print axioms after_a_control
#print axioms after_a_registers
#print axioms eval_copy_b
#print axioms actual_copy_b
end AmpereTiledMatmul.ParameterDependencyForward
