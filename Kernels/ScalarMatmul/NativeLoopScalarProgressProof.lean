import Kernels.ScalarMatmul.NativeLoopMemoryFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem loop_tick_result (p : Params) (thread : ThreadCoord (geometry p)) (profile : MachineProfile)
    (oracle : Oracle) (larger : MemoryEnvironment) (s next : MachineState)
    (old : MachineState.tick program (geometry p) thread profile (memory p) oracle s=next)
    (new : MachineState.tick program (geometry p) thread profile larger oracle s=next)
    (known : LoopPrefix p thread oracle next) :
    LoopPrefix p thread oracle (MachineState.tick program (geometry p) thread profile (memory p) oracle s) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle s=
      MachineState.tick program (geometry p) thread profile larger oracle s :=
  ⟨by rw [old];exact known,old.trans new.symm⟩

section Scalar
variable (p : Params) (thread : ThreadCoord (geometry p)) (profile : MachineProfile)
    (oracle : Oracle) (larger : MemoryEnvironment) (h : ActiveHistory p thread oracle)

theorem loop_compare_tick :
    LoopPrefix p thread oracle (MachineState.tick program (geometry p) thread profile (memory p) oracle
      (loopState p thread h.history)) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle (loopState p thread h.history)=
      MachineState.tick program (geometry p) thread profile larger oracle (loopState p thread h.history) := by
  have invariant := loop_state_invariant p thread oracle h
  have result := tick_scalar_result p thread profile oracle _ _ larger 27
    (.compare .ge (.unsigned .w32) 0 none (.register 9) (.register 3) none)
    invariant.running invariant.pc rfl
    (actual_loop_compare p profile thread oracle _ p.k h.history.length invariant.counter invariant.inner)
  exact loop_tick_result p thread profile oracle larger _ _ result.1 result.2 (LoopPrefix.compared h)

theorem loop_branch_tick :
    LoopPrefix p thread oracle (MachineState.tick program (geometry p) thread profile (memory p) oracle
      (loopCompared (loopState p thread h.history) p.k h.history.length)) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle
      (loopCompared (loopState p thread h.history) p.k h.history.length)=
      MachineState.tick program (geometry p) thread profile larger oracle
        (loopCompared (loopState p thread h.history) p.k h.history.length) := by
  have invariant := loop_state_invariant p thread oracle h
  have pc : (loopCompared (loopState p thread h.history) p.k h.history.length).pc=28 := by
    simp only [loopCompared,MachineState.write,MachineState.advance,invariant.pc]
  have running : (loopCompared (loopState p thread h.history) p.k h.history.length).status=.running :=
    invariant.running
  have result := tick_scalar_step_result p thread profile oracle _ _ larger 28 (some ⟨0,false⟩)
    (.branch 36) running pc rfl (actual_loop_branch p profile thread oracle _ p.k h.history.length invariant.running)
  exact loop_tick_result p thread profile oracle larger _ _ result.1 result.2 (LoopPrefix.guarded h)

theorem tail_tick (data : IterationData) (valid : h.ValidIteration data) (count : Nat) (bound : count≤5) :
    LoopPrefix p thread oracle (MachineState.tick program (geometry p) thread profile (memory p) oracle
      (tailState p thread oracle h data count)) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle (tailState p thread oracle h data count)=
      MachineState.tick program (geometry p) thread profile larger oracle (tailState p thread oracle h data count) := by
  by_cases small : count<5
  · let i : Fin 5 := ⟨count,small⟩
    have active : h.history.length<p.k.toNat := valid.2.1
    have base := both_read_metadata p thread oracle h active data
    have registers := both_read_registers p thread oracle h active data
    have frame := tail_prefix_frame (bothReadState p thread oracle h data) data.a data.b
      (historyAccumulator h.history) (matrixPointer p thread h.history.length .a)
      (matrixPointer p thread h.history.length .b) (strideBytes p.n) h.history.length count bound
    have pc : (tailState p thread oracle h data count).pc=31+count := by
      rw [frame.1,if_neg (show count≠5 by omega),base.1]
    have result := tick_scalar_result p thread profile oracle _ _ larger (31+count) (tailOpcode i)
      (frame.2.1.trans base.2) pc (tail_source_fetch i)
      (actual_tail_step p profile thread oracle (bothReadState p thread oracle h data) data.a data.b
        (historyAccumulator h.history) (matrixPointer p thread h.history.length .a)
        (matrixPointer p thread h.history.length .b) (strideBytes p.n) h.history.length i
        registers.1 registers.2.1 registers.2.2.1 registers.2.2.2.1 registers.2.2.2.2.1
        registers.2.2.2.2.2.1 registers.2.2.2.2.2.2)
    exact loop_tick_result p thread profile oracle larger _ _ result.1 result.2
      (LoopPrefix.tail h data valid (count+1) (by omega))
  · have last : count=5 := by omega
    subst count
    rw [tail_state_next_history p thread oracle h data valid]
    exact loop_compare_tick p thread profile oracle larger (h.advance data valid)

theorem output_scalar_tick (done : h.history.length=p.k.toNat) (count : Nat) (small : count<4) :
    LoopPrefix p thread oracle (MachineState.tick program (geometry p) thread profile (memory p) oracle
      (finishState p thread oracle h count)) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle (finishState p thread oracle h count)=
      MachineState.tick program (geometry p) thread profile larger oracle (finishState p thread oracle h count) := by
  let i : Fin 4 := ⟨count,small⟩
  have base := finish_base_metadata p thread oracle h
  have registers := finish_base_registers p thread oracle h
  have frame := output_prefix_frame (finishState p thread oracle h 0)
    (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c count (by omega)
  have pc : (finishState p thread oracle h count).pc=36+count := by
    calc
      _=(finishState p thread oracle h 0).pc+count := frame.1
      _=36+count := by rw [base.1]
  have result := tick_scalar_result p thread profile oracle _ _ larger (36+count) (outputOpcode i)
    (frame.2.1.trans base.2) pc (output_source_fetch i)
    (actual_output_step p profile thread oracle (finishState p thread oracle h 0)
      (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c i
      registers.1 registers.2.1 registers.2.2.1 registers.2.2.2)
  exact loop_tick_result p thread profile oracle larger _ _ result.1 result.2
    (LoopPrefix.output h done (count+1) (by omega))

theorem stored_exit_tick (write : MemoryAccess SymbolicByte) :
    LoopPrefix p thread oracle (MachineState.tick program (geometry p) thread profile (memory p) oracle
      (outputResult p thread (finishState p thread oracle h 4) write)) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle
      (outputResult p thread (finishState p thread oracle h 4) write)=
      MachineState.tick program (geometry p) thread profile larger oracle
        (outputResult p thread (finishState p thread oracle h 4) write) := by
  have base := finish_base_metadata p thread oracle h
  have frame := output_prefix_frame (finishState p thread oracle h 0)
    (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c 4 (by decide)
  have finishPC : (finishState p thread oracle h 4).pc=40 := by
    calc
      _=(finishState p thread oracle h 0).pc+4 := frame.1
      _=40 := by rw [base.1]
  have finishRunning : (finishState p thread oracle h 4).status=.running := frame.2.1.trans base.2
  have stored := output_result_frame p thread (finishState p thread oracle h 4) write
  have pc : (outputResult p thread (finishState p thread oracle h 4) write).pc=41 := by omega
  have running : (outputResult p thread (finishState p thread oracle h 4) write).status=.running :=
    stored.2.1.trans finishRunning
  have result := tick_scalar_result p thread profile oracle _ (exitResult p thread _) larger 41 .exit
    running pc rfl rfl
  exact loop_tick_result p thread profile oracle larger _ _ result.1 result.2 (LoopPrefix.exited _ rfl)
end Scalar

#print axioms loop_compare_tick
#print axioms loop_branch_tick
#print axioms tail_tick
#print axioms output_scalar_tick
#print axioms stored_exit_tick
end
end ScalarMatmul.NativeFrame
