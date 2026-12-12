import Kernels.AmpereTiledMatmul.NativeIterationDataFrameProof
import Kernels.AmpereTiledMatmul.LoopTailProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem bits32_exact (value : BitVec 32) :
    MachineState.bits 32 (.bits 32 value)=.ok value := rfl
private theorem bits64_exact (value : BitVec 64) :
    MachineState.bits 64 (.bits 64 value)=.ok value := rfl

/- The original tail contains only an unchanged barrier and scalar operations.
Its actual evaluator equations hold in the enlarged environment as well. -/

theorem actual_tail_barrier (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    s.evalOpcode (geometry p) thread profile larger O
      (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩)=.ok (tailBarrier p thread s) := rfl

theorem actual_tail_step (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (a b : BitVec 64) (counter : Word)
    (ha : s.registers 34=some (.bits 64 a)) (hb : s.registers 35=some (.bits 64 b))
    (hc : s.registers 20=some (.bits 32 counter)) (i : Fin 4) :
    (tailPrefix p thread s a b counter i.val).evalOpcode (geometry p) thread profile larger O
      (.scalar (tailOpcode i))=.ok (tailPrefix p thread s a b counter (i.val+1)) := by
  fin_cases i <;>
    simp [tailPrefix,tailDst,tailValue,tailOpcode,tailBarrier,MachineState.evalOpcode,
      MachineState.evalScalar,MachineState.operand,bits32_exact,bits64_exact,
      MachineState.emitKinds,MachineState.write,MachineState.advance,PTX.put,ha,hb,hc,
      IntegerWidth.bits,integerBinary,MachineState.chooseInteger,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem actual_loop_tail (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (index : Nat) (s : MachineState)
    (a b : BitVec 64) (counter : Word)
    (hstart : runNative p profile thread larger O index=s) (hpc : s.pc=85) (hs : s.status=.running)
    (ha : s.registers 34=some (.bits 64 a)) (hb : s.registers 35=some (.bits 64 b))
    (hc : s.registers 20=some (.bits 32 counter)) :
    runNative p profile thread larger O (index+5)=tailPrefix p thread s a b counter 4 := by
  have first:=MachineState.run_step_of_eval program (geometry p) thread profile larger O index
    s (tailBarrier p thread s) (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩)
    hstart hs (by rw [hpc];rfl) (actual_tail_barrier p larger profile thread O s)
  have hist : ∀ count,count≤4 →
      runNative p profile thread larger O (index+1+count)=tailPrefix p thread s a b counter count := by
    intro count bound
    induction count with
    | zero=>exact first
    | succ count ih=>
      let i : Fin 4:=⟨count,by omega⟩
      have frame:=tail_prefix_control p thread s a b counter count (by omega)
      exact MachineState.run_step_of_eval program (geometry p) thread profile larger O (index+1+count)
        _ _ (.scalar (tailOpcode i)) (ih (by omega)) (frame.1.trans hs)
        (by rw [frame.2.2.2 (by omega),hpc];exact tail_source_fetch i)
        (actual_tail_step p larger profile thread O s a b counter ha hb hc i)
  exact hist 4 (by decide)


#print axioms actual_loop_tail
end AmpereTiledMatmul.NativeFrame
