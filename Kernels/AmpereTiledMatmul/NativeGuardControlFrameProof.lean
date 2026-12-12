import Kernels.AmpereTiledMatmul.NativeSharedFootprintFrameProof
import Kernels.AmpereTiledMatmul.LoopGuardProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- The SAME unified run,with only its actual memory environment parameter
made explicit. No new interpreter,admission or consistency predicate. -/
noncomputable def runNative (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (environment : MemoryEnvironment) (oracle : Oracle) (steps : Nat) : MachineState :=
  MachineState.run program (geometry p) thread profile environment oracle steps

private theorem native_bits32_exact (value : BitVec 32) :
    MachineState.bits 32 (.bits 32 value)=.ok value := rfl

theorem actual_loop_compare (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s : MachineState) (regs : LoopRegisters p thread inputs a b counter accumulator s) :
    s.evalOpcode (geometry p) thread profile larger O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 20) (.register 3) none))=
      .ok (loopCompared s counter inputs.k) := by
  have hk : s.registers 3=some (.bits 32 inputs.k):=regs.parameters 5
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,native_bits32_exact,
    IntegerWidth.bits,hk,regs.counter,loopCompared,loopInactive,
    combinePredicates,pure,Except.pure,bind,Except.bind]


theorem actual_loop_branch (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter k : Word) (s : MachineState)
    (hs : s.status=.running) :
    (loopCompared s counter k).step (geometry p) thread profile larger O
      ⟨some ⟨0,false⟩,.scalar (.branch 90)⟩=loopGuarded s counter k := by
  cases h : loopInactive counter k <;>
    simp [loopGuarded,loopCompared,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hs,pure,Except.pure]


theorem loop_guard_at_visit (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s : MachineState) (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (hstart : runNative p profile thread larger O index=s) (hpc : s.pc=75) (hs : s.status=.running) :
    runNative p profile thread larger O (index+2)=loopGuarded s counter inputs.k := by
  have first:=MachineState.run_step_of_eval program (geometry p) thread profile larger O index
    s (loopCompared s counter inputs.k)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 20) (.register 3) none))
    hstart hs (by rw [hpc];rfl) (actual_loop_compare p larger profile thread O inputs a b counter accumulator s regs)
  change runNative p profile thread larger O (index+1)=_ at first
  change MachineState.tick program (geometry p) thread profile larger O
    (runNative p profile thread larger O (index+1))=_
  rw [first]
  have comparedStatus : (loopCompared s counter inputs.k).status=.running:=hs
  have comparedPC : (loopCompared s counter inputs.k).pc=76:=by change s.pc+1=76;rw [hpc]
  simp only [MachineState.tick,comparedStatus,comparedPC]
  change (loopCompared s counter inputs.k).step (geometry p) thread profile larger O
    ⟨some ⟨0,false⟩,.scalar (.branch 90)⟩=_
  exact actual_loop_branch p larger profile thread O counter inputs.k s hs


theorem loop_publication_at_visit (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (index : Nat) (s : MachineState)
    (hstart : runNative p profile thread larger O index=s) (hpc : s.pc=79) (hs : s.status=.running) :
    runNative p profile thread larger O (index+3)=copyPublished p thread s := by
  have first:=MachineState.run_step_of_eval program (geometry p) thread profile larger O index
    s (copyCommitted p thread s) (.asyncCommit .copy)
    hstart hs (by rw [hpc];rfl) (actual_copy_commit p profile thread O s)
  have commitPC : (copyCommitted p thread s).pc=80:=by change s.pc+1=80;rw [hpc]
  have second:=MachineState.run_step_of_eval program (geometry p) thread profile larger O (index+1)
    (copyCommitted p thread s) (copyWaited p thread s) (.asyncWait ⟨.copy,0,.full⟩)
    first hs (by rw [commitPC];rfl) (actual_copy_wait p profile thread O s)
  have waitPC : (copyWaited p thread s).pc=81:=by change s.pc+2=81;rw [hpc]
  exact MachineState.run_step_of_eval program (geometry p) thread profile larger O (index+2)
    (copyWaited p thread s) (copyPublished p thread s)
    (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩)
    second hs (by rw [waitPC];rfl) (actual_copy_barrier p profile thread O s)


#print axioms actual_loop_compare
#print axioms actual_loop_branch
#print axioms loop_guard_at_visit
#print axioms loop_publication_at_visit
end AmpereTiledMatmul.NativeFrame
