import Kernels.AmpereTiledMatmul.LoopCopyProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def loopInactive (counter k : Word) : Bool := integerCompare .ge false counter k
def loopCompared (s : MachineState) (counter k : Word) : MachineState :=
  s.advance.write 0 (.predicate (loopInactive counter k))
def loopGuarded (s : MachineState) (counter k : Word) : MachineState :=
  if loopInactive counter k then {(loopCompared s counter k).advance with pc:=90}
  else (loopCompared s counter k).advance

private theorem bits32_exact (value : BitVec 32) :
    MachineState.bits 32 (.bits 32 value)=.ok value := rfl

theorem actual_loop_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s : MachineState) (regs : LoopRegisters p thread inputs a b counter accumulator s) :
    s.evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 20) (.register 3) none))=
      .ok (loopCompared s counter inputs.k) := by
  have hk : s.registers 3=some (.bits 32 inputs.k):=regs.parameters 5
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,bits32_exact,
    IntegerWidth.bits,hk,regs.counter,loopCompared,loopInactive,
    combinePredicates,pure,Except.pure,bind,Except.bind]

theorem actual_loop_branch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter k : Word) (s : MachineState)
    (hs : s.status=.running) :
    (loopCompared s counter k).step (geometry p) thread profile (memory p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 90)⟩=loopGuarded s counter k := by
  cases h : loopInactive counter k <;>
    simp [loopGuarded,loopCompared,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hs,pure,Except.pure]

theorem loop_guard_at_visit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s : MachineState) (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (hstart : runState p profile thread O index=s) (hpc : s.pc=75) (hs : s.status=.running) :
    runState p profile thread O (index+2)=loopGuarded s counter inputs.k := by
  have first:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O index
    s (loopCompared s counter inputs.k)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 20) (.register 3) none))
    hstart hs (by rw [hpc];rfl) (actual_loop_compare p profile thread O inputs a b counter accumulator s regs)
  change runState p profile thread O (index+1)=_ at first
  change MachineState.tick program (geometry p) thread profile (memory p) O
    (runState p profile thread O (index+1))=_
  rw [first]
  have comparedStatus : (loopCompared s counter inputs.k).status=.running:=hs
  have comparedPC : (loopCompared s counter inputs.k).pc=76:=by change s.pc+1=76;rw [hpc]
  simp only [MachineState.tick,comparedStatus,comparedPC]
  change (loopCompared s counter inputs.k).step (geometry p) thread profile (memory p) O
    ⟨some ⟨0,false⟩,.scalar (.branch 90)⟩=_
  exact actual_loop_branch p profile thread O counter inputs.k s hs

theorem loop_guard_control (s : MachineState) (counter k : Word) :
    (loopGuarded s counter k).status=s.status ∧
    (loopGuarded s counter k).query=s.query ∧
    (loopGuarded s counter k).instruction=s.instruction+2 ∧
    (loopGuarded s counter k).events=s.events ∧
    (loopInactive counter k=false → (loopGuarded s counter k).pc=s.pc+2) := by
  cases h : loopInactive counter k <;>
    simp [loopGuarded,loopCompared,h,MachineState.write,MachineState.advance]

theorem loop_guard_register_frame (s : MachineState) (counter k : Word)
    (register : Register) (nonpredicate : register≠0) :
    (loopGuarded s counter k).registers register=s.registers register := by
  cases h : loopInactive counter k <;>
    simp [loopGuarded,loopCompared,h,MachineState.write,MachineState.advance,PTX.put,nonpredicate]

theorem LoopRegisters.after_guard (p : Params) (thread : ThreadCoord (geometry p))
    (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s : MachineState) (regs : LoopRegisters p thread inputs a b counter accumulator s) :
    LoopRegisters p thread inputs a b counter accumulator (loopGuarded s counter inputs.k) := by
  refine ⟨(loop_guard_register_frame s counter inputs.k 34 (by decide)).trans regs.aSource,
    (loop_guard_register_frame s counter inputs.k 35 (by decide)).trans regs.bSource,
    (loop_guard_register_frame s counter inputs.k 13 (by decide)).trans regs.aCopy,
    (loop_guard_register_frame s counter inputs.k 14 (by decide)).trans regs.bCopy,
    (loop_guard_register_frame s counter inputs.k 15 (by decide)).trans regs.aRow,
    (loop_guard_register_frame s counter inputs.k 16 (by decide)).trans regs.bRow,?_,
    (loop_guard_register_frame s counter inputs.k 20 (by decide)).trans regs.counter,?_⟩
  · intro slot
    apply Eq.trans (loop_guard_register_frame s counter inputs.k (slotDst slot) ?_) (regs.parameters slot)
    fin_cases slot <;> decide
  · intro i
    exact (loop_guard_register_frame s counter inputs.k (49+i.val) (by change (49+i.val:Nat)≠0;omega)).trans
      (regs.accumulators i)

theorem loop_publication_at_visit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (index : Nat) (s : MachineState)
    (hstart : runState p profile thread O index=s) (hpc : s.pc=79) (hs : s.status=.running) :
    runState p profile thread O (index+3)=copyPublished p thread s := by
  have first:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O index
    s (copyCommitted p thread s) (.asyncCommit .copy)
    hstart hs (by rw [hpc];rfl) (actual_copy_commit p profile thread O s)
  have commitPC : (copyCommitted p thread s).pc=80:=by change s.pc+1=80;rw [hpc]
  have second:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (index+1)
    (copyCommitted p thread s) (copyWaited p thread s) (.asyncWait ⟨.copy,0,.full⟩)
    first hs (by rw [commitPC];rfl) (actual_copy_wait p profile thread O s)
  have waitPC : (copyWaited p thread s).pc=81:=by change s.pc+2=81;rw [hpc]
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (index+2)
    (copyWaited p thread s) (copyPublished p thread s)
    (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩)
    second hs (by rw [waitPC];rfl) (actual_copy_barrier p profile thread O s)

private theorem real32_exact (value : ℝ) :
    MachineState.real .f32 (.real .f32 value)=.ok value := rfl

theorem LoopRegisters.mma_accumulator (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s next : MachineState) (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (d : MachineState.MmaData) (valid : d.valid s next (geometry p) thread O mmaInstruction) :
    d.accumulator=accumulator := by
  funext i
  have actual:=valid.2.2.2.2.1 i
  change (s.operand (geometry p) thread (.register (mmaInstruction.destination i)) >>=
    MachineState.real .f32)=.ok (d.accumulator i) at actual
  have expected : (s.operand (geometry p) thread (.register (mmaInstruction.destination i)) >>=
      MachineState.real .f32)=.ok (accumulator i) := by
    rw [mma_destination_index]
    simp [MachineState.operand,regs.accumulators i,real32_exact,bind,Except.bind]
  exact Except.ok.inj (actual.symm.trans expected)

#print axioms loop_guard_at_visit
#print axioms LoopRegisters.after_guard
#print axioms loop_publication_at_visit
#print axioms LoopRegisters.mma_accumulator
end AmpereTiledMatmul
