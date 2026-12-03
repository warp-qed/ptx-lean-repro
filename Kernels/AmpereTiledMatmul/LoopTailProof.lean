import Kernels.AmpereTiledMatmul.MatrixSegmentProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def tailBarrier (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (s.emitKinds (geometry p) thread
    [.barrierArrive ⟨0,none,true⟩,.barrierReturn ⟨0,none,true⟩]).advance
def tailOpcode (i : Fin 4) : ScalarOpcode :=
  match i.val with
  | 0=>.integerBinary .add false .w64 34 (.register 34) (.immediate (.bits 64 32))
  | 1=>.integerBinary .add false .w64 35 (.register 35) (.immediate (.bits 64 32))
  | 2=>.integerBinary .add false .w32 20 (.register 20) (.immediate (.bits 32 16))
  | _=>.branch 75
def tailDst (i : Fin 3) : Register := if i.val=0 then 34 else if i.val=1 then 35 else 20
def tailValue (a b : BitVec 64) (counter : Word) (i : Fin 3) : Scalar :=
  match i.val with | 0=>.bits 64 (a+32) | 1=>.bits 64 (b+32) | _=>.bits 32 (counter+16)
def tailPrefix (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (a b : BitVec 64) (counter : Word) : Nat → MachineState
  | 0=>tailBarrier p thread s
  | count+1=>
    let previous:=tailPrefix p thread s a b counter count
    if h : count<3 then previous.advance.write (tailDst ⟨count,h⟩) (tailValue a b counter ⟨count,h⟩)
    else if count=3 then {previous.advance with pc:=75}
    else previous

theorem tail_source_fetch (i : Fin 4) :
    program[86+i.val]?=some ⟨none,.scalar (tailOpcode i)⟩ := by fin_cases i <;> rfl

private theorem bits32_exact (value : BitVec 32) :
    MachineState.bits 32 (.bits 32 value)=.ok value := rfl
private theorem bits64_exact (value : BitVec 64) :
    MachineState.bits 64 (.bits 64 value)=.ok value := rfl

theorem actual_tail_barrier (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    s.evalOpcode (geometry p) thread profile (memory p) O
      (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩)=.ok (tailBarrier p thread s) := rfl

theorem actual_tail_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (a b : BitVec 64) (counter : Word)
    (ha : s.registers 34=some (.bits 64 a)) (hb : s.registers 35=some (.bits 64 b))
    (hc : s.registers 20=some (.bits 32 counter)) (i : Fin 4) :
    (tailPrefix p thread s a b counter i.val).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (tailOpcode i))=.ok (tailPrefix p thread s a b counter (i.val+1)) := by
  fin_cases i <;>
    simp [tailPrefix,tailDst,tailValue,tailOpcode,tailBarrier,MachineState.evalOpcode,
      MachineState.evalScalar,MachineState.operand,bits32_exact,bits64_exact,
      MachineState.emitKinds,MachineState.write,MachineState.advance,PTX.put,ha,hb,hc,
      IntegerWidth.bits,integerBinary,MachineState.chooseInteger,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem tail_prefix_control (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (a b : BitVec 64) (counter : Word) (count : Nat) (hc : count≤4) :
    (tailPrefix p thread s a b counter count).status=s.status ∧
    (tailPrefix p thread s a b counter count).instruction=s.instruction+1+count ∧
    (tailPrefix p thread s a b counter count).query=s.query ∧
    (count<4 → (tailPrefix p thread s a b counter count).pc=s.pc+1+count) := by
  have casesCount : count=0 ∨ count=1 ∨ count=2 ∨ count=3 ∨ count=4 := by omega
  rcases casesCount with rfl | rfl | rfl | rfl | rfl <;> simp [tailPrefix,tailBarrier,tailDst,MachineState.emitKinds,
    MachineState.write,MachineState.advance]
  all_goals omega

theorem actual_loop_tail (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (index : Nat) (s : MachineState)
    (a b : BitVec 64) (counter : Word)
    (hstart : runState p profile thread O index=s) (hpc : s.pc=85) (hs : s.status=.running)
    (ha : s.registers 34=some (.bits 64 a)) (hb : s.registers 35=some (.bits 64 b))
    (hc : s.registers 20=some (.bits 32 counter)) :
    runState p profile thread O (index+5)=tailPrefix p thread s a b counter 4 := by
  have first:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O index
    s (tailBarrier p thread s) (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩)
    hstart hs (by rw [hpc];rfl) (actual_tail_barrier p profile thread O s)
  have hist : ∀ count,count≤4 →
      runState p profile thread O (index+1+count)=tailPrefix p thread s a b counter count := by
    intro count bound
    induction count with
    | zero=>exact first
    | succ count ih=>
      let i : Fin 4:=⟨count,by omega⟩
      have frame:=tail_prefix_control p thread s a b counter count (by omega)
      exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (index+1+count)
        _ _ (.scalar (tailOpcode i)) (ih (by omega)) (frame.1.trans hs)
        (by rw [frame.2.2.2 (by omega),hpc];exact tail_source_fetch i)
        (actual_tail_step p profile thread O s a b counter ha hb hc i)
  exact hist 4 (by decide)

theorem tail_result_registers (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (a b : BitVec 64) (counter : Word) :
    (tailPrefix p thread s a b counter 4).pc=75 ∧
    (tailPrefix p thread s a b counter 4).registers 34=some (.bits 64 (a+32)) ∧
    (tailPrefix p thread s a b counter 4).registers 35=some (.bits 64 (b+32)) ∧
    (tailPrefix p thread s a b counter 4).registers 20=some (.bits 32 (counter+16)) ∧
    ∀ i : Fin 4,(tailPrefix p thread s a b counter 4).registers (mmaInstruction.destination i)=
      s.registers (mmaInstruction.destination i) := by
  simp [tailPrefix,tailDst,tailValue,tailBarrier,MachineState.emitKinds,MachineState.write,
    MachineState.advance,PTX.put]
  intro i;fin_cases i <;> simp [mmaInstruction,tailPrefix,tailDst,tailValue,tailBarrier,
    MachineState.emitKinds,MachineState.write,MachineState.advance,PTX.put]

#print axioms actual_loop_tail
#print axioms tail_result_registers
end AmpereTiledMatmul
