import Kernels.MoEExperts.RouteHeaderProof
namespace MoEExperts
open PTX.Model

private theorem write_regs (state : MachineState) (dst : Register) (value : Scalar) :
    (state.write dst value).registers=PTX.put state.registers dst (some value) := rfl
private theorem advance_regs (state : MachineState) :
    state.advance.registers=state.registers := rfl
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def xRowProduct (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  integerWideProduct false (rowWord p thread) p.arena.d
def xRowBytes (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  integerShift true false (xRowProduct p thread) 2
def columnBytes (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  integerWideProduct false (colWord p thread) 4
def strideBytes (p : Params) : BitVec 64 := integerWideProduct false p.arena.h 4
def initialDst (i : Fin 7) : Register :=
  match i.val with | 0=>49 | 1=>49 | 2=>50 | 3=>51 | 4=>52 | 5=>53 | _=>18
def initialValue (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 7) : Scalar :=
  match i.val with
  | 0=>.bits 64 (xRowProduct p thread)
  | 1=>.bits 64 (xRowBytes p thread)
  | 2=>.bits 64 (p.arena.pointer 3+xRowBytes p thread)
  | 3=>.bits 64 (columnBytes p thread)
  | 4=>.bits 64 (selectedWeight p thread+columnBytes p thread)
  | 5=>.bits 64 (strideBytes p)
  | _=>.bits 32 0
def initialOpcode (i : Fin 7) : ScalarOpcode :=
  match i.val with
  | 0=>.product .wide false .w32 49 (.register 15) (.register 6)
  | 1=>.shift true false .w64 49 (.register 49) (.immediate (.bits 32 2))
  | 2=>.integerBinary .add false .w64 50 (.register 40) (.register 49)
  | 3=>.product .wide false .w32 51 (.register 11) (.immediate (.bits 32 4))
  | 4=>.integerBinary .add false .w64 52 (.register 45) (.register 51)
  | 5=>.product .wide false .w32 53 (.register 7) (.immediate (.bits 32 4))
  | _=>.move (.unsigned .w32) 18 (.immediate (.bits 32 0))
def initialPrefix (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=initialPrefix p thread s count
    if bound : count<7 then previous.advance.write (initialDst ⟨count,bound⟩) (initialValue p thread ⟨count,bound⟩)
    else previous

theorem initial_source_fetch (i : Fin 7) :
    program[31+i.val]?=some ⟨none,.scalar (initialOpcode i)⟩:=by
  fin_cases i <;> rfl
theorem actual_initial_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (i : Fin 7)
    (hr : s.registers 15=some (.bits 32 (rowWord p thread)))
    (hc : s.registers 11=some (.bits 32 (colWord p thread)))
    (hd : s.registers 6=some (.bits 32 p.arena.d)) (hh : s.registers 7=some (.bits 32 p.arena.h))
    (hx : s.registers 40=some (.bits 64 (p.arena.pointer 3)))
    (hw : s.registers 45=some (.bits 64 (selectedWeight p thread))) :
    (initialPrefix p thread s i.val).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (initialOpcode i))=.ok (initialPrefix p thread s (i.val+1)) := by
  fin_cases i <;>
    simp [initialPrefix,initialOpcode,initialValue,initialDst,xRowProduct,xRowBytes,columnBytes,strideBytes,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,MachineState.operand,MachineState.bits,
      MachineState.readMoveOperand,MachineState.requireType,ScalarType.accepts,
      write_regs,advance_regs,PTX.put,MachineState.productWidth,MachineState.productBits,
      IntegerWidth.bits,hr,hc,hd,hh,hx,hw,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem initial_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (count : Nat) (bound : count≤7) :
    (initialPrefix p thread s count).pc=s.pc+count ∧
    (initialPrefix p thread s count).status=s.status ∧
    (initialPrefix p thread s count).query=s.query ∧
    (initialPrefix p thread s count).instruction=s.instruction+count ∧
    (initialPrefix p thread s count).events=s.events := by
  induction count with
  | zero=>simp [initialPrefix]
  | succ count ih=>
    obtain ⟨hpc,hs,hq,hi,he⟩:=ih (by omega)
    have lt : count<7:=by omega
    simp only [initialPrefix,lt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem run_initial_of_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (start : Nat)
    (pc : s.pc=31) (running : s.status=.running)
    (hr : s.registers 15=some (.bits 32 (rowWord p thread)))
    (hc : s.registers 11=some (.bits 32 (colWord p thread)))
    (hd : s.registers 6=some (.bits 32 p.arena.d)) (hh : s.registers 7=some (.bits 32 p.arena.h))
    (hx : s.registers 40=some (.bits 64 (p.arena.pointer 3)))
    (hw : s.registers 45=some (.bits 64 (selectedWeight p thread)))
    (reached : runState p profile thread O start=s) :
    ∀ count,count≤7 → runState p profile thread O (start+count)=initialPrefix p thread s count := by
  intro count bound
  induction count with
  | zero=>simpa only [Nat.add_zero,initialPrefix] using reached
  | succ count ih=>
    let i : Fin 7:=⟨count,by omega⟩
    have frame:=initial_frame p thread s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (start+count)
      (initialPrefix p thread s count) (initialPrefix p thread s (count+1)) (.scalar (initialOpcode i))
      (ih (by omega)) (frame.2.1.trans running)
      (by rw [frame.1,pc];exact initial_source_fetch i)
      (actual_initial_step p profile thread O s i hr hc hd hh hx hw)

structure LoopInvariant (s : MachineState) (k : BitVec 32) (j : Nat)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64) : Prop where
  pc : s.pc=38
  running : s.status=.running
  counter : s.registers 18=some (.bits 32 (BitVec.ofNat 32 j))
  inner : s.registers 6=some (.bits 32 k)
  accumulator : s.registers 100=some (.real .f32 acc)
  aPointer : s.registers 50=some (.bits 64 aPtr)
  bPointer : s.registers 52=some (.bits 64 bPtr)
  stride : s.registers 53=some (.bits 64 stride)

theorem initial_loop_invariant (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (pc : s.pc=31) (running : s.status=.running)
    (hd : s.registers 6=some (.bits 32 p.arena.d)) (acc : ℝ) (ha : s.registers 100=some (.real .f32 acc)) :
    LoopInvariant (initialPrefix p thread s 7) p.arena.d 0 acc
      (p.arena.pointer 3+xRowBytes p thread) (selectedWeight p thread+columnBytes p thread) (strideBytes p) := by
  constructor <;>
    simp [initialPrefix,initialDst,initialValue,MachineState.write,MachineState.advance,PTX.put,pc,running,hd,ha]

#print axioms initial_source_fetch
#print axioms actual_initial_step
#print axioms initial_frame
#print axioms run_initial_of_prefix
#print axioms initial_loop_invariant
end MoEExperts
