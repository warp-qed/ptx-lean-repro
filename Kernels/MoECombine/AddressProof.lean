import Kernels.MoECombine.CoordinateRunRules
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def addressDst (i : Fin 7) : Register :=
  match i.val with | 0=>35 | 1=>36 | 2=>35 | 3=>35 | 4=>37 | 5=>38 | _=>39
def rowProduct (r h : BitVec 32) : BitVec 64 := integerWideProduct false r h
def elementOffset (r c h : BitVec 32) : BitVec 64 := rowProduct r h+c.setWidth 64
def byteOffset (r c h : BitVec 32) : BitVec 64 := integerShift true false (elementOffset r c h) 2
def addressValue (r c h : BitVec 32) (a b y : BitVec 64) (i : Fin 7) : Scalar :=
  match i.val with
  | 0=>.bits 64 (rowProduct r h)
  | 1=>.bits 64 (c.setWidth 64)
  | 2=>.bits 64 (elementOffset r c h)
  | 3=>.bits 64 (byteOffset r c h)
  | 4=>.bits 64 (a+byteOffset r c h)
  | 5=>.bits 64 (b+byteOffset r c h)
  | _=>.bits 64 (y+byteOffset r c h)
def addressOpcode (i : Fin 7) : ScalarOpcode :=
  match i.val with
  | 0=>.product .wide false .w32 35 (.register 11) (.register 3)
  | 1=>.integerConvert ⟨false,.w32,false,.w64⟩ 36 (.register 7)
  | 2=>.integerBinary .add false .w64 35 (.register 35) (.register 36)
  | 3=>.shift true false .w64 35 (.register 35) (.immediate (.bits 32 2))
  | 4=>.integerBinary .add false .w64 37 (.register 32) (.register 35)
  | 5=>.integerBinary .add false .w64 38 (.register 33) (.register 35)
  | _=>.integerBinary .add false .w64 39 (.register 34) (.register 35)
def addressPrefix (s : MachineState) (r c h : BitVec 32) (a b y : BitVec 64) : Nat → MachineState
  | 0=>s
  | n+1=>
    let previous:=addressPrefix s r c h a b y n
    if bound : n<7 then previous.advance.write (addressDst ⟨n,bound⟩)
      (addressValue r c h a b y ⟨n,bound⟩) else previous

theorem address_source_fetch (i : Fin 7) :
    program[17+i.val]?=some ⟨none,.scalar (addressOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_address_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (r c h : BitVec 32) (a b y : BitVec 64) (i : Fin 7)
    (hr : s.registers 11=some (.bits 32 r)) (hc : s.registers 7=some (.bits 32 c))
    (hh : s.registers 3=some (.bits 32 h))
    (ha : s.registers 32=some (.bits 64 a)) (hb : s.registers 33=some (.bits 64 b))
    (hy : s.registers 34=some (.bits 64 y)) :
    (addressPrefix s r c h a b y i.val).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (addressOpcode i))=.ok (addressPrefix s r c h a b y (i.val+1)) := by
  fin_cases i <;>
    simp [addressPrefix,addressOpcode,addressDst,addressValue,rowProduct,elementOffset,byteOffset,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.readMoveOperand,
      MachineState.operand,MachineState.bits,MachineState.write,MachineState.advance,PTX.put,
      MachineState.productWidth,MachineState.productBits,IntegerWidth.bits,
      hr,hc,hh,ha,hb,hy,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem address_prefix_frame (s : MachineState) (r c h : BitVec 32) (a b y : BitVec 64)
    (count : Nat) (bound : count≤7) :
    (addressPrefix s r c h a b y count).pc=s.pc+count ∧
    (addressPrefix s r c h a b y count).status=s.status ∧
    (addressPrefix s r c h a b y count).query=s.query ∧
    (addressPrefix s r c h a b y count).instruction=s.instruction+count ∧
    (addressPrefix s r c h a b y count).events=s.events := by
  induction count with
  | zero=>simp [addressPrefix]
  | succ count ih=>
    obtain ⟨hpc,hs,hq,hi,he⟩:=ih (by omega)
    have lt : count<7:=by omega
    simp only [addressPrefix,lt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem run_address_of_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (start : Nat)
    (r c h : BitVec 32) (a b y : BitVec 64)
    (hs : s.status=.running) (hpc : s.pc=17)
    (hr : s.registers 11=some (.bits 32 r)) (hc : s.registers 7=some (.bits 32 c))
    (hh : s.registers 3=some (.bits 32 h))
    (ha : s.registers 32=some (.bits 64 a)) (hb : s.registers 33=some (.bits 64 b))
    (hy : s.registers 34=some (.bits 64 y))
    (reached : runState p profile thread O start=s) :
    ∀ count,count≤7 → runState p profile thread O (start+count)=addressPrefix s r c h a b y count := by
  intro count bound
  induction count with
  | zero=>simpa only [Nat.add_zero,addressPrefix] using reached
  | succ count ih=>
    let i : Fin 7:=⟨count,by omega⟩
    have frame:=address_prefix_frame s r c h a b y count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (start+count)
      (addressPrefix s r c h a b y count) (addressPrefix s r c h a b y (count+1))
      (.scalar (addressOpcode i)) (ih (by omega)) (frame.2.1.trans hs)
      (by rw [frame.1,hpc];exact address_source_fetch i)
      (actual_address_step p profile thread O s r c h a b y i hr hc hh ha hb hy)

theorem address_registers (s : MachineState) (r c h : BitVec 32) (a b y : BitVec 64) :
    (addressPrefix s r c h a b y 7).registers 37=some (.bits 64 (a+byteOffset r c h)) ∧
    (addressPrefix s r c h a b y 7).registers 38=some (.bits 64 (b+byteOffset r c h)) ∧
    (addressPrefix s r c h a b y 7).registers 39=some (.bits 64 (y+byteOffset r c h)) := by
  simp [addressPrefix,addressDst,addressValue,MachineState.write,MachineState.advance,PTX.put]

#print axioms address_source_fetch
#print axioms actual_address_step
#print axioms address_prefix_frame
#print axioms run_address_of_prefix
#print axioms address_registers
end MoECombine
