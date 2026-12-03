import Kernels.AmpereTiledMatmul.LoopGuardProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def outputLaneRow (p : Params) (t : ThreadCoord (geometry p)) : Word :=
  integerShift false false (laneWord p t) 2
def outputLaneColumn (p : Params) (t : ThreadCoord (geometry p)) : Word :=
  integerShift true false (laneWord p t &&& 3) 1
def outputRowElements (p : Params) (t : ThreadCoord (geometry p)) (n : Word) : BitVec 64 :=
  (tileRowWord p t n+(outputLaneRow p t).setWidth 64)*n.setWidth 64
def outputColumnElements (p : Params) (t : ThreadCoord (geometry p)) (n : Word) : BitVec 64 :=
  tileColWord p t n+(outputLaneColumn p t).setWidth 64
def outputFirstAddress (p : Params) (t : ThreadCoord (geometry p)) (n : Word)
    (c : BitVec 64) : BitVec 64 :=
  c+integerShift true false (outputRowElements p t n+outputColumnElements p t n) 2
def outputSecondAddress (p : Params) (t : ThreadCoord (geometry p)) (n : Word)
    (c : BitVec 64) : BitVec 64 :=
  outputFirstAddress p t n c+integerShift true false (n.setWidth 64) 5

def outputAddressOpcode (i : Fin 14) : ScalarOpcode :=
  match i.val with
  | 0=>.shift false false .w32 21 (.register 7) (.immediate (.bits 32 2))
  | 1=>.integerConvert ⟨false,.w32,false,.w64⟩ 37 (.register 21)
  | 2=>.integerBinary .add false .w64 37 (.register 31) (.register 37)
  | 3=>.integerConvert ⟨false,.w32,false,.w64⟩ 38 (.register 2)
  | 4=>.product .low false .w64 37 (.register 37) (.register 38)
  | 5=>.integerBinary .bitAnd false .w32 21 (.register 7) (.immediate (.bits 32 3))
  | 6=>.shift true false .w32 21 (.register 21) (.immediate (.bits 32 1))
  | 7=>.integerConvert ⟨false,.w32,false,.w64⟩ 39 (.register 21)
  | 8=>.integerBinary .add false .w64 39 (.register 32) (.register 39)
  | 9=>.integerBinary .add false .w64 37 (.register 37) (.register 39)
  | 10=>.shift true false .w64 37 (.register 37) (.immediate (.bits 32 2))
  | 11=>.integerBinary .add false .w64 37 (.register 27) (.register 37)
  | 12=>.shift true false .w64 38 (.register 38) (.immediate (.bits 32 5))
  | _=>.integerBinary .add false .w64 38 (.register 37) (.register 38)
def outputAddressDst (i : Fin 14) : Register :=
  match i.val with | 0 | 5 | 6=>21 | 3 | 12 | 13=>38 | 7 | 8=>39 | _=>37
def outputAddressValue (p : Params) (t : ThreadCoord (geometry p)) (n : Word)
    (c : BitVec 64) (i : Fin 14) : Scalar :=
  match i.val with
  | 0=>.bits 32 (outputLaneRow p t)
  | 1=>.bits 64 ((outputLaneRow p t).setWidth 64)
  | 2=>.bits 64 (tileRowWord p t n+(outputLaneRow p t).setWidth 64)
  | 3=>.bits 64 (n.setWidth 64)
  | 4=>.bits 64 (outputRowElements p t n)
  | 5=>.bits 32 (laneWord p t &&& 3)
  | 6=>.bits 32 (outputLaneColumn p t)
  | 7=>.bits 64 ((outputLaneColumn p t).setWidth 64)
  | 8=>.bits 64 (outputColumnElements p t n)
  | 9=>.bits 64 (outputRowElements p t n+outputColumnElements p t n)
  | 10=>.bits 64 (integerShift true false (outputRowElements p t n+outputColumnElements p t n) 2)
  | 11=>.bits 64 (outputFirstAddress p t n c)
  | 12=>.bits 64 (integerShift true false (n.setWidth 64) 5)
  | _=>.bits 64 (outputSecondAddress p t n c)

def outputAddressPrefix (p : Params) (t : ThreadCoord (geometry p)) (n : Word)
    (c : BitVec 64) (s : MachineState) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=outputAddressPrefix p t n c s count
    if h : count<14 then
      previous.advance.write (outputAddressDst ⟨count,h⟩) (outputAddressValue p t n c ⟨count,h⟩)
    else previous

theorem output_address_source_fetch (i : Fin 14) :
    program[90+i.val]?=some ⟨none,.scalar (outputAddressOpcode i)⟩ := by
  fin_cases i <;> rfl

structure OutputAddressRegisters (p : Params) (t : ThreadCoord (geometry p)) (n : Word)
    (c : BitVec 64) (s : MachineState) : Prop where
  lane : s.registers 7=some (.bits 32 (laneWord p t))
  row : s.registers 31=some (.bits 64 (tileRowWord p t n))
  column : s.registers 32=some (.bits 64 (tileColWord p t n))
  columns : s.registers 2=some (.bits 32 n)
  destination : s.registers 27=some (.bits 64 c)

private theorem output_bits32 (value : BitVec 32) :
    MachineState.bits 32 (.bits 32 value)=.ok value := rfl
private theorem output_bits64 (value : BitVec 64) :
    MachineState.bits 64 (.bits 64 value)=.ok value := rfl

theorem actual_output_address_step (p : Params) (profile : MachineProfile)
    (t : ThreadCoord (geometry p)) (O : Oracle) (n : Word) (c : BitVec 64)
    (s : MachineState) (regs : OutputAddressRegisters p t n c s) (i : Fin 14) :
    (outputAddressPrefix p t n c s i.val).evalOpcode (geometry p) t profile (memory p) O
      (.scalar (outputAddressOpcode i))=.ok (outputAddressPrefix p t n c s (i.val+1)) := by
  fin_cases i <;>
    simp [outputAddressPrefix,outputAddressOpcode,outputAddressDst,outputAddressValue,
      outputLaneRow,outputLaneColumn,outputRowElements,outputColumnElements,
      outputFirstAddress,outputSecondAddress,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.readMoveOperand,
      output_bits32,output_bits64,MachineState.write,MachineState.advance,PTX.put,
      regs.lane,regs.row,regs.column,regs.columns,regs.destination,
      IntegerWidth.bits,IntegerConversion.apply,integerBinary,MachineState.chooseInteger,
      MachineState.productBits,MachineState.productWidth,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem output_address_frame (p : Params) (t : ThreadCoord (geometry p)) (n : Word)
    (c : BitVec 64) (s : MachineState) (count : Nat) (bound : count≤14) :
    (outputAddressPrefix p t n c s count).pc=s.pc+count ∧
    (outputAddressPrefix p t n c s count).status=s.status ∧
    (outputAddressPrefix p t n c s count).query=s.query ∧
    (outputAddressPrefix p t n c s count).instruction=s.instruction+count ∧
    (outputAddressPrefix p t n c s count).events=s.events := by
  induction count with
  | zero=>simp [outputAddressPrefix]
  | succ count ih=>
    obtain ⟨pc,status,query,clock,events⟩:=ih (by omega)
    have active : count<14 := by omega
    simp only [outputAddressPrefix,active,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,status,query,by omega,events⟩

theorem actual_output_addresses (p : Params) (profile : MachineProfile)
    (t : ThreadCoord (geometry p)) (O : Oracle) (index : Nat) (n : Word) (c : BitVec 64)
    (s : MachineState) (regs : OutputAddressRegisters p t n c s)
    (hstart : runState p profile t O index=s) (hpc : s.pc=90) (hs : s.status=.running) :
    ∀ count,count≤14 → runState p profile t O (index+count)=outputAddressPrefix p t n c s count := by
  intro count bound
  induction count with
  | zero=>exact hstart
  | succ count ih=>
    let i : Fin 14:=⟨count,by omega⟩
    have f:=output_address_frame p t n c s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) t profile (memory p) O (index+count)
      _ _ (.scalar (outputAddressOpcode i)) (ih (by omega)) (f.2.1.trans hs)
      (by rw [f.1,hpc];exact output_address_source_fetch i)
      (actual_output_address_step p profile t O n c s regs i)

theorem output_address_results (p : Params) (t : ThreadCoord (geometry p)) (n : Word)
    (c : BitVec 64) (s : MachineState) :
    (outputAddressPrefix p t n c s 14).registers 37=some (.bits 64 (outputFirstAddress p t n c)) ∧
    (outputAddressPrefix p t n c s 14).registers 38=some (.bits 64 (outputSecondAddress p t n c)) := by
  simp [outputAddressPrefix,outputAddressDst,outputAddressValue,MachineState.write,
    MachineState.advance,PTX.put]

#print axioms output_address_source_fetch
#print axioms actual_output_address_step
#print axioms output_address_frame
#print axioms actual_output_addresses
#print axioms output_address_results
end AmpereTiledMatmul
