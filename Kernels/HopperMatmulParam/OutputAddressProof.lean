import Kernels.HopperMatmulParam.LoopTraceProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

def outputWarp (tid : BitVec 32) : BitVec 32 := integerShift false false tid 5
def outputLane (tid : BitVec 32) : BitVec 32 := tid &&& 31
def outputRowLow (tid : BitVec 32) : BitVec 32 := integerShift false false (outputLane tid) 2
def outputRow (tid : BitVec 32) : BitVec 32 := outputWarp tid*16+outputRowLow tid
def outputColumnLow (tid : BitVec 32) : BitVec 32 := outputLane tid &&& 3
def outputColumn (tid : BitVec 32) : BitVec 32 := integerShift true false (outputColumnLow tid) 1
def outputFlat (tid : BitVec 32) : BitVec 32 := outputRow tid*8+outputColumn tid
def outputOffset (tid : BitVec 32) : BitVec 64 := integerWideProduct false (outputFlat tid) 4

def outputDst (i : Fin 9) : Register :=
  match i.val with | 0=>14 | 1=>15 | 2 | 3=>16 | 4 | 5=>17 | 6=>18 | _=>26
def outputValue (tid : BitVec 32) (base : BitVec 64) (i : Fin 9) : Scalar :=
  match i.val with
  | 0=>.bits 32 (outputWarp tid) | 1=>.bits 32 (outputLane tid)
  | 2=>.bits 32 (outputRowLow tid) | 3=>.bits 32 (outputRow tid)
  | 4=>.bits 32 (outputColumnLow tid) | 5=>.bits 32 (outputColumn tid)
  | 6=>.bits 32 (outputFlat tid) | 7=>.bits 64 (outputOffset tid)
  | _=>.bits 64 (base+outputOffset tid)
def outputOpcode (i : Fin 9) : ScalarOpcode :=
  match i.val with
  | 0=>.shift false false .w32 14 (.register 5) (.immediate (.bits 32 5))
  | 1=>.integerBinary .bitAnd false .w32 15 (.register 5) (.immediate (.bits 32 31))
  | 2=>.shift false false .w32 16 (.register 15) (.immediate (.bits 32 2))
  | 3=>.integerMad .low false .w32 16 (.register 14) (.immediate (.bits 32 16)) (.register 16)
  | 4=>.integerBinary .bitAnd false .w32 17 (.register 15) (.immediate (.bits 32 3))
  | 5=>.shift true false .w32 17 (.register 17) (.immediate (.bits 32 1))
  | 6=>.integerMad .low false .w32 18 (.register 16) (.immediate (.bits 32 8)) (.register 17)
  | 7=>.product .wide false .w32 26 (.register 18) (.immediate (.bits 32 4))
  | _=>.integerBinary .add false .w64 26 (.register 22) (.register 26)
def outputPrefix (tid : BitVec 32) (base : BitVec 64) (s : MachineState) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=outputPrefix tid base s count
    if bound : count<9 then
      previous.advance.write (outputDst ⟨count,bound⟩) (outputValue tid base ⟨count,bound⟩)
    else previous

theorem output_source_fetch (i : Fin 9) :
    program[54+i.val]?=some ⟨none,.scalar (outputOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_output_step (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (tid : BitVec 32) (base : BitVec 64)
    (s : MachineState) (i : Fin 9) (ht : s.registers 5=some (.bits 32 tid))
    (hb : s.registers 22=some (.bits 64 base)) :
    (outputPrefix tid base s i.val).evalOpcode (geometry p) thread profile (memory p initial) O
      (.scalar (outputOpcode i))=.ok (outputPrefix tid base s (i.val+1)) := by
  fin_cases i <;>
    simp [outputPrefix,outputOpcode,outputValue,outputDst,outputWarp,outputLane,outputRowLow,
      outputRow,outputColumnLow,outputColumn,outputFlat,outputOffset,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
      MachineState.write,MachineState.advance,MachineState.productWidth,MachineState.productBits,
      PTX.put,IntegerWidth.bits,ht,hb,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem output_frame (tid : BitVec 32) (base : BitVec 64) (s : MachineState) (count : Nat)
    (bound : count≤9) :
    (outputPrefix tid base s count).pc=s.pc+count ∧
    (outputPrefix tid base s count).status=s.status ∧
    (outputPrefix tid base s count).query=s.query ∧
    (outputPrefix tid base s count).instruction=s.instruction+count ∧
    (outputPrefix tid base s count).events=s.events := by
  induction count with
  | zero=>exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ count ih=>
    obtain ⟨hp,hs,hq,hi,he⟩:=ih (by omega)
    have lt : count<9:=by omega
    simp only [outputPrefix,lt,reduceDIte,MachineState.advance,MachineState.write]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem run_output_address (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (tid : BitVec 32) (base : BitVec 64)
    (s : MachineState) (index : Nat) (pc : s.pc=54) (running : s.status=.running)
    (ht : s.registers 5=some (.bits 32 tid)) (hb : s.registers 22=some (.bits 64 base))
    (reached : runState p profile initial thread O index=s) :
    ∀ count,count≤9 → runState p profile initial thread O (index+count)=outputPrefix tid base s count := by
  intro count bound
  induction count with
  | zero=>simpa only [Nat.add_zero,outputPrefix] using reached
  | succ count ih=>
    let i : Fin 9:=⟨count,by omega⟩
    have frame:=output_frame tid base s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+count)
      (outputPrefix tid base s count) (outputPrefix tid base s (count+1)) (.scalar (outputOpcode i))
      (ih (by omega)) (frame.2.1.trans running)
      (by rw [frame.1,pc];exact output_source_fetch i)
      (actual_output_step p initial profile thread O tid base s i ht hb)

theorem output_pointer_register (tid : BitVec 32) (base : BitVec 64) (s : MachineState) :
    (outputPrefix tid base s 9).registers 26=some (.bits 64 (base+outputOffset tid)) := by
  simp [outputPrefix,outputDst,outputValue,MachineState.write,MachineState.advance,PTX.put]

theorem output_preserves_accumulators (tid : BitVec 32) (base : BitVec 64) (s : MachineState)
    (element : Fin 4) :
    (outputPrefix tid base s 9).registers (30+element.val)=s.registers (30+element.val) := by
  fin_cases element <;>
    simp [outputPrefix,outputDst,outputValue,MachineState.write,MachineState.advance,PTX.put]

#print axioms output_source_fetch
#print axioms actual_output_step
#print axioms output_frame
#print axioms run_output_address
#print axioms output_pointer_register
#print axioms output_preserves_accumulators
end HopperMatmulParam
