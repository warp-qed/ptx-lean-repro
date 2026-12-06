import Kernels.HopperMatmulParam.LoopReadyProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def stageWord (counter : BitVec 32) : BitVec 32 := counter &&& 1
def halfWord (counter : BitVec 32) : BitVec 32 := integerShift false false counter 1
def phaseWord (counter : BitVec 32) : BitVec 32 := halfWord counter &&& 1
def aStageWord (counter : BitVec 32) : BitVec 32 := integerShift true false (stageWord counter) 11
def bStageLow (counter : BitVec 32) : BitVec 32 := integerShift true false (stageWord counter) 8
def bStageWord (counter : BitVec 32) : BitVec 32 := bStageLow counter+4096
def barrierLow (counter : BitVec 32) : BitVec 32 := integerShift true false (stageWord counter) 3
def barrierWord (counter : BitVec 32) : BitVec 32 := barrierLow counter+4608

def stageDst (i : Fin 8) : Register :=
  match i.val with | 0=>8 | 1 | 2=>7 | 3=>11 | 4 | 5=>12 | _=>13
def stageValue (counter : BitVec 32) (i : Fin 8) : Scalar :=
  .bits 32 (match i.val with
    | 0=>stageWord counter | 1=>halfWord counter | 2=>phaseWord counter
    | 3=>aStageWord counter | 4=>bStageLow counter | 5=>bStageWord counter
    | 6=>barrierLow counter | _=>barrierWord counter)
def stageOpcode (i : Fin 8) : ScalarOpcode :=
  match i.val with
  | 0=>.integerBinary .bitAnd false .w32 8 (.register 6) (.immediate (.bits 32 1))
  | 1=>.shift false false .w32 7 (.register 6) (.immediate (.bits 32 1))
  | 2=>.integerBinary .bitAnd false .w32 7 (.register 7) (.immediate (.bits 32 1))
  | 3=>.shift true false .w32 11 (.register 8) (.immediate (.bits 32 11))
  | 4=>.shift true false .w32 12 (.register 8) (.immediate (.bits 32 8))
  | 5=>.integerBinary .add false .w32 12 (.register 12) (.immediate (.bits 32 4096))
  | 6=>.shift true false .w32 13 (.register 8) (.immediate (.bits 32 3))
  | _=>.integerBinary .add false .w32 13 (.register 13) (.immediate (.bits 32 4608))
def stagePrefix (counter : BitVec 32) (s : MachineState) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=stagePrefix counter s count
    if bound : count<8 then previous.advance.write (stageDst ⟨count,bound⟩) (stageValue counter ⟨count,bound⟩)
    else previous

theorem stage_source_fetch (i : Fin 8) :
    program[24+i.val]?=some ⟨none,.scalar (stageOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_stage_step (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32)
    (s : MachineState) (i : Fin 8) (hc : s.registers 6=some (.bits 32 counter)) :
    (stagePrefix counter s i.val).evalOpcode (geometry p) thread profile (memory p initial) O
      (.scalar (stageOpcode i))=.ok (stagePrefix counter s (i.val+1)) := by
  fin_cases i <;>
    simp [stagePrefix,stageOpcode,stageValue,stageDst,stageWord,halfWord,phaseWord,
      aStageWord,bStageLow,bStageWord,barrierLow,barrierWord,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
      MachineState.write,MachineState.advance,PTX.put,IntegerWidth.bits,hc,
      pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem stage_frame (counter : BitVec 32) (s : MachineState) (count : Nat) (bound : count≤8) :
    (stagePrefix counter s count).pc=s.pc+count ∧
    (stagePrefix counter s count).status=s.status ∧
    (stagePrefix counter s count).query=s.query ∧
    (stagePrefix counter s count).instruction=s.instruction+count ∧
    (stagePrefix counter s count).events=s.events := by
  induction count with
  | zero=>exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ count ih=>
    obtain ⟨hp,hs,hq,hi,he⟩:=ih (by omega)
    have lt : count<8:=by omega
    simp only [stagePrefix,lt,reduceDIte,MachineState.advance,MachineState.write]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem run_stage_control (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32)
    (s : MachineState) (index : Nat) (pc : s.pc=24) (running : s.status=.running)
    (hc : s.registers 6=some (.bits 32 counter)) (reached : runState p profile initial thread O index=s) :
    ∀ count,count≤8 → runState p profile initial thread O (index+count)=stagePrefix counter s count := by
  intro count bound
  induction count with
  | zero=>simpa only [Nat.add_zero,stagePrefix] using reached
  | succ count ih=>
    let i : Fin 8:=⟨count,by omega⟩
    have frame:=stage_frame counter s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+count)
      (stagePrefix counter s count) (stagePrefix counter s (count+1)) (.scalar (stageOpcode i))
      (ih (by omega)) (frame.2.1.trans running)
      (by rw [frame.1,pc];exact stage_source_fetch i)
      (actual_stage_step p initial profile thread O counter s i hc)

theorem stage_registers (counter : BitVec 32) (s : MachineState) :
    (stagePrefix counter s 8).registers 8=some (.bits 32 (stageWord counter)) ∧
    (stagePrefix counter s 8).registers 7=some (.bits 32 (phaseWord counter)) ∧
    (stagePrefix counter s 8).registers 11=some (.bits 32 (aStageWord counter)) ∧
    (stagePrefix counter s 8).registers 12=some (.bits 32 (bStageWord counter)) ∧
    (stagePrefix counter s 8).registers 13=some (.bits 32 (barrierWord counter)) := by
  simp [stagePrefix,stageDst,stageValue,MachineState.write,MachineState.advance,PTX.put]

theorem stage_word_nat (counter : BitVec 32) : (stageWord counter).toNat=counter.toNat%2 := by
  simp [stageWord]

theorem phase_word_bound (counter : BitVec 32) : (phaseWord counter).toNat<2 := by
  simp only [phaseWord,BitVec.toNat_and]
  change (halfWord counter).toNat &&& 1<2
  rw [Nat.and_one_is_mod]
  exact Nat.mod_lt _ (by decide)

#print axioms stage_source_fetch
#print axioms actual_stage_step
#print axioms stage_frame
#print axioms run_stage_control
#print axioms stage_registers
#print axioms stage_word_nat
#print axioms phase_word_bound
end HopperMatmulParam
