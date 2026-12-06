import Kernels.HopperMatmulParam.PollLoopProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def descriptorStage (counter : BitVec 32) : BitVec 64 := (stageWord counter).setWidth 64
def descriptorAOffset (counter : BitVec 32) : BitVec 64 := descriptorStage counter*128
def descriptorAWord (counter : BitVec 32) : BitVec 64 :=
  descriptorAOffset counter+0xC000001000010000
def descriptorBOffset (counter : BitVec 32) : BitVec 64 := descriptorStage counter*16
def descriptorBWord (counter : BitVec 32) : BitVec 64 :=
  descriptorBOffset counter+0xC000001000010100

def descriptorDst (i : Fin 5) : Register :=
  match i.val with | 0=>25 | 1 | 2=>23 | _=>24
def descriptorValue (counter : BitVec 32) (i : Fin 5) : Scalar :=
  .bits 64 (match i.val with
    | 0=>descriptorStage counter | 1=>descriptorAOffset counter
    | 2=>descriptorAWord counter | 3=>descriptorBOffset counter | _=>descriptorBWord counter)
def descriptorOpcode (i : Fin 5) : ScalarOpcode :=
  match i.val with
  | 0=>.integerConvert ⟨false,.w32,false,.w64⟩ 25 (.register 8)
  | 1=>.product .low false .w64 23 (.register 25) (.immediate (.bits 64 128))
  | 2=>.integerBinary .add false .w64 23 (.register 23) (.immediate (.bits 64 0xC000001000010000))
  | 3=>.product .low false .w64 24 (.register 25) (.immediate (.bits 64 16))
  | _=>.integerBinary .add false .w64 24 (.register 24) (.immediate (.bits 64 0xC000001000010100))
def descriptorPrefix (counter : BitVec 32) (s : MachineState) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=descriptorPrefix counter s count
    if bound : count<5 then
      previous.advance.write (descriptorDst ⟨count,bound⟩) (descriptorValue counter ⟨count,bound⟩)
    else previous

theorem descriptor_source_fetch (i : Fin 5) :
    program[34+i.val]?=some ⟨none,.scalar (descriptorOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_descriptor_step (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32)
    (s : MachineState) (i : Fin 5) (stage : s.registers 8=some (.bits 32 (stageWord counter))) :
    (descriptorPrefix counter s i.val).evalOpcode (geometry p) thread profile (memory p initial) O
      (.scalar (descriptorOpcode i))=.ok (descriptorPrefix counter s (i.val+1)) := by
  fin_cases i <;>
    simp [descriptorPrefix,descriptorOpcode,descriptorValue,descriptorDst,
      descriptorStage,descriptorAOffset,descriptorAWord,descriptorBOffset,descriptorBWord,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.readMoveOperand,
      MachineState.operand,MachineState.bits,MachineState.write,MachineState.advance,
      MachineState.productWidth,MachineState.productBits,IntegerConversion.apply,
      PTX.put,IntegerWidth.bits,stage,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem descriptor_frame (counter : BitVec 32) (s : MachineState) (count : Nat) (bound : count≤5) :
    (descriptorPrefix counter s count).pc=s.pc+count ∧
    (descriptorPrefix counter s count).status=s.status ∧
    (descriptorPrefix counter s count).query=s.query ∧
    (descriptorPrefix counter s count).instruction=s.instruction+count ∧
    (descriptorPrefix counter s count).events=s.events := by
  induction count with
  | zero=>exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ count ih=>
    obtain ⟨hp,hs,hq,hi,he⟩:=ih (by omega)
    have lt : count<5:=by omega
    simp only [descriptorPrefix,lt,reduceDIte,MachineState.advance,MachineState.write]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem run_descriptor_control (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32)
    (s : MachineState) (index : Nat) (pc : s.pc=34) (running : s.status=.running)
    (stage : s.registers 8=some (.bits 32 (stageWord counter)))
    (reached : runState p profile initial thread O index=s) :
    ∀ count,count≤5 → runState p profile initial thread O (index+count)=descriptorPrefix counter s count := by
  intro count bound
  induction count with
  | zero=>simpa only [Nat.add_zero,descriptorPrefix] using reached
  | succ count ih=>
    let i : Fin 5:=⟨count,by omega⟩
    have frame:=descriptor_frame counter s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+count)
      (descriptorPrefix counter s count) (descriptorPrefix counter s (count+1))
      (.scalar (descriptorOpcode i)) (ih (by omega)) (frame.2.1.trans running)
      (by rw [frame.1,pc];exact descriptor_source_fetch i)
      (actual_descriptor_step p initial profile thread O counter s i stage)

theorem descriptor_registers (counter : BitVec 32) (s : MachineState) :
    (descriptorPrefix counter s 5).registers 23=some (.bits 64 (descriptorAWord counter)) ∧
    (descriptorPrefix counter s 5).registers 24=some (.bits 64 (descriptorBWord counter)) := by
  simp [descriptorPrefix,descriptorDst,descriptorValue,MachineState.write,MachineState.advance,PTX.put]

theorem actual_descriptor_words (counter : BitVec 32) :
    descriptorAWord counter=(tileDescriptor (aBufferStart (stageIndex counter))).raw ∧
    descriptorBWord counter=(tileDescriptor (bBufferStart (stageIndex counter))).raw := by
  rcases stage_word_cases counter with h | h
  · have index : stageIndex counter=(0:Fin 2) := by
      apply Fin.ext
      change counter.toNat%2=0
      rw [←stage_word_nat counter,h]
      rfl
    unfold descriptorAWord descriptorAOffset descriptorBWord descriptorBOffset descriptorStage
    rw [h,index]
    exact ⟨rfl,rfl⟩
  · have index : stageIndex counter=(1:Fin 2) := by
      apply Fin.ext
      change counter.toNat%2=1
      rw [←stage_word_nat counter,h]
      rfl
    unfold descriptorAWord descriptorAOffset descriptorBWord descriptorBOffset descriptorStage
    rw [h,index]
    exact ⟨rfl,rfl⟩

theorem descriptor_register_frame (counter : BitVec 32) (s : MachineState)
    (register : Register) (notA : register≠23) (notB : register≠24) (notTemp : register≠25) :
    (descriptorPrefix counter s 5).registers register=s.registers register := by
  simp [descriptorPrefix,descriptorDst,descriptorValue,MachineState.write,MachineState.advance,
    PTX.put,notA,notB,notTemp]

#print axioms descriptor_source_fetch
#print axioms actual_descriptor_step
#print axioms descriptor_frame
#print axioms run_descriptor_control
#print axioms descriptor_registers
#print axioms actual_descriptor_words
#print axioms descriptor_register_frame
end HopperMatmulParam
