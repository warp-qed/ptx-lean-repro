import Kernels.MoEExperts.InitializationProof
import Common.Proof.Execution.Memory.RealMemoryRules
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def outputElement (r c h : BitVec 32) : BitVec 64 :=
  integerWideProduct false r h+c.setWidth 64
def outputOffset (r c h : BitVec 32) : BitVec 64 := integerShift true false (outputElement r c h) 2
def outputAddress (r c h : BitVec 32) (base : BitVec 64) : BitVec 64 := base+outputOffset r c h
def outputDst (i : Fin 5) : Register :=
  match i.val with | 0=>54 | 1=>55 | 2=>54 | 3=>56 | _=>57
def outputValue (r c h : BitVec 32) (base : BitVec 64) (i : Fin 5) : Scalar :=
  match i.val with
  | 0=>.bits 64 (integerWideProduct false r h)
  | 1=>.bits 64 (c.setWidth 64)
  | 2=>.bits 64 (outputElement r c h)
  | 3=>.bits 64 (outputOffset r c h)
  | _=>.bits 64 (outputAddress r c h base)
def outputOpcode (i : Fin 5) : ScalarOpcode :=
  match i.val with
  | 0=>.product .wide false .w32 54 (.register 15) (.register 7)
  | 1=>.integerConvert ⟨false,.w32,false,.w64⟩ 55 (.register 11)
  | 2=>.integerBinary .add false .w64 54 (.register 54) (.register 55)
  | 3=>.shift true false .w64 56 (.register 54) (.immediate (.bits 32 2))
  | _=>.integerBinary .add false .w64 57 (.register 46) (.register 56)
def outputPrefix (s : MachineState) (r c h : BitVec 32) (base : BitVec 64) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=outputPrefix s r c h base count
    if bound : count<5 then previous.advance.write (outputDst ⟨count,bound⟩) (outputValue r c h base ⟨count,bound⟩)
    else previous

theorem output_source_fetch (i : Fin 5) :
    program[47+i.val]?=some ⟨none,.scalar (outputOpcode i)⟩:=by
  fin_cases i <;> rfl

theorem actual_output_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (r c h : BitVec 32) (base : BitVec 64) (i : Fin 5)
    (hr : s.registers 15=some (.bits 32 r)) (hc : s.registers 11=some (.bits 32 c))
    (hh : s.registers 7=some (.bits 32 h)) (hp : s.registers 46=some (.bits 64 base)) :
    (outputPrefix s r c h base i.val).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (outputOpcode i))=.ok (outputPrefix s r c h base (i.val+1)) := by
  fin_cases i <;>
    simp [outputPrefix,outputOpcode,outputValue,outputDst,outputAddress,outputOffset,outputElement,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
      MachineState.readMoveOperand,MachineState.write,MachineState.advance,PTX.put,
      MachineState.productWidth,MachineState.productBits,IntegerWidth.bits,hr,hc,hh,hp,
      pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem output_prefix_frame (s : MachineState) (r c h : BitVec 32) (base : BitVec 64)
    (count : Nat) (bound : count≤5) :
    (outputPrefix s r c h base count).pc=s.pc+count ∧
    (outputPrefix s r c h base count).status=s.status ∧
    (outputPrefix s r c h base count).query=s.query ∧
    (outputPrefix s r c h base count).instruction=s.instruction+count ∧
    (outputPrefix s r c h base count).events=s.events := by
  induction count with
  | zero=>simp [outputPrefix]
  | succ count ih=>
    obtain ⟨hpc,hs,hq,hi,he⟩:=ih (by omega)
    have lt : count<5:=by omega
    simp only [outputPrefix,lt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem run_output_of_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (start : Nat)
    (r c h : BitVec 32) (base : BitVec 64) (pc : s.pc=47) (running : s.status=.running)
    (hr : s.registers 15=some (.bits 32 r)) (hc : s.registers 11=some (.bits 32 c))
    (hh : s.registers 7=some (.bits 32 h)) (hp : s.registers 46=some (.bits 64 base))
    (reached : runState p profile thread O start=s) :
    ∀ count,count≤5 → runState p profile thread O (start+count)=outputPrefix s r c h base count := by
  intro count bound
  induction count with
  | zero=>simpa only [Nat.add_zero,outputPrefix] using reached
  | succ count ih=>
    let i : Fin 5:=⟨count,by omega⟩
    have frame:=output_prefix_frame s r c h base count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (start+count)
      (outputPrefix s r c h base count) (outputPrefix s r c h base (count+1)) (.scalar (outputOpcode i))
      (ih (by omega)) (frame.2.1.trans running)
      (by rw [frame.1,pc];exact output_source_fetch i)
      (actual_output_step p profile thread O s r c h base i hr hc hh hp)

theorem output_prefix_registers (s : MachineState) (r c h : BitVec 32) (base : BitVec 64) :
    (outputPrefix s r c h base 5).registers 57=some (.bits 64 (outputAddress r c h base)) ∧
    (outputPrefix s r c h base 5).registers 100=s.registers 100 := by
  simp [outputPrefix,outputDst,outputValue,MachineState.write,MachineState.advance,PTX.put]

def outputStore : ScalarStore:=RealMemory.store (.register 100) ⟨.register 57,0⟩
def outputResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (write : MemoryAccess SymbolicByte) : MachineState:=RealMemory.writeResult (geometry p) thread s write
theorem output_store_source_fetch : program[52]?=some ⟨none,.store outputStore⟩:=rfl
theorem output_exit_source_fetch : program[53]?=some ⟨none,.scalar .exit⟩:=rfl

theorem successful_output_store (p : Params) (thread : ThreadCoord (geometry p)) (s next : MachineState)
    (acc : ℝ) (value : s.registers 100=some (.real .f32 acc))
    (success : s.evalStore (geometry p) thread (memory p) outputStore=.ok next) :
    ∃ (raw : BitVec 64) (write : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread outputStore.address=.ok raw ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 acc⟩ 4=.ok write ∧ next=outputResult p thread s write := by
  exact RealMemory.successful_store (geometry p) thread (memory p) s next (.register 100) ⟨.register 57,0⟩ acc
    (by simp [MachineState.operand,value]) success

#print axioms output_source_fetch
#print axioms actual_output_step
#print axioms output_prefix_frame
#print axioms run_output_of_prefix
#print axioms output_prefix_registers
#print axioms output_store_source_fetch
#print axioms output_exit_source_fetch
#print axioms successful_output_store
end MoEExperts
