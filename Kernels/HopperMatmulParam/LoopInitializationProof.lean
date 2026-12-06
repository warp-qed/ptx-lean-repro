import Kernels.HopperMatmulParam.PrefillProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def loopInitDst (i : Fin 5) : Register := if i.val=0 then 6 else 29+i.val
def loopInitValue (i : Fin 5) : Scalar :=
  if i.val=0 then .bits 32 0 else .real .f32 0
def loopInitOpcode (i : Fin 5) : ScalarOpcode :=
  if i.val=0 then .move (.unsigned .w32) 6 (.immediate (.bits 32 0))
  else .move (.float .f32) (29+i.val) (.immediate (.real .f32 0))
def loopInitPrefix (s : MachineState) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=loopInitPrefix s count
    if bound : count<5 then
      previous.advance.write (loopInitDst ⟨count,bound⟩) (loopInitValue ⟨count,bound⟩)
    else previous

theorem float_zero_source (i : Fin 4) :
    program[19+i.val]?=some ⟨none,.scalar
      (.move (.float .f32) (30+i.val) (.immediate (.real .f32 0)))⟩ := by
  let value : ℚ:=(Source.hexadecimalRealLiteral .f32 "0f00000000").toOption.get (by decide)
  have decoded : Source.hexadecimalRealLiteral .f32 "0f00000000"=
      .ok (((0:Nat):ℚ)/(2:ℚ)^149) := rfl
  have zero : value=0 := by simp [value,decoded];rfl
  let z : ℝ:=(value:ℝ)
  fin_cases i
  all_goals first
    | change (some ⟨none,.scalar (.move (.float .f32) 30 (.immediate (.real .f32 z)))⟩:
        Option Instruction)=_
    | change (some ⟨none,.scalar (.move (.float .f32) 31 (.immediate (.real .f32 z)))⟩:
        Option Instruction)=_
    | change (some ⟨none,.scalar (.move (.float .f32) 32 (.immediate (.real .f32 z)))⟩:
        Option Instruction)=_
    | change (some ⟨none,.scalar (.move (.float .f32) 33 (.immediate (.real .f32 z)))⟩:
        Option Instruction)=_
  all_goals norm_num [z,zero]

theorem loop_init_source (i : Fin 5) :
    program[18+i.val]?=some ⟨none,.scalar (loopInitOpcode i)⟩ := by
  fin_cases i
  · rfl
  · simpa [loopInitOpcode] using float_zero_source 0
  · simpa [loopInitOpcode] using float_zero_source 1
  · simpa [loopInitOpcode] using float_zero_source 2
  · simpa [loopInitOpcode] using float_zero_source 3

theorem actual_loop_init (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (i : Fin 5) :
    (loopInitPrefix s i.val).evalOpcode (geometry p) thread profile (memory p initial) O
      (.scalar (loopInitOpcode i))=.ok (loopInitPrefix s (i.val+1)) := by
  fin_cases i <;> rfl

theorem loop_init_frame (s : MachineState) (count : Nat) (bound : count≤5) :
    (loopInitPrefix s count).pc=s.pc+count ∧
    (loopInitPrefix s count).status=s.status ∧
    (loopInitPrefix s count).query=s.query ∧
    (loopInitPrefix s count).instruction=s.instruction+count ∧
    (loopInitPrefix s count).events=s.events := by
  induction count with
  | zero=>exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ count ih=>
    obtain ⟨hp,hs,hq,hi,he⟩:=ih (by omega)
    have lt : count<5:=by omega
    simp only [loopInitPrefix,lt,reduceDIte,MachineState.advance,MachineState.write]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem run_loop_initialization (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (index : Nat)
    (pc : s.pc=18) (running : s.status=.running)
    (reached : runState p profile initial thread O index=s) :
    ∀ count,count≤5 → runState p profile initial thread O (index+count)=loopInitPrefix s count := by
  intro count bound
  induction count with
  | zero=>simpa only [Nat.add_zero,loopInitPrefix] using reached
  | succ count ih=>
    let i : Fin 5:=⟨count,by omega⟩
    have frame:=loop_init_frame s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+count)
      (loopInitPrefix s count) (loopInitPrefix s (count+1)) (.scalar (loopInitOpcode i))
      (ih (by omega)) (frame.2.1.trans running)
      (by rw [frame.1,pc];exact loop_init_source i)
      (actual_loop_init p profile initial thread O s i)

theorem initial_loop_registers (s : MachineState) :
    (loopInitPrefix s 5).registers 6=some (.bits 32 0) ∧
    ∀ element : Fin 4,(loopInitPrefix s 5).registers (30+element.val)=some (.real .f32 0) := by
  constructor
  · simp [loopInitPrefix,loopInitDst,loopInitValue,MachineState.advance,MachineState.write,PTX.put]
  · intro element
    fin_cases element <;>
      simp [loopInitPrefix,loopInitDst,loopInitValue,MachineState.advance,MachineState.write,PTX.put]

#print axioms float_zero_source
#print axioms loop_init_source
#print axioms actual_loop_init
#print axioms loop_init_frame
#print axioms run_loop_initialization
#print axioms initial_loop_registers
end HopperMatmulParam
