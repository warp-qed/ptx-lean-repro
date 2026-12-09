import Mathlib.Tactic.FailIfNoProgress
import Common.PTX.Execution.Machine

namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
attribute [simp] integer16Type

private theorem input_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

theorem writeInputValue_frame (s next : MachineState) (source : Operand) (type : ScalarType)
    (dst : Register) (value : Scalar) (retain : Bool)
    (success : s.writeInputValue source type dst value retain=.ok next) :
    next.pc=s.pc ∧ next.instruction=s.instruction ∧ next.status=s.status ∧
      next.query=s.query ∧ next.events=s.events ∧
      ∀ register,register≠dst → next.registers register=s.registers register := by
  unfold writeInputValue at success
  repeat' first
    | contradiction
    | obtain ⟨word,hword,success⟩:=input_bind_success _ _ _ success
    | split at success
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at success
  all_goals subst next
  all_goals simp [writeInteger16,writeMemoryValue_frame,write,put]
  all_goals intro register outside same;exact False.elim (outside same)


theorem writeIntegerResult_frame (s : MachineState) (signed : Bool) {width : Nat}
    (dst : Register) (value : BitVec width) :
    (s.writeIntegerResult signed dst value).pc=s.pc ∧
    (s.writeIntegerResult signed dst value).instruction=s.instruction ∧
    (s.writeIntegerResult signed dst value).status=s.status ∧
    (s.writeIntegerResult signed dst value).events=s.events ∧
    (s.writeIntegerResult signed dst value).registers=put s.registers dst (some (.bits width value)) := by
  unfold writeIntegerResult
  split <;> simp [write]

@[simp] theorem writeIntegerResult_pc (s : MachineState) (signed : Bool) {width : Nat}
    (dst : Register) (value : BitVec width) : (s.writeIntegerResult signed dst value).pc=s.pc :=
  (writeIntegerResult_frame s signed dst value).1
@[simp] theorem writeIntegerResult_instruction (s : MachineState) (signed : Bool) {width : Nat}
    (dst : Register) (value : BitVec width) : (s.writeIntegerResult signed dst value).instruction=s.instruction :=
  (writeIntegerResult_frame s signed dst value).2.1
@[simp] theorem writeIntegerResult_status (s : MachineState) (signed : Bool) {width : Nat}
    (dst : Register) (value : BitVec width) : (s.writeIntegerResult signed dst value).status=s.status :=
  (writeIntegerResult_frame s signed dst value).2.2.1
@[simp] theorem writeIntegerResult_events (s : MachineState) (signed : Bool) {width : Nat}
    (dst : Register) (value : BitVec width) : (s.writeIntegerResult signed dst value).events=s.events :=
  (writeIntegerResult_frame s signed dst value).2.2.2.1
@[simp] theorem writeIntegerResult_registers (s : MachineState) (signed : Bool) {width : Nat}
    (dst : Register) (value : BitVec width) : (s.writeIntegerResult signed dst value).registers=
      put s.registers dst (some (.bits width value)) :=
  (writeIntegerResult_frame s signed dst value).2.2.2.2

/-- Non16 instruction types use exactly the ordinary typed register write.
This prevents unrelated kernel proofs from unfolding physical-word details. -/
theorem canonicalInteger16Word_none_of_type (type : ScalarType) (value : Scalar)
    (not16 : integer16Type type=false) : canonicalInteger16Word type value=none := by
  cases type with
  | pred=>rfl
  | float format=>rfl
  | raw width | unsigned width | signed width=>
    cases width <;> simp_all [integer16Type,canonicalInteger16Word]

@[simp] theorem writeMemoryValue_of_noninteger16 (s : MachineState) (type : ScalarType)
    (dst : Register) (value : Scalar) (not16 : integer16Type type=false) :
    s.writeMemoryValue type dst value=s.write dst value := by
  unfold writeMemoryValue
  rw [canonicalInteger16Word_none_of_type type value not16]


@[simp] theorem writeInputValue_of_noninteger16 (s : MachineState) (source : Operand)
    (type : ScalarType) (dst : Register) (value : Scalar) (retain : Bool)
    (not16 : integer16Type type=false) :
    s.writeInputValue source type dst value retain=.ok (s.write dst value) := by
  unfold writeInputValue
  rw [not16]
  simp only [Bool.false_eq_true,ite_false,pure,Except.pure]
  rw [writeMemoryValue_of_noninteger16 s type dst value not16]


#print axioms writeInputValue_frame
end PTX.Model.MachineState
