import Kernels.HopperMatmulParam.ComputeRegisterSafeProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

abbrev WgmmaIssueProperty :=
  (point : ProgramPoint) → (n : WgmmaN) → WgmmaIssueRecord n → Prop

/-- A proof-only event invariant; never part of the interpreter or Consistent. -/
def WgmmaEventProperty (P : WgmmaIssueProperty) (event : Event SymbolicByte) : Prop :=
  ∀ (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n),
    event=⟨.program point,.wgmmaIssue n record⟩ → P point n record

def WgmmaPropertyState (P : WgmmaIssueProperty) (state : MachineState) : Prop :=
  ∀ event∈state.events,WgmmaEventProperty P event

variable {P : WgmmaIssueProperty}

theorem issue_property_nonissue (event : Event SymbolicByte) (other : isWgmmaKind event.kind=false) :
    WgmmaEventProperty P event := by
  intro point n record equal
  rw [equal] at other
  cases other

theorem issue_property_of_events_equal (first last : MachineState) (equal : last.events=first.events)
    (issue_property : WgmmaPropertyState P first) : WgmmaPropertyState P last := by
  rw [WgmmaPropertyState,equal]
  exact issue_property

theorem issue_property_emit_kinds (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (kinds : List (EventKind SymbolicByte)) (issue_property : WgmmaPropertyState P state)
    (other : ∀ kind∈kinds,isWgmmaKind kind=false) :
    WgmmaPropertyState P (state.emitKinds (geometry p) thread kinds) := by
  intro event member
  rcases List.mem_append.mp member with old | fresh
  · exact issue_property event old
  · obtain ⟨⟨kind,slot⟩,inKinds,rfl⟩:=List.mem_map.mp fresh
    apply issue_property_nonissue
    exact other kind (List.fst_mem_of_mem_zipIdx inKinds)

theorem issue_property_after_tma (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (spec : Tma2DInstruction) (state next : MachineState)
    (issue_property : WgmmaPropertyState P state) (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    WgmmaPropertyState P next := by
  intro event member point n record equal
  have origin : event.origin=.program point := by rw [equal]
  rcases MachineState.evalTma2D_program_events state next (geometry p) thread (memory p initial) O spec
      success event member point origin with old | ⟨issue,kind⟩
  · exact issue_property event old point n record equal
  · rw [equal] at kind
    cases kind

theorem issue_property_multiply_operation (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O)
    (satisfied : P ⟨(geometry p).threadId thread,state.instruction,0,0⟩ multiplySpec.n (data.record state)) :
    WgmmaEventProperty P (data.operation state (geometry p) thread) := by
  intro point n record equal
  have pointEq : (⟨(geometry p).threadId thread,state.instruction,0,0⟩ : ProgramPoint)=point := by
    exact EventOrigin.program.inj (congrArg Event.origin equal)
  cases pointEq
  have kindEq:=congrArg Event.kind equal
  change EventKind.wgmmaIssue multiplySpec.n (data.record state)=EventKind.wgmmaIssue n record at kindEq
  simp only [EventKind.wgmmaIssue.injEq] at kindEq
  obtain ⟨shape,records⟩:=kindEq
  cases shape
  have recordEq : data.record state=record := eq_of_heq records
  rw [←recordEq]
  exact satisfied

theorem issue_property_after_multiply (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (issue_property : WgmmaPropertyState P state)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O)
    (satisfied : P ⟨(geometry p).threadId thread,state.instruction,0,0⟩ multiplySpec.n (data.record state)) :
    WgmmaPropertyState P next := by
  intro event member point n record equal
  have origin : event.origin=.program point := by rw [equal]
  rcases data.program_events state next (geometry p) thread (memory p initial) O valid event member point origin
      with old | operation | issue
  · exact issue_property event old point n record equal
  · exact issue_property_multiply_operation p initial thread O state next data valid satisfied point n record (operation.symm.trans equal)
  · rw [issue] at equal
    cases equal

#print axioms issue_property_nonissue
#print axioms issue_property_of_events_equal
#print axioms issue_property_emit_kinds
#print axioms issue_property_after_tma
#print axioms issue_property_multiply_operation
#print axioms issue_property_after_multiply
end HopperMatmulParam
