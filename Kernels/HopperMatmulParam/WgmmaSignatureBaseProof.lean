import Kernels.HopperMatmulParam.ComputeRequiredWaitProof
import Common.Proof.Execution.Collectives.WgmmaInputShapeRules
import Common.Proof.Execution.Collectives.TmaProgramEventRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Static signature of records actually produced by this application.
This is a proved event invariant, not an added consistency constraint. -/
def WgmmaSignature (event : Event SymbolicByte) : Prop :=
  ∀ (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n),
    event=⟨.program point,.wgmmaIssue n record⟩ →
      n=0 ∧ record.accumulatorRegisters=[30,31,32,33] ∧ record.fragmentRegisters=[]

def SignatureState (state : MachineState) : Prop :=
  ∀ event∈state.events,WgmmaSignature event

def isWgmmaKind : EventKind SymbolicByte → Bool
  | .wgmmaIssue ..=>true | _=>false

theorem signature_nonissue (event : Event SymbolicByte) (other : isWgmmaKind event.kind=false) :
    WgmmaSignature event := by
  intro point n record equal
  rw [equal] at other
  cases other

theorem signature_of_events_equal (first last : MachineState) (equal : last.events=first.events)
    (signature : SignatureState first) : SignatureState last := by
  rw [SignatureState,equal]
  exact signature

theorem signature_emit_kinds (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (kinds : List (EventKind SymbolicByte)) (signature : SignatureState state)
    (other : ∀ kind∈kinds,isWgmmaKind kind=false) :
    SignatureState (state.emitKinds (geometry p) thread kinds) := by
  intro event member
  rcases List.mem_append.mp member with old | fresh
  · exact signature event old
  · obtain ⟨⟨kind,slot⟩,inKinds,rfl⟩:=List.mem_map.mp fresh
    apply signature_nonissue
    exact other kind (List.fst_mem_of_mem_zipIdx inKinds)

theorem signature_after_tma (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (spec : Tma2DInstruction) (state next : MachineState)
    (signature : SignatureState state) (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    SignatureState next := by
  intro event member point n record equal
  have origin : event.origin=.program point := by rw [equal]
  rcases MachineState.evalTma2D_program_events state next (geometry p) thread (memory p initial) O spec
      success event member point origin with old | ⟨issue,kind⟩
  · exact signature event old point n record equal
  · rw [equal] at kind
    cases kind

theorem signature_multiply_operation (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    WgmmaSignature (data.operation state (geometry p) thread) := by
  intro point n record equal
  have kindEq:=congrArg Event.kind equal
  change EventKind.wgmmaIssue multiplySpec.n (data.record state)=EventKind.wgmmaIssue n record at kindEq
  simp only [EventKind.wgmmaIssue.injEq] at kindEq
  obtain ⟨shape,records⟩:=kindEq
  cases shape
  have recordEq : data.record state=record := eq_of_heq records
  rw [←recordEq]
  refine ⟨rfl,rfl,?_⟩
  exact data.fragment_registers state next (geometry p) thread (memory p initial) O valid

theorem signature_after_multiply (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (signature : SignatureState state)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    SignatureState next := by
  intro event member point n record equal
  have origin : event.origin=.program point := by rw [equal]
  rcases data.program_events state next (geometry p) thread (memory p initial) O valid event member point origin
      with old | operation | issue
  · exact signature event old point n record equal
  · exact signature_multiply_operation p initial thread O state next data valid point n record (operation.symm.trans equal)
  · rw [issue] at equal
    cases equal

#print axioms signature_nonissue
#print axioms signature_of_events_equal
#print axioms signature_emit_kinds
#print axioms signature_after_tma
#print axioms signature_multiply_operation
#print axioms signature_after_multiply
end HopperMatmulParam
