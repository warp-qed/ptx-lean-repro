import Kernels.HopperMatmul.ComputeCompletionEventsProof
import Common.PTX.TmaProgramEventRules
import Common.PTX.WgmmaInputShapeRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- These actual control targets are needed for the early/late base-path cut.
This test is a proof projection, not an admission or consistency condition. -/
def forbiddenControlKind : EventKind SymbolicByte → Bool
  | .fence .. | .asyncWait ..=>true
  | _=>false

def EarlyControlEvent (cut : Nat) (event : Event SymbolicByte) : Prop:=
  ∀ (point : ProgramPoint) (kind : EventKind SymbolicByte),
    event=⟨.program point,kind⟩ → forbiddenControlKind kind=true → cut≤point.instruction

def EarlyControlState (cut : Nat) (state : MachineState) : Prop:=
  ∀ event∈state.events,EarlyControlEvent cut event

theorem early_control_nonblocked (cut : Nat) (event : Event SymbolicByte)
    (other : forbiddenControlKind event.kind=false) : EarlyControlEvent cut event:=by
  intro point kind equal blocked
  rw [equal] at other
  rw [other] at blocked
  cases blocked

theorem early_control_of_events_equal (cut : Nat) (first last : MachineState)
    (equal : last.events=first.events) (property : EarlyControlState cut first) : EarlyControlState cut last:=by
  simpa only [EarlyControlState,equal] using property

theorem early_control_emit_kinds (cut : Nat) (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (kinds : List (EventKind SymbolicByte))
    (property : EarlyControlState cut state)
    (new : ∀ kind∈kinds,forbiddenControlKind kind=true → cut≤state.instruction) :
    EarlyControlState cut (state.emitKinds (geometry p) thread kinds):=by
  intro event member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old
  · obtain ⟨⟨kind,slot⟩,inKinds,rfl⟩:=List.mem_map.mp fresh
    intro point target equal blocked
    simp only [Event.mk.injEq,EventOrigin.program.injEq] at equal
    rcases equal with ⟨points,kindsEq⟩
    cases points
    cases kindsEq
    exact new kind (List.fst_mem_of_mem_zipIdx inKinds) blocked

theorem early_control_after_tma (cut : Nat) (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (spec : Tma2DInstruction) (state next : MachineState)
    (property : EarlyControlState cut state)
    (success : state.evalTma2D (geometry p) thread (memory p) O spec=.ok next) : EarlyControlState cut next:=by
  intro event member point kind equal blocked
  have origin : event.origin=.program point:=by rw [equal]
  rcases MachineState.evalTma2D_program_events state next (geometry p) thread (memory p) O spec
      success event member point origin with old | ⟨record,kindEq⟩
  · exact property event old point kind equal blocked
  · exact False.elim (by
      have other : forbiddenControlKind event.kind=false:=by rw [kindEq];rfl
      rw [equal] at other
      rw [other] at blocked
      cases blocked)

theorem early_control_after_multiply (cut : Nat) (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (property : EarlyControlState cut state)
    (valid : data.Valid state next (geometry p) thread (memory p) O) : EarlyControlState cut next:=by
  intro event member point kind equal blocked
  have origin : event.origin=.program point:=by rw [equal]
  rcases data.program_events state next (geometry p) thread (memory p) O valid event member point origin
      with old | operation | issue
  · exact property event old point kind equal blocked
  · exact early_control_nonblocked cut event (by rw [operation];rfl) point kind equal blocked
  · exact early_control_nonblocked cut event (by rw [issue];rfl) point kind equal blocked

#print axioms early_control_nonblocked
#print axioms early_control_of_events_equal
#print axioms early_control_emit_kinds
#print axioms early_control_after_tma
#print axioms early_control_after_multiply
end HopperMatmul.DescriptorBootstrap
