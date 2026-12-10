import Kernels.MoEExperts.NonvacuityProof
import Common.PTX.Composition.ProtocolView

namespace MoEExperts
open PTX.Model
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768

/-- Every actual canonical event retains this launch's origin. This is a
derived provenance fact for the existential candidate,not an input filter. -/
theorem witness_event_launch (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (found : ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).event? id=some event) :
    event.origin.owningLaunch=(geometry p).launch := by
  rcases witness_event_partition p profile initial routes inputs weights pre rf co sc id event found with
      rfl | ⟨thread,member⟩ | rfl | ⟨site,_,rfl⟩
  · rfl
  · obtain ⟨point,origin⟩:=data_event_origin_program p thread _ event member
    have program : event.programPoint=some point := by
      simp [Event.programPoint,origin,EventOrigin.programPoint]
    have owner:=(data_events_program_owner p thread _ event member point program).1
    rw [origin]
    change point.thread.launch=(geometry p).launch
    exact (congrArg ThreadId.launch owner).trans (LaunchGeometry.threadId_launch (geometry p) thread)
  · rfl
  · rfl

#print axioms witness_event_launch
end MoEExperts
