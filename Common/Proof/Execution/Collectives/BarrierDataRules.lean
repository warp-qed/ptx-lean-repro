import Common.PTX.Execution.Unified

namespace PTX.Model.MachineState

theorem full_cta_barrier_success (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (resourceOperand : Operand) (aligned : Bool)
    (h : s.evalBarrier geometry thread ⟨.sync,resourceOperand,none,aligned⟩=.ok next) :
    ∃ resource : BitVec 32,
      (s.operand geometry thread resourceOperand >>= bits 32)=.ok resource ∧
      resource.toNat<16 ∧
      next=(s.emitKinds geometry thread
        [.barrierArrive ⟨resource.toNat,none,aligned⟩,
          .barrierReturn ⟨resource.toNat,none,aligned⟩]).advance := by
  cases ho : s.operand geometry thread resourceOperand with
  | error fault=>
    simp [evalBarrier,ho,bind,Except.bind,pure,Except.pure] at h
  | ok value=>
    cases hb : bits 32 value with
    | error fault=>simp [evalBarrier,ho,hb,bind,Except.bind,pure,Except.pure] at h
    | ok resource=>
      by_cases hbound : resource.toNat≥16
      · simp [evalBarrier,ho,hb,hbound,bind,Except.bind,pure,Except.pure] at h
      · have hr : resource.toNat<16:=by omega
        have heq : (s.emitKinds geometry thread
            [.barrierArrive ⟨resource.toNat,none,aligned⟩,
              .barrierReturn ⟨resource.toNat,none,aligned⟩]).advance=next := by
          simpa [evalBarrier,ho,hb,hbound,bind,Except.bind,pure,Except.pure] using h
        exact ⟨resource,by simp [ho,hb,bind,Except.bind,pure,Except.pure],hr,heq.symm⟩

theorem full_cta_barrier_event_pair (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (resourceOperand : Operand) (aligned : Bool)
    (h : s.evalBarrier geometry thread ⟨.sync,resourceOperand,none,aligned⟩=.ok next) :
    ∃ resource : BitVec 32,resource.toNat<16 ∧
      next.events=s.events++
        [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
          .barrierArrive ⟨resource.toNat,none,aligned⟩⟩,
         ⟨.program ⟨geometry.threadId thread,s.instruction,1,1⟩,
          .barrierReturn ⟨resource.toNat,none,aligned⟩⟩] ∧
      next.query=s.query ∧ next.registers=s.registers := by
  obtain ⟨resource,hr,hbound,rfl⟩:=full_cta_barrier_success s next geometry thread resourceOperand aligned h
  exact ⟨resource,hbound,rfl,rfl,rfl⟩

#print axioms full_cta_barrier_success
#print axioms full_cta_barrier_event_pair
end PTX.Model.MachineState
