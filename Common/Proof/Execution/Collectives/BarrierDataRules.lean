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

theorem sync_barrier_success (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (resourceOperand : Operand) (countOperand : Option Operand)
    (aligned : Bool)
    (h : s.evalBarrier geometry thread ⟨.sync,resourceOperand,countOperand,aligned⟩=.ok next) :
    ∃ (resource : BitVec 32) (count : Option Nat),
      (s.operand geometry thread resourceOperand >>= bits 32)=.ok resource ∧
      resource.toNat<16 ∧
      next=(s.emitKinds geometry thread
        [.barrierArrive ⟨resource.toNat,count,aligned⟩,
          .barrierReturn ⟨resource.toNat,count,aligned⟩]).advance := by
  unfold evalBarrier at h
  cases ho : s.operand geometry thread resourceOperand with
  | error fault => simp [ho, bind, Except.bind] at h
  | ok value =>
    cases hb : bits 32 value with
    | error fault => simp [ho, hb, bind, Except.bind] at h
    | ok resource =>
      cases countOperand with
      | none =>
        have harrive : (BarrierMode.sync == BarrierMode.arrive && (none : Option Nat).isNone) = false := rfl
        by_cases h16 : resource.toNat ≥ 16
        · simp [ho, hb, Option.mapM, h16, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        · have hr : resource.toNat < 16 := by omega
          simp only [ho, hb, Option.mapM, h16, reduceIte, harrive, Bool.false_eq_true,
            bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          exact ⟨resource, none, by simp [ho, hb, bind, Except.bind], hr, h.symm⟩
      | some countOp =>
        cases hco : s.operand geometry thread countOp with
        | error fault =>
          simp [ho, hb, Option.mapM, hco, bind, Except.bind, Functor.map, Except.map] at h
        | ok cv =>
          cases hcb : bits 32 cv with
          | error fault =>
            simp [ho, hb, Option.mapM, hco, hcb, bind, Except.bind, Functor.map, Except.map] at h
          | ok cn =>
            have harrive : (BarrierMode.sync == BarrierMode.arrive && (some cn.toNat).isNone) = false := rfl
            by_cases h16 : resource.toNat ≥ 16
            · simp [ho, hb, Option.mapM, hco, hcb, h16, bind, Except.bind, pure, Except.pure, Functor.map, Except.map, throw, throwThe, MonadExceptOf.throw] at h
            · by_cases hinv : cn.toNat = 0 ∨ cn.toNat % 32 ≠ 0 ∨ cn.toNat > geometry.blockDim.volume
              · simp [ho, hb, Option.mapM, hco, hcb, h16, hinv, bind, Except.bind, pure, Except.pure, Functor.map, Except.map, throw, throwThe, MonadExceptOf.throw] at h
              · have hr : resource.toNat < 16 := by omega
                simp only [ho, hb, Option.mapM, hco, hcb, h16, hinv, reduceIte, harrive,
                  Bool.false_eq_true, bind, Except.bind, pure, Except.pure, Functor.map,
                  Except.map, Except.ok.injEq] at h
                exact ⟨resource, some cn.toNat, by simp [ho, hb, bind, Except.bind], hr, h.symm⟩

#print axioms full_cta_barrier_success
#print axioms full_cta_barrier_event_pair
#print axioms sync_barrier_success
end PTX.Model.MachineState
