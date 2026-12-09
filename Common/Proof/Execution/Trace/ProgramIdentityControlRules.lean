import Common.Proof.Execution.Trace.ProgramIdentityRules
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
namespace MachineState

theorem initial_program_identity (geometry : LaunchGeometry) (thread : ThreadCoord geometry) :
    StateProgramIdentity (geometry.threadId thread) (initial geometry thread):=by
  refine ⟨by simp [programPoints,initial,Event.programPoint,EventOrigin.programPoint],?_,?_,?_⟩
  · intro point member
    change point∈[⟨geometry.threadId thread,0,0,0⟩] at member
    have equal:=List.mem_singleton.mp member
    subst point
    rfl
  · intro point member
    change point∈[⟨geometry.threadId thread,0,0,0⟩] at member
    have equal:=List.mem_singleton.mp member
    subst point
    change (0:Nat)<1
    omega
  · intro event member point use equal
    change event∈[⟨.program ⟨geometry.threadId thread,0,0,0⟩,.threadStart⟩] at member
    rw [List.mem_singleton.mp member] at equal
    cases equal

/-- Proof helper for an actual one-control instruction. It asserts no
admission or semantics for arbitrary kinds;the caller supplies its evaluator
result and proves that its lone event is not a CTA return. -/
theorem emit_one_program_identity (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (kind : EventKind SymbolicByte)
    (property : StateProgramIdentity (geometry.threadId thread) s)
    (noReturn : ∀ use,kind≠.barrierReturn use) :
    StateProgramIdentity (geometry.threadId thread) ((s.emitKinds geometry thread [kind]).advance):=by
  let fresh : List (Event SymbolicByte):=[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,kind⟩]
  apply state_program_identity_append (geometry.threadId thread) s _ fresh rfl (by change s.instruction ≤ s.instruction+1;omega) property
  · simp [programPoints,fresh,Event.programPoint,EventOrigin.programPoint]
  · intro point member
    change point∈[⟨geometry.threadId thread,s.instruction,0,0⟩] at member
    have equal:=List.mem_singleton.mp member
    subst point
    rfl
  · intro point member
    change point∈[⟨geometry.threadId thread,s.instruction,0,0⟩] at member
    have equal:=List.mem_singleton.mp member
    subst point
    exact Nat.le_refl _
  · intro point member
    change point∈[⟨geometry.threadId thread,s.instruction,0,0⟩] at member
    have equal:=List.mem_singleton.mp member
    subst point
    change s.instruction<s.instruction+1
    omega
  · intro event member point use equal
    have eventEq:=List.mem_singleton.mp member
    rw [eventEq] at equal
    have kindEq:=congrArg Event.kind equal
    exact False.elim (noReturn use kindEq)

/-- Two actual emitKinds controls have distinct slot/phase identities. A
CTA return,if present,is required to occupy the second position. Enumeration
is used only for identity uniqueness,not to invent a memory-order edge. -/
theorem emit_two_program_identity (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (first second : EventKind SymbolicByte)
    (property : StateProgramIdentity (geometry.threadId thread) s)
    (noFirstReturn : ∀ use,first≠.barrierReturn use) :
    StateProgramIdentity (geometry.threadId thread) ((s.emitKinds geometry thread [first,second]).advance):=by
  let fresh : List (Event SymbolicByte):=
    [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,first⟩,
     ⟨.program ⟨geometry.threadId thread,s.instruction,1,1⟩,second⟩]
  apply state_program_identity_append (geometry.threadId thread) s _ fresh rfl (by change s.instruction ≤ s.instruction+1;omega) property
  · simp [programPoints,fresh,Event.programPoint,EventOrigin.programPoint,ProgramPoint.mk.injEq]
  · intro point member
    change point∈[⟨geometry.threadId thread,s.instruction,0,0⟩,⟨geometry.threadId thread,s.instruction,1,1⟩] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> rfl
  · intro point member
    change point∈[⟨geometry.threadId thread,s.instruction,0,0⟩,⟨geometry.threadId thread,s.instruction,1,1⟩] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact Nat.le_refl _
  · intro point member
    change point∈[⟨geometry.threadId thread,s.instruction,0,0⟩,⟨geometry.threadId thread,s.instruction,1,1⟩] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> change s.instruction<s.instruction+1 <;> omega
  · intro event member point use equal
    change event∈[_,_] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with firstEq | secondEq
    · rw [firstEq] at equal
      exact False.elim (noFirstReturn use (congrArg Event.kind equal))
    · rw [secondEq] at equal
      have pointEq:=EventOrigin.program.inj (congrArg Event.origin equal)
      rw [←pointEq]
      exact ⟨rfl,rfl⟩

#print axioms initial_program_identity
#print axioms emit_one_program_identity
#print axioms emit_two_program_identity
end MachineState
end PTX.Model
