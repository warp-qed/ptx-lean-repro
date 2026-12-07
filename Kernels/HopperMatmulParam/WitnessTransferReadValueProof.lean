import Kernels.HopperMatmulParam.WitnessTmaElementReadValueProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Every new read of this actual selected transfer is an immutable source
byte. Earlier events remain explicit, so later loop composition can reuse
this statement without assuming anything about earlier shared reads. -/
theorem TransferAccessFacts.read_old_or_initial
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (facts : TransferAccessFacts p initial thread state next spec slice stage role
      (fun element=>matrixCopyPayload p initial slice.val role element.val))
    (knownMap : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))
    (event : Event SymbolicByte) (member : event∈next.events)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (memoryHere : event.memory?=some operation) (selected : operation.read=some access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value) :
    event∈state.events ∨
      ((byte.allocation=0 ∨ byte.allocation=1 ∨ byte.allocation=3) ∧ initial byte=value) := by
  obtain ⟨barrier,descriptor,effects,descriptorRead,events,allFacts⟩ := facts
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact Or.inl old
  · apply Or.inr
    simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((issue | descriptorIssue | descriptorHere) | effect) | completion
    · subst event;cases memoryHere
    · subst event;cases memoryHere
    · subst event
      obtain ⟨raw,descriptorAccess,pointer,made,shape⟩ :=
        MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
          spec (inputMap p role) descriptor descriptorRead
      have pointerEq := Except.ok.inj (pointer.symm.trans knownMap)
      subst raw
      rw [shape] at memoryHere
      cases memoryHere
      have accessEq : descriptorAccess=access := Option.some.inj selected
      subst access
      have actual := descriptor_access_initial_facts p initial a b pre thread role descriptorAccess
        made byte value physical
      exact ⟨Or.inr (Or.inr actual.1),actual.2⟩
    · have actual := TmaElementAccessFact.read_initial_value p initial a b pre thread state spec
        slice stage role event (allFacts event effect) operation access memoryHere selected byte value physical
      refine ⟨?_,actual.2⟩
      fin_cases role
      · exact Or.inl actual.1
      · exact Or.inr (Or.inl actual.1)
    · subst event;cases memoryHere

#print axioms TransferAccessFacts.read_old_or_initial
end HopperMatmulParam.Witness
