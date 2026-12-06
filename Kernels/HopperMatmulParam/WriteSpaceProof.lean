import Kernels.HopperMatmulParam.GlobalWriteSourceProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def WritableSpace : MemorySpace → Prop
  | .global _ | .shared _=>True
  | _=>False

def StateWriteSpaces (state : MachineState) : Prop :=
  ∀ event operation access,event∈state.events → event.memory?=some operation →
    operation.write=some access → WritableSpace access.footprint.space

theorem shared_writes_are_writable (state : MachineState) (shared : StateSharedWrites state) :
    StateWriteSpaces state:=by
  intro event operation access member eventMemory write
  have space:=shared event operation access member eventMemory write
  cases equal : access.footprint.space <;> simp_all [SharedWriteSpace,WritableSpace]

theorem made_access_writable_space (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (space : AddressSpace) (raw : BitVec 64) (encoded : EncodedScalar) (access : MemoryAccess SymbolicByte)
    (allowed : space=.global ∨ space=.sharedCTA)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
      space raw encoded encoded.size=.ok access) : WritableSpace access.footprint.space := by
  obtain ⟨address,resolved,spaceEq,rest⟩:=MachineState.makeMemoryAccess_sound
    (memory p initial) ((geometry p).threadId thread) space raw encoded encoded.size access made
  have projected:=congrArg (Option.map ByteAddress.space) resolved
  rcases allowed with rfl | rfl
  · change some (MemorySpace.global p.launch.device)=some address.space at projected
    rw [spaceEq,←Option.some.inj projected]
    trivial
  · change some (MemorySpace.shared ((geometry p).threadId thread).cta)=some address.space at projected
    rw [spaceEq,←Option.some.inj projected]
    trivial

theorem write_spaces_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (property : StateWriteSpaces state)
    (allowed : WritableSpace access.footprint.space) :
    StateWriteSpaces (RealMemory.writeResult (geometry p) thread state access) := by
  intro event operation actual member eventMemory write
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation actual old eventMemory write
  · have equal:=List.mem_singleton.mp fresh
    subst event
    cases eventMemory
    cases write
    exact allowed

theorem StoreTrace.write_spaces {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    StateWriteSpaces entry → StateWriteSpaces final := by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>
    intro property
    exact write_spaces_write_result p thread _ access (ih property)
      (made_access_writable_space p initial thread .global _ _ access (Or.inl rfl) valid)

theorem write_spaces_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateWriteSpaces state) :
    StateWriteSpaces (exitState p thread state) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    simp [exitState,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact property event operation access old eventMemory write

/-- All actual writes are shared pipeline data or the four global stores.
This follows from source execution, without enabling any guarded memory law. -/
theorem RawExecutionSnapshot.write_spaces {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    StateWriteSpaces snapshot.output.final:=by
  have sharedPrefix:=shared_writes_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
    (snapshot.loop_shared_writes a b pre)
  have written:=snapshot.output.trace.write_spaces (shared_writes_are_writable _ sharedPrefix)
  exact write_spaces_exit p thread snapshot.output.written written

#print axioms shared_writes_are_writable
#print axioms made_access_writable_space
#print axioms StoreTrace.write_spaces
#print axioms RawExecutionSnapshot.write_spaces
end HopperMatmulParam
