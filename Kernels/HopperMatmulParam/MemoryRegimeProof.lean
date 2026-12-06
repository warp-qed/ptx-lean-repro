import Kernels.HopperMatmulParam.PrefixMemoryLoopProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Classification of source operations, proved after interpreting the
source. The last stores are the only additional regime after the prefix. -/
def OperationRegime (p : Params) (initial : InitialMemory) (operation : MemoryOperation SymbolicByte) : Prop:=
  operation.wellFormed ∧ ((∀ access,(operation.read=some access ∨ operation.write=some access) →
    PrefixAccess p initial access) ∨
    (operation.read=none ∧ ∃ access,operation.write=some access ∧
      access.footprint.space=.global p.launch.device ∧
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0))

def StateMemoryRegime (p : Params) (initial : InitialMemory) (state : MachineState) : Prop:=
  ∀ event operation,event∈state.events → event.memory?=some operation → OperationRegime p initial operation

theorem prefix_memory_regime (p : Params) (initial : InitialMemory) (state : MachineState)
    (property : StatePrefixMemory p initial state) : StateMemoryRegime p initial state:=by
  intro event operation member memoryHere
  have facts:=property event operation member memoryHere
  exact ⟨facts.1,Or.inl facts.2⟩

theorem memory_regime_of_events_equal (p : Params) (initial : InitialMemory)
    (first last : MachineState) (equal : last.events=first.events)
    (property : StateMemoryRegime p initial first) : StateMemoryRegime p initial last:=by
  simpa only [StateMemoryRegime,equal] using property

theorem StoreTrace.memory_regime {p : Params} {initial : InitialMemory}
    {thread : ThreadCoord (geometry p)} {pointer : BitVec 64} {values : Fin 4 → ℝ}
    {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    StateMemoryRegime p initial entry → StateMemoryRegime p initial final:=by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>
    intro property event operation member memoryHere
    change event∈_++[_] at member
    rcases List.mem_append.mp member with old | fresh
    · exact ih property event operation old memoryHere
    · have equal:=List.mem_singleton.mp fresh
      subst event
      cases memoryHere
      obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,payloadEq,positive,rawAligned,aligned,rest⟩:=
        MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread)
          .global _ _ 4 access valid
      have projected:=congrArg (Option.map ByteAddress.space) resolved
      change some (MemorySpace.global p.launch.device)=some address.space at projected
      exact ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],
        Or.inr ⟨rfl,access,rfl,spaceEq.trans (Option.some.inj projected).symm,sizeEq,
          by simpa only [baseEq] using aligned⟩⟩

theorem memory_regime_exit (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (state : MachineState)
    (property : StateMemoryRegime p initial state) : StateMemoryRegime p initial (exitState p thread state):=by
  intro event operation member memoryHere
  have old : event∈state.events:=by
    simp [exitState,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact property event operation old memoryHere

theorem RawExecutionSnapshot.memory_regime {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p initial profile thread oracle steps)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    StateMemoryRegime p initial snapshot.output.final:=by
  have address:=memory_regime_of_events_equal p initial snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
    (prefix_memory_regime p initial _ (snapshot.loop_prefix_memory a b pre))
  exact memory_regime_exit p initial thread snapshot.output.written (snapshot.output.trace.memory_regime address)

#print axioms StoreTrace.memory_regime
#print axioms RawExecutionSnapshot.memory_regime
end HopperMatmulParam
