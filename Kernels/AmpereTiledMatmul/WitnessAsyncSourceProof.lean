import Kernels.AmpereTiledMatmul.WitnessCopyIssueProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem plain_origins_async_absent (issuer : ThreadId) (start count : Nat)
    (owner : ThreadId) (clock agent slot : Nat)
    (member : EventOrigin.asynchronous owner clock agent slot∈plainOrigins issuer start count) : False := by
  obtain ⟨index,_,same⟩:=List.mem_map.mp member
  cases same

theorem cycle_key_async_cases (clock agent slot : Nat)
    (member : SourceOriginKey.asynchronous clock agent slot∈cycleOriginKeys) :
    (clock=0 ∨ clock=1) ∧ agent=0 ∧ (slot=0 ∨ slot=1) := by
  simp [cycleOriginKeys] at member
  omega

theorem cycle_async_origin_cases (issuer owner : ThreadId) (slice clock agent slot : Nat)
    (member : EventOrigin.asynchronous owner clock agent slot∈cycleNativeOrigins issuer slice) :
    owner=issuer ∧ agent=0 ∧ (slot=0 ∨ slot=1) ∧
      (clock=78+15*slice ∨ clock=79+15*slice) := by
  rw [cycle_native_origins_eq_keys] at member
  obtain ⟨key,keyMember,same⟩:=List.mem_map.mp member
  cases key with
  | program offset keySlot phase=>cases same
  | asynchronous offset keyAgent keySlot=>
    change EventOrigin.asynchronous issuer (78+15*slice+offset) keyAgent keySlot=
      EventOrigin.asynchronous owner clock agent slot at same
    have fields:=EventOrigin.asynchronous.inj same
    have shape:=cycle_key_async_cases offset keyAgent keySlot keyMember
    refine ⟨fields.1.symm,?_,?_,?_⟩ <;> omega

theorem active_async_origin_cases (issuer owner : ThreadId) (count clock agent slot : Nat)
    (member : EventOrigin.asynchronous owner clock agent slot∈activeNativeOrigins issuer count) :
    ∃ slice,slice<count ∧ owner=issuer ∧ agent=0 ∧ (slot=0 ∨ slot=1) ∧
      (clock=78+15*slice ∨ clock=79+15*slice) := by
  rcases List.mem_append.mp member with previous|output
  · rcases List.mem_append.mp previous with initial|loop
    · exact False.elim (plain_origins_async_absent issuer 0 7 owner clock agent slot initial)
    · obtain ⟨slice,bound,inSlice⟩:=
        loop_native_origins_cases issuer count (.asynchronous owner clock agent slot) loop
      exact ⟨slice,bound,cycle_async_origin_cases issuer owner slice clock agent slot inSlice⟩
  · exact False.elim (plain_origins_async_absent issuer _ 5 owner clock agent slot output)

/-- Reverse coverage of ALL asynchronous native events in this actual
complete graph. Their identities must be one of the real A/B source copies. -/
theorem graph_async_source (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte) (issuer : ThreadId) (clock agent slot : Nat)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).event? id=some event)
    (origin : event.origin=.asynchronous issuer clock agent slot) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (slice : Fin (p.k.toNat/16)) (isB : Bool),
      issuer=(geometry p).threadId thread ∧ clock=(if isB then 79 else 78)+15*slice.val ∧
        agent=0 ∧ (slot=0 ∨ slot=1) := by
  let e:=observed p profile initial a b pre
  have eventMember : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,found⟩
  have projected : EventOrigin.asynchronous issuer clock agent slot∈nativeOrigins e.events:=
    List.mem_filterMap.mpr ⟨event,eventMember,by simp only [nativeOrigin,origin]⟩
  change EventOrigin.asynchronous issuer clock agent slot∈
    nativeOrigins (observed p profile initial a b pre).events at projected
  rw [observed_native_origins] at projected
  obtain ⟨thread,_,inThread⟩:=List.mem_flatMap.mp projected
  cases active : tileInactive p thread p.m p.n with
  | true=>
    simp only [threadNativeOrigins,active,↓reduceIte] at inThread
    rcases List.mem_append.mp inThread with initial|exited
    · exact False.elim (plain_origins_async_absent _ 0 7 issuer clock agent slot initial)
    · exact False.elim (plain_origins_async_absent _ 21 1 issuer clock agent slot exited)
  | false=>
    simp only [threadNativeOrigins,active,↓reduceIte] at inThread
    obtain ⟨slice,bound,ownerEq,agentEq,slotEq,which⟩:=
      active_async_origin_cases ((geometry p).threadId thread) issuer (p.k.toNat/16) clock agent slot inThread
    rcases which with aClock|bClock
    · exact ⟨thread,active,⟨slice,bound⟩,false,ownerEq,aClock,agentEq,slotEq⟩
    · exact ⟨thread,active,⟨slice,bound⟩,true,ownerEq,bClock,agentEq,slotEq⟩

#print axioms cycle_async_origin_cases
#print axioms graph_async_source
end AmpereTiledMatmul.Witness
