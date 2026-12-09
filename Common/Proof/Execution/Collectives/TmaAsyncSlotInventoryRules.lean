import Common.Proof.Execution.Collectives.TmaAsyncSlotRules
import Common.Proof.Execution.Collectives.AsyncOriginSlotRules
namespace PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
namespace MachineState

theorem tma2DElements_slot_frame (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat} (query : Nat) (events : List (Event SymbolicByte))
    (success : s.tma2DElements geometry thread environment oracle spec map x y destination firstDataQuery=.ok (query,events)) :
    TmaSlotFrame (geometry.threadId thread) s.instruction map.elements events:=by
  unfold tma2DElements at success
  cases fold : (List.range map.elements).foldlM
      (s.tmaElementStep geometry thread environment oracle spec map x y destination) (firstDataQuery,[]) with
  | error fault=>simp [fold,bind,Except.bind] at success
  | ok mid=>
    have equal : (mid.1,mid.2.reverse.flatten)=(query,events):=by
      simpa [fold,bind,Except.bind,pure,Except.pure] using success
    have eventsEq : events=mid.2.reverse.flatten:=(congrArg Prod.snd equal).symm
    have frame:=tma_fold_range_slot_frame s geometry thread environment oracle spec map x y destination
      map.elements mid.1 mid.2 fold
    have permutation:=(List.reverse_perm mid.2).flatten.map Event.origin
    rw [eventsEq]
    refine ⟨permutation.nodup_iff.mpr frame.1,?_⟩
    intro origin member
    exact frame.2 origin (permutation.mem_iff.mp member)
end MachineState

theorem TmaSlotFrame.all_async (issuer : ThreadId) (instruction count : Nat)
    (events : List (Event SymbolicByte)) (frame : TmaSlotFrame issuer instruction count events) :
    ∀ event∈events,event.origin.asyncIdentity?.isSome:=by
  intro event member
  obtain ⟨slot,equal,lower,upper⟩:=frame.2 event.origin (List.mem_map.mpr ⟨event,member,rfl⟩)
  rw [equal];rfl

theorem TmaSlotFrame.full_origins_unique (issuer : ThreadId) (instruction : Nat)
    (barrier : ByteAddress) (map : TensorMap2D) (operation : MemoryOperation SymbolicByte)
    (effects : List (Event SymbolicByte)) (frame : TmaSlotFrame issuer instruction map.elements effects) :
    (asyncOrigins (tma2DEvents issuer instruction barrier map
      ⟨EventOrigin.asynchronous issuer instruction 1 0,.memory operation⟩ effects)).Nodup:=by
  have projection:=asyncOrigins_eq_map effects (frame.all_async issuer instruction map.elements effects)
  have noDescriptor : (EventOrigin.asynchronous issuer instruction 1 0)∉effects.map Event.origin:=by
    intro member
    obtain ⟨slot,equal,lower,upper⟩:=frame.2 _ member
    have bad:=EventOrigin.asynchronous.inj equal
    omega
  have noComplete : (EventOrigin.asynchronous issuer instruction 0 (2*map.elements+1))∉effects.map Event.origin:=by
    intro member
    obtain ⟨slot,equal,lower,upper⟩:=frame.2 _ member
    have bad:=EventOrigin.asynchronous.inj equal
    omega
  have joined : ((effects.map Event.origin)++[EventOrigin.asynchronous issuer instruction 0 (2*map.elements+1)]).Nodup:=by
    apply List.nodup_append.mpr
    refine ⟨frame.1,by simp,?_⟩
    intro first firstHere last lastHere equal
    rw [List.mem_singleton.mp lastHere] at equal
    exact noComplete (by rw [←equal];exact firstHere)
  have inventory : ((EventOrigin.asynchronous issuer instruction 1 0)::
      (effects.map Event.origin)++[EventOrigin.asynchronous issuer instruction 0 (2*map.elements+1)]).Nodup:=by
    apply List.nodup_cons.mpr
    refine ⟨?_,joined⟩
    intro member
    rcases List.mem_append.mp member with prior | completion
    · exact noDescriptor prior
    · have bad:=List.mem_singleton.mp completion
      have contradiction:=EventOrigin.asynchronous.inj bad
      omega
  simpa only [tma2DEvents,asyncOrigins_append,asyncOrigins,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,
    Event.asyncOrigin?,List.nil_append,List.cons_append,←projection] using inventory

namespace MachineState

theorem source_slot_identity_after_tma (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (O : Oracle) (spec : Tma2DInstruction)
    (property : StateSourceSlotIdentity (geometry.threadId thread) s)
    (success : s.evalTma2D geometry thread memory O spec=.ok next) :
    StateSourceSlotIdentity (geometry.threadId thread) next:=by
  refine ⟨source_identity_after_tma s next geometry thread memory O spec property.1 success,?_⟩
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    evalTma2D_inputs_and_data_provenance s next geometry thread memory O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=tensorMapRead_event_provenance s geometry thread memory spec map descriptor descriptorRead
  have frame:=tma2DElements_slot_frame s geometry thread memory O spec map x.toInt y.toInt destination query effects data
  rw [events,descriptorEq]
  apply asyncOrigins_nodup_append_at_state _ s _ property
  · exact frame.full_origins_unique _ _ barrier map _ effects
  · intro origin member
    simp only [tma2DEvents,asyncOrigins_append,asyncOrigins,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,
      Event.asyncOrigin?,List.nil_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with (rfl | effect) | rfl
    · exact ⟨_,1,0,rfl⟩
    · have projection:=asyncOrigins_eq_map effects (frame.all_async _ _ _ _)
      change origin∈asyncOrigins effects at effect
      rw [projection] at effect
      obtain ⟨slot,equal,lower,upper⟩:=frame.2 origin effect
      exact ⟨_,0,slot,equal⟩
    · exact ⟨_,0,2*map.elements+1,rfl⟩
end MachineState
#print axioms MachineState.tma2DElements_slot_frame
#print axioms TmaSlotFrame.all_async
#print axioms TmaSlotFrame.full_origins_unique
#print axioms MachineState.source_slot_identity_after_tma
end PTX.Model
