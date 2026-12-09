import Common.Proof.Execution.Collectives.TmaDataRules
import Mathlib.Data.List.Nodup
namespace PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Metadata inventory only: this list order supplies no memory-order edge. -/
def TmaSlotFrame (issuer : ThreadId) (instruction count : Nat)
    (events : List (Event SymbolicByte)) : Prop:=
  (events.map Event.origin).Nodup ∧
    ∀ origin∈events.map Event.origin,∃ slot,
      origin=.asynchronous issuer instruction 0 slot ∧ 1≤slot ∧ slot≤2*count

theorem TmaSlotFrame.prepend (issuer : ThreadId) (instruction count : Nat)
    (first fresh : List (Event SymbolicByte)) (old : TmaSlotFrame issuer instruction count first)
    (unique : (fresh.map Event.origin).Nodup)
    (slots : ∀ origin∈fresh.map Event.origin,∃ slot,
      origin=.asynchronous issuer instruction 0 slot ∧ 2*count<slot ∧ slot≤2*(count+1)) :
    TmaSlotFrame issuer instruction (count+1) (fresh++first):=by
  refine ⟨?_,?_⟩
  · rw [List.map_append]
    apply List.nodup_append.mpr
    refine ⟨unique,old.1,?_⟩
    intro origin freshHere other oldHere same
    subst other
    obtain ⟨freshSlot,freshOrigin,lower,upper⟩:=slots origin freshHere
    obtain ⟨oldSlot,oldOrigin,positive,bound⟩:=old.2 origin oldHere
    have equal:=EventOrigin.asynchronous.inj (freshOrigin.symm.trans oldOrigin)
    omega
  · intro origin member
    rw [List.map_append] at member
    rcases List.mem_append.mp member with later | prior
    · obtain ⟨slot,equal,lower,upper⟩:=slots origin later
      exact ⟨slot,equal,by omega,upper⟩
    · obtain ⟨slot,equal,positive,bound⟩:=old.2 origin prior
      exact ⟨slot,equal,positive,by omega⟩

namespace MachineState

theorem tmaElementStep_slot_frame (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query nextQuery element : Nat)
    (reversed nextReversed : List (List (Event SymbolicByte)))
    (old : TmaSlotFrame (geometry.threadId thread) s.instruction element reversed.flatten)
    (success : s.tmaElementStep geometry thread environment oracle spec map x y destination
      (query,reversed) element=.ok (nextQuery,nextReversed)) :
    TmaSlotFrame (geometry.threadId thread) s.instruction (element+1) nextReversed.flatten:=by
  cases source : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none=>
    obtain ⟨access,made,queryEq,events⟩:=tmaElementStep_oob_provenance s geometry thread environment oracle spec map
      x y destination query nextQuery element reversed nextReversed source success
    rw [events,List.flatten_cons]
    apply TmaSlotFrame.prepend _ _ _ _ _ old
    · simp
    · intro origin member
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at member
      exact ⟨2*element+2,member,by omega,by omega⟩
  | some address=>
    obtain ⟨payload,read,write,bytes,readMade,writeMade,queryEq,events⟩:=tmaElementStep_inbounds_provenance
      s geometry thread environment oracle spec map x y destination query nextQuery element address
        reversed nextReversed source success
    rw [events,List.flatten_cons]
    apply TmaSlotFrame.prepend _ _ _ _ _ old
    · simp
    · intro origin member
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact ⟨2*element+1,rfl,by omega,by omega⟩
      · exact ⟨2*element+2,rfl,by omega,by omega⟩

theorem tma_fold_range_slot_frame (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat} (count query : Nat)
    (reversed : List (List (Event SymbolicByte)))
    (success : (List.range count).foldlM
      (s.tmaElementStep geometry thread environment oracle spec map x y destination)
      (firstDataQuery,[])=.ok (query,reversed)) :
    TmaSlotFrame (geometry.threadId thread) s.instruction count reversed.flatten:=by
  induction count generalizing query reversed with
  | zero=>
    simp only [List.range_zero,List.foldlM_nil,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at success
    obtain ⟨rfl,rfl⟩:=success
    simp [TmaSlotFrame]
  | succ count ih=>
    rw [List.range_succ,List.foldlM_append] at success
    cases prior : (List.range count).foldlM
        (s.tmaElementStep geometry thread environment oracle spec map x y destination) (firstDataQuery,[]) with
    | error fault=>simp [prior,bind,Except.bind] at success
    | ok mid=>
      have step : s.tmaElementStep geometry thread environment oracle spec map x y destination
          mid count=.ok (query,reversed):=by
        cases stepEq : s.tmaElementStep geometry thread environment oracle spec map x y destination mid count with
        | error fault=>simp [prior,stepEq,bind,Except.bind] at success
        | ok value=>
          have equal : value=(query,reversed):=by
            simpa [prior,stepEq,bind,Except.bind,pure,Except.pure] using success
          simpa only [equal] using stepEq
      exact tmaElementStep_slot_frame s geometry thread environment oracle spec map x y destination
        mid.1 query count mid.2 reversed (ih mid.1 mid.2 prior) step
end MachineState
#print axioms TmaSlotFrame.prepend
#print axioms MachineState.tmaElementStep_slot_frame
#print axioms MachineState.tma_fold_range_slot_frame
end PTX.Model
