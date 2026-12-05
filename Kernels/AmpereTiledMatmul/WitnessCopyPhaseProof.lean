import Kernels.AmpereTiledMatmul.WitnessCopyDataRankProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def SourceOriginKey.copyPhaseOK : SourceOriginKey → Bool
  | .program clock slot phase=>decide ((clock=0 ∨ clock=1) → slot=0 ∧ phase=0)
  | .asynchronous _ _ _=>true

theorem cycle_origin_keys_copy_phase : cycleOriginKeys.all SourceOriginKey.copyPhaseOK=true := by decide

theorem cycle_program_at_copy_clock (issuer : ThreadId) (currentSlice targetSlice : Nat)
    (isB : Bool) (point : ProgramPoint)
    (member : EventOrigin.program point∈cycleNativeOrigins issuer currentSlice)
    (atCopy : point.instruction=(if isB then 79 else 78)+15*targetSlice) :
    point.phase=0 := by
  rw [cycle_native_origins_eq_keys] at member
  obtain ⟨key,keyMember,same⟩:=List.mem_map.mp member
  have bound : key.clock≤8:=of_decide_eq_true
    (List.all_eq_true.mp cycle_origin_keys_bounded key keyMember)
  have good:=List.all_eq_true.mp cycle_origin_keys_copy_phase key keyMember
  cases key with
  | program offset slot phase=>
    have keyClock:=congrArg ProgramPoint.instruction (EventOrigin.program.inj same)
    change 78+15*currentSlice+offset=point.instruction at keyClock
    change offset≤8 at bound
    have offsetShape : offset=0 ∨ offset=1:=by
      cases isB <;> simp only [Bool.false_eq_true,ite_false,ite_true] at atCopy <;> omega
    have goodPhase : (offset=0 ∨ offset=1) → slot=0 ∧ phase=0:=of_decide_eq_true good
    have actualPhase:=congrArg ProgramPoint.phase (EventOrigin.program.inj same)
    change phase=point.phase at actualPhase
    exact actualPhase.symm.trans (goodPhase offsetShape).2
  | asynchronous clock agent slot=>cases same

theorem thread_program_at_copy_clock (p : Params) (thread : ThreadCoord (geometry p))
    (slice : Fin (p.k.toNat/16)) (isB : Bool) (point : ProgramPoint)
    (member : EventOrigin.program point∈threadNativeOrigins p thread)
    (atCopy : point.instruction=(if isB then 79 else 78)+15*slice.val) : point.phase=0 := by
  have lower : 78≤point.instruction:=by
    cases isB <;> simp only [Bool.false_eq_true,ite_false,ite_true] at atCopy <;> omega
  have upper : point.instruction≤79+15*slice.val:=by
    cases isB <;> simp only [Bool.false_eq_true,ite_false,ite_true] at atCopy <;> omega
  have before:=slice.isLt
  cases inactive : tileInactive p thread p.m p.n <;>
    simp only [threadNativeOrigins,inactive,↓reduceIte] at member
  · rcases List.mem_append.mp member with previous|output
    · rcases List.mem_append.mp previous with initial|loop
      · have bound : point.instruction<7:=(plain_origins_clock _ 0 7 (.program point) initial).2
        omega
      · obtain ⟨current,_,inSlice⟩:=loop_native_origins_cases _ (p.k.toNat/16) (.program point) loop
        exact cycle_program_at_copy_clock _ current slice.val isB point inSlice atCopy
    · have bound : 92+15*(p.k.toNat/16)≤point.instruction:=
        (plain_origins_clock _ _ 5 (.program point) output).1
      omega
  · rcases List.mem_append.mp member with initial|exited
    · have bound : point.instruction<7:=(plain_origins_clock _ 0 7 (.program point) initial).2
      omega
    · have bound : point.instruction<22:=(plain_origins_clock _ 21 1 (.program point) exited).2
      omega

theorem observed_program_origin_thread (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).programPoint id=some point) :
    ∃ thread : ThreadCoord (geometry p),EventOrigin.program point∈threadNativeOrigins p thread := by
  let e:=observed p profile initial a b pre
  let g:=e.toGraph rf co sc
  have selected:=program_point_native_origin g id point found
  have projected : EventOrigin.program point∈nativeOrigins e.events:=by
    cases actual : g.event? id with
    | none=>simp [actual] at selected
    | some event=>
      have member : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,actual⟩
      have here : nativeOrigin event=some (.program point):=by
        simpa only [actual,Option.bind_some] using selected
      exact List.mem_filterMap.mpr ⟨event,member,here⟩
  change EventOrigin.program point∈nativeOrigins (observed p profile initial a b pre).events at projected
  rw [observed_native_origins] at projected
  obtain ⟨thread,_,member⟩:=List.mem_flatMap.mp projected
  exact ⟨thread,member⟩


theorem observed_program_at_copy_clock (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (slice : Fin (p.k.toNat/16)) (isB : Bool)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).programPoint id=some point)
    (atCopy : point.instruction=(if isB then 79 else 78)+15*slice.val) : point.phase=0 := by
  obtain ⟨thread,member⟩:=observed_program_origin_thread p profile initial a b pre rf co sc id point found
  exact thread_program_at_copy_clock p thread slice isB point member atCopy

#print axioms cycle_program_at_copy_clock
#print axioms observed_program_at_copy_clock
end AmpereTiledMatmul.Witness
