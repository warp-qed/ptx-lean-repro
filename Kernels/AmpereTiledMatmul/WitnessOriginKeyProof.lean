import Kernels.AmpereTiledMatmul.WitnessOriginSliceProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Finite identity notation for this source's one K slice. It is used only
to prove uniqueness of the already generated native event identities. -/
inductive SourceOriginKey where
  | program (clock slot phase : Nat)
  | asynchronous (clock agent slot : Nat)
  deriving DecidableEq

def SourceOriginKey.clock : SourceOriginKey → Nat
  | .program clock _ _ | .asynchronous clock _ _=>clock

def translateOriginKey (issuer : ThreadId) (shift : Nat) : SourceOriginKey → EventOrigin
  | .program clock slot phase=>.program ⟨issuer,shift+clock,slot,phase⟩
  | .asynchronous clock agent slot=>.asynchronous issuer (shift+clock) agent slot

def cycleOriginKeys : List SourceOriginKey:=
  [.program 0 0 0,.asynchronous 0 0 0,.asynchronous 0 0 1,
   .program 1 0 0,.asynchronous 1 0 0,.asynchronous 1 0 1,
   .program 2 0 0,.program 3 0 0,.program 4 0 0,.program 4 1 1,.program 5 0 0]++
  (List.finRange 8).map (fun i=>.program 5 (i.val+1) (i.val+1))++
  [.program 6 0 0]++
  (List.finRange 4).map (fun i=>.program 6 (i.val+1) (i.val+1))++
  [.program 7 0 0,.program 8 0 0,.program 8 1 1]

def originClock : EventOrigin → Nat
  | .program point=>point.instruction
  | .asynchronous _ clock _ _=>clock
  | _=>0

theorem cycle_origin_keys_nodup : cycleOriginKeys.Nodup := by decide
theorem cycle_origin_keys_bounded : cycleOriginKeys.all (fun key=>decide (key.clock≤8))=true := by decide

theorem translate_origin_key_injective (issuer : ThreadId) (shift : Nat) :
    Function.Injective (translateOriginKey issuer shift) := by
  intro first second same
  cases first <;> cases second <;> simp_all [translateOriginKey,ProgramPoint.mk.injEq]

theorem translate_origin_clock (issuer : ThreadId) (shift : Nat) (key : SourceOriginKey) :
    originClock (translateOriginKey issuer shift key)=shift+key.clock := by
  cases key <;> rfl

theorem translate_origin_participant (issuer : ThreadId) (shift : Nat) (key : SourceOriginKey) :
    (translateOriginKey issuer shift key).participant=.gpuThread issuer := by
  cases key <;> rfl

theorem cycle_native_origins_eq_keys (issuer : ThreadId) (slice : Nat) :
    cycleNativeOrigins issuer slice=cycleOriginKeys.map (translateOriginKey issuer (78+15*slice)) := by
  have clockRewrite (offset : Nat) : 78+15*slice+offset=(78+offset)+15*slice:=by omega
  simp only [cycleNativeOrigins,copyOrigins,cycleOriginKeys,List.map_append,List.map_cons,List.map_nil,
    List.map_map,Function.comp_def,translateOriginKey,clockRewrite,List.append_assoc,List.cons_append,List.nil_append]

theorem cycle_native_origins_nodup (issuer : ThreadId) (slice : Nat) :
    (cycleNativeOrigins issuer slice).Nodup := by
  rw [cycle_native_origins_eq_keys]
  exact cycle_origin_keys_nodup.map (translate_origin_key_injective issuer _)

theorem cycle_native_origins_clock (issuer : ThreadId) (slice : Nat) (origin : EventOrigin)
    (member : origin∈cycleNativeOrigins issuer slice) :
    78+15*slice≤originClock origin ∧ originClock origin≤86+15*slice := by
  rw [cycle_native_origins_eq_keys] at member
  obtain ⟨key,keyMember,rfl⟩:=List.mem_map.mp member
  have bound : key.clock≤8:=of_decide_eq_true (List.all_eq_true.mp cycle_origin_keys_bounded key keyMember)
  rw [translate_origin_clock]
  omega

theorem cycle_native_origins_participant (issuer : ThreadId) (slice : Nat) (origin : EventOrigin)
    (member : origin∈cycleNativeOrigins issuer slice) : origin.participant=.gpuThread issuer := by
  rw [cycle_native_origins_eq_keys] at member
  obtain ⟨key,_,rfl⟩:=List.mem_map.mp member
  exact translate_origin_participant issuer _ key

def loopNativeOrigins (issuer : ThreadId) (count : Nat) : List EventOrigin:=
  (List.range count).flatMap (cycleNativeOrigins issuer)

theorem loop_native_origins_succ (issuer : ThreadId) (count : Nat) :
    loopNativeOrigins issuer (count+1)=loopNativeOrigins issuer count++cycleNativeOrigins issuer count := by
  simp only [loopNativeOrigins,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem loop_native_origins_cases (issuer : ThreadId) (count : Nat) (origin : EventOrigin)
    (member : origin∈loopNativeOrigins issuer count) :
    ∃ slice,slice<count ∧ origin∈cycleNativeOrigins issuer slice := by
  obtain ⟨slice,inRange,inSlice⟩:=List.mem_flatMap.mp member
  exact ⟨slice,List.mem_range.mp inRange,inSlice⟩

theorem loop_native_origins_nodup (issuer : ThreadId) (count : Nat) :
    (loopNativeOrigins issuer count).Nodup := by
  induction count with
  | zero=>exact List.nodup_nil
  | succ count ih=>
    rw [loop_native_origins_succ]
    apply List.nodup_append.mpr
    refine ⟨ih,cycle_native_origins_nodup issuer count,?_⟩
    intro prior priorMember last lastMember same
    obtain ⟨slice,before,inSlice⟩:=loop_native_origins_cases issuer count prior priorMember
    have firstBound:=cycle_native_origins_clock issuer slice prior inSlice
    have lastBound:=cycle_native_origins_clock issuer count last lastMember
    have clockEq:=congrArg originClock same
    omega

theorem loop_native_origins_participant (issuer : ThreadId) (count : Nat) (origin : EventOrigin)
    (member : origin∈loopNativeOrigins issuer count) : origin.participant=.gpuThread issuer := by
  obtain ⟨slice,_,inSlice⟩:=loop_native_origins_cases issuer count origin member
  exact cycle_native_origins_participant issuer slice origin inSlice

#print axioms cycle_native_origins_eq_keys
#print axioms cycle_native_origins_nodup
#print axioms loop_native_origins_nodup
end AmpereTiledMatmul.Witness
