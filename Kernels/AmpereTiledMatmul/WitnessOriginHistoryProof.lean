import Kernels.AmpereTiledMatmul.WitnessOriginKeyProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def plainOrigins (issuer : ThreadId) (start count : Nat) : List EventOrigin:=
  (List.range count).map (fun index=>.program ⟨issuer,start+index,0,0⟩)

theorem plain_origins_succ (issuer : ThreadId) (start count : Nat) :
    plainOrigins issuer start (count+1)=plainOrigins issuer start count++
      [.program ⟨issuer,start+count,0,0⟩] := by
  simp only [plainOrigins,List.range_succ,List.map_append,List.map_cons,List.map_nil]

theorem plain_origins_nodup (issuer : ThreadId) (start count : Nat) :
    (plainOrigins issuer start count).Nodup := by
  unfold plainOrigins
  apply (show (List.range count).Nodup from List.nodup_range).map
  intro first second same
  have clock:=congrArg ProgramPoint.instruction (EventOrigin.program.inj same)
  change start+first=start+second at clock
  omega

theorem plain_origins_clock (issuer : ThreadId) (start count : Nat) (origin : EventOrigin)
    (member : origin∈plainOrigins issuer start count) :
    start≤originClock origin ∧ originClock origin<start+count := by
  obtain ⟨index,inRange,rfl⟩:=List.mem_map.mp member
  have bound:=List.mem_range.mp inRange
  change start≤start+index ∧ start+index<start+count
  omega

theorem plain_origins_participant (issuer : ThreadId) (start count : Nat) (origin : EventOrigin)
    (member : origin∈plainOrigins issuer start count) : origin.participant=.gpuThread issuer := by
  obtain ⟨index,_,rfl⟩:=List.mem_map.mp member
  rfl

theorem actual_k_native_origins (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    ∀ count,count≤p.k.toNat/16 →
      nativeOrigins (runState p profile c.thread (chosenOracle p c tail) (75+15*count)).events=
        plainOrigins ((geometry p).threadId c.thread) 0 7++
          loopNativeOrigins ((geometry p).threadId c.thread) count := by
  intro count
  induction count with
  | zero=>
    intro _
    have runEntry : runState p profile c.thread (chosenOracle p c tail) 75=entry p c.thread:=by
      unfold chosenOracle
      exact actual_entry p profile c.thread _ c.active
    simp only [Nat.mul_zero,Nat.add_zero,runEntry]
    simpa only [plainOrigins,Nat.zero_add,loopNativeOrigins,List.range_zero,List.flatMap_nil,List.append_nil] using
      entry_native_origins p c.thread
  | succ count ih=>
    intro bound
    rw [actual_slice_native_origins p profile c tail count (by omega),ih (by omega),loop_native_origins_succ]
    simp only [List.append_assoc]

theorem actual_full_k_native_origins (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    nativeOrigins (runState p profile c.thread (chosenOracle p c tail) (75+15*(p.k.toNat/16))).events=
      plainOrigins ((geometry p).threadId c.thread) 0 7++
        loopNativeOrigins ((geometry p).threadId c.thread) (p.k.toNat/16) :=
  actual_k_native_origins p profile c tail _ le_rfl

/-- Expected final identity notation, subsequently checked against the real
output stores and ret. No event generation or correctness predicate uses it. -/
def activeNativeOrigins (issuer : ThreadId) (count : Nat) : List EventOrigin:=
  plainOrigins issuer 0 7++loopNativeOrigins issuer count++plainOrigins issuer (92+15*count) 5
def inactiveNativeOrigins (issuer : ThreadId) : List EventOrigin:=
  plainOrigins issuer 0 7++plainOrigins issuer 21 1

theorem active_native_origins_nodup (issuer : ThreadId) (count : Nat) :
    (activeNativeOrigins issuer count).Nodup := by
  have entryLoop : (plainOrigins issuer 0 7++loopNativeOrigins issuer count).Nodup:=by
    apply List.nodup_append.mpr
    refine ⟨plain_origins_nodup issuer 0 7,loop_native_origins_nodup issuer count,?_⟩
    intro first firstMember second secondMember same
    have firstBound:=plain_origins_clock issuer 0 7 first firstMember
    obtain ⟨slice,_,inSlice⟩:=loop_native_origins_cases issuer count second secondMember
    have secondBound:=cycle_native_origins_clock issuer slice second inSlice
    have clockEq:=congrArg originClock same
    omega
  unfold activeNativeOrigins
  apply List.nodup_append.mpr
  refine ⟨entryLoop,plain_origins_nodup issuer _ 5,?_⟩
  intro first firstMember last lastMember same
  have lastBound:=plain_origins_clock issuer (92+15*count) 5 last lastMember
  have clockEq:=congrArg originClock same
  rcases List.mem_append.mp firstMember with initial|loop
  · have firstBound:=plain_origins_clock issuer 0 7 first initial
    omega
  · obtain ⟨slice,before,inSlice⟩:=loop_native_origins_cases issuer count first loop
    have firstBound:=cycle_native_origins_clock issuer slice first inSlice
    omega

theorem inactive_native_origins_nodup (issuer : ThreadId) :
    (inactiveNativeOrigins issuer).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨plain_origins_nodup issuer 0 7,plain_origins_nodup issuer 21 1,?_⟩
  intro first firstMember last lastMember same
  have firstBound:=plain_origins_clock issuer 0 7 first firstMember
  have lastBound:=plain_origins_clock issuer 21 1 last lastMember
  have clockEq:=congrArg originClock same
  omega

theorem active_native_origins_participant (issuer : ThreadId) (count : Nat) (origin : EventOrigin)
    (member : origin∈activeNativeOrigins issuer count) : origin.participant=.gpuThread issuer := by
  rcases List.mem_append.mp member with previous|output
  · rcases List.mem_append.mp previous with initial|loop
    · exact plain_origins_participant issuer 0 7 origin initial
    · exact loop_native_origins_participant issuer count origin loop
  · exact plain_origins_participant issuer _ 5 origin output

theorem inactive_native_origins_participant (issuer : ThreadId) (origin : EventOrigin)
    (member : origin∈inactiveNativeOrigins issuer) : origin.participant=.gpuThread issuer := by
  rcases List.mem_append.mp member with initial|output
  · exact plain_origins_participant issuer 0 7 origin initial
  · exact plain_origins_participant issuer 21 1 origin output

#print axioms actual_k_native_origins
#print axioms active_native_origins_nodup
#print axioms inactive_native_origins_nodup
end AmpereTiledMatmul.Witness
