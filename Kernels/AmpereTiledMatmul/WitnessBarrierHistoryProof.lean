import Kernels.AmpereTiledMatmul.WitnessBarrierSliceProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def sourceBarrierPoint (p : Params) (thread : ThreadCoord (geometry p)) (slice : Nat)
    (side returning : Bool) : ProgramPoint:=
  ⟨(geometry p).threadId thread,(if side then 86 else 82)+15*slice,
    barrierSlot returning,barrierSlot returning⟩

def sourceBarrierRecords (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (count : Nat) : List (ProgramPoint × BarrierUse):=
  (List.range (2*count)).map (fun index=>
    (⟨(geometry p).threadId thread,82+15*(index/2)+4*(index%2),
      barrierSlot returning,barrierSlot returning⟩,⟨0,none,true⟩))

theorem source_barrier_records_succ (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (count : Nat) :
    sourceBarrierRecords returning p thread (count+1)=sourceBarrierRecords returning p thread count++
      [(sourceBarrierPoint p thread count false returning,⟨0,none,true⟩),
       (sourceBarrierPoint p thread count true returning,⟨0,none,true⟩)] := by
  have twice : 2*(count+1)=2*count+1+1:=by omega
  have d0 : 2*count/2=count:=by omega
  have d1 : (2*count+1)/2=count:=by omega
  have m0 : 2*count%2=0:=by omega
  have m1 : (2*count+1)%2=1:=by omega
  have clock : 82+15*count+4=86+15*count:=by omega
  unfold sourceBarrierRecords sourceBarrierPoint
  rw [twice,List.range_succ,List.range_succ]
  simp only [List.map_append,List.map_cons,List.map_nil,d0,d1,m0,m1,
    Nat.mul_zero,Nat.mul_one,Nat.add_zero,clock,Bool.false_eq_true,ite_false,ite_true,
    List.append_assoc,List.singleton_append,List.nil_append]

theorem source_barrier_records_nodup (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (count : Nat) :
    (sourceBarrierRecords returning p thread count).Nodup := by
  unfold sourceBarrierRecords
  apply (show (List.range (2*count)).Nodup from List.nodup_range).map
  intro first second same
  have clock:=congrArg (fun record : ProgramPoint × BarrierUse=>record.1.instruction) same
  change 82+15*(first/2)+4*(first%2)=82+15*(second/2)+4*(second%2) at clock
  omega

theorem source_barrier_records_thread (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (count : Nat)
    (record : ProgramPoint × BarrierUse) (member : record∈sourceBarrierRecords returning p thread count) :
    record.1.thread=(geometry p).threadId thread := by
  obtain ⟨index,_,rfl⟩:=List.mem_map.mp member
  rfl

theorem source_barrier_records_cases (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (count : Nat)
    (record : ProgramPoint × BarrierUse) (member : record∈sourceBarrierRecords returning p thread count) :
    ∃ slice,slice<count ∧ ∃ side,
      record=(sourceBarrierPoint p thread slice side returning,⟨0,none,true⟩) := by
  obtain ⟨index,indexMember,rfl⟩:=List.mem_map.mp member
  have bound:=List.mem_range.mp indexMember
  refine ⟨index/2,by omega,?_⟩
  by_cases first : index%2=0
  · exact ⟨false,by simp only [sourceBarrierPoint,Bool.false_eq_true,ite_false,first,Nat.mul_zero,Nat.add_zero]⟩
  · have second : index%2=1:=by omega
    refine ⟨true,?_⟩
    simp only [sourceBarrierPoint,ite_true,second,Nat.mul_one]
    congr 2
    omega

theorem source_barrier_record_mem (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (count : Nat) (slice : Fin count) (side : Bool) :
    (sourceBarrierPoint p thread slice.val side returning,⟨0,none,true⟩)∈
      sourceBarrierRecords returning p thread count := by
  unfold sourceBarrierRecords
  let index:=2*slice.val+(if side then 1 else 0)
  apply List.mem_map.mpr
  refine ⟨index,List.mem_range.mpr ?_,?_⟩
  · have bound:=slice.isLt
    cases side <;> simp only [index,Bool.false_eq_true,ite_false,ite_true] <;> omega
  · have d : index/2=slice.val:=by cases side <;> simp only [index,Bool.false_eq_true,ite_false,ite_true] <;> omega
    have m : index%2=(if side then 1 else 0):=by
      cases side <;> simp only [index,Bool.false_eq_true,ite_false,ite_true] <;> omega
    simp only [d,m,sourceBarrierPoint]
    cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero]
    all_goals congr 2 <;> omega

theorem actual_k_barrier_records (returning : Bool) (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    ∀ count,count≤p.k.toNat/16 →
      barrierRecords returning (runState p profile c.thread (chosenOracle p c tail) (75+15*count)).events=
        sourceBarrierRecords returning p c.thread count := by
  intro count
  induction count with
  | zero=>
    intro _
    have runEntry : runState p profile c.thread (chosenOracle p c tail) 75=entry p c.thread:=by
      unfold chosenOracle
      exact actual_entry p profile c.thread _ c.active
    simp only [Nat.mul_zero,Nat.add_zero,runEntry]
    exact entry_barrier_records returning p c.thread
  | succ count ih=>
    intro bound
    rw [actual_slice_barrier_records returning p profile c tail count (by omega),ih (by omega)]
    exact (source_barrier_records_succ returning p c.thread count).symm

theorem actual_full_k_barrier_records (returning : Bool) (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    barrierRecords returning (runState p profile c.thread (chosenOracle p c tail) (75+15*(p.k.toNat/16))).events=
      sourceBarrierRecords returning p c.thread (p.k.toNat/16) :=
  actual_k_barrier_records returning p profile c tail _ le_rfl

#print axioms source_barrier_records_nodup
#print axioms source_barrier_record_mem
#print axioms actual_k_barrier_records
end AmpereTiledMatmul.Witness
