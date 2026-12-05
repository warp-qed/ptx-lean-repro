import Kernels.AmpereTiledMatmul.WitnessLdSliceProjectionProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Exact source controls in dynamic instruction order: the two loads of
each K slice are distinct events. This is proof notation only. -/
def sourceLdPoints (p : Params) (thread : ThreadCoord (geometry p)) (count : Nat) : List ProgramPoint:=
  (List.range (2*count)).map
    (fun index=>⟨(geometry p).threadId thread,83+15*(index/2)+index%2,0,0⟩)

theorem source_ld_points_succ (p : Params) (thread : ThreadCoord (geometry p)) (count : Nat) :
    sourceLdPoints p thread (count+1)=sourceLdPoints p thread count++
      [⟨(geometry p).threadId thread,83+15*count,0,0⟩,
       ⟨(geometry p).threadId thread,84+15*count,0,0⟩] := by
  have twice : 2*(count+1)=2*count+1+1:=by omega
  have d0 : 2*count/2=count:=by omega
  have d1 : (2*count+1)/2=count:=by omega
  have m0 : 2*count%2=0:=by omega
  have m1 : (2*count+1)%2=1:=by omega
  have clock : 83+15*count+1=84+15*count:=by omega
  unfold sourceLdPoints
  rw [twice,List.range_succ,List.range_succ]
  simp only [List.map_append,List.map_cons,List.map_nil,d0,d1,m0,m1,
    Nat.add_zero,clock,List.append_assoc,List.singleton_append,List.nil_append]

theorem source_ld_points_nodup (p : Params) (thread : ThreadCoord (geometry p)) (count : Nat) :
    (sourceLdPoints p thread count).Nodup := by
  unfold sourceLdPoints
  apply (show (List.range (2*count)).Nodup from List.nodup_range).map
  intro first second same
  have clock:=congrArg ProgramPoint.instruction same
  change 83+15*(first/2)+first%2=83+15*(second/2)+second%2 at clock
  omega

theorem source_ld_points_thread (p : Params) (thread : ThreadCoord (geometry p)) (count : Nat)
    (point : ProgramPoint) (member : point∈sourceLdPoints p thread count) :
    point.thread=(geometry p).threadId thread := by
  obtain ⟨index,_,rfl⟩:=List.mem_map.mp member
  rfl

theorem source_ld_points_cases (p : Params) (thread : ThreadCoord (geometry p)) (count : Nat)
    (point : ProgramPoint) (member : point∈sourceLdPoints p thread count) :
    ∃ slice,slice<count ∧
      (point=⟨(geometry p).threadId thread,83+15*slice,0,0⟩ ∨
       point=⟨(geometry p).threadId thread,84+15*slice,0,0⟩) := by
  obtain ⟨index,indexMember,rfl⟩:=List.mem_map.mp member
  have bound:=List.mem_range.mp indexMember
  refine ⟨index/2,by omega,?_⟩
  by_cases first : index%2=0
  · exact Or.inl (by simp only [first,Nat.add_zero])
  · have second : index%2=1:=by omega
    right
    rw [second]
    congr 1
    omega

theorem actual_k_ld_projection (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    ∀ count,count≤p.k.toNat/16 →
      ldPoints (runState p profile c.thread (chosenOracle p c tail) (75+15*count)).events=
        sourceLdPoints p c.thread count := by
  intro count
  induction count with
  | zero=>
    intro _
    have runEntry : runState p profile c.thread (chosenOracle p c tail) 75=entry p c.thread:=by
      unfold chosenOracle
      exact actual_entry p profile c.thread _ c.active
    simp only [Nat.mul_zero,Nat.add_zero,runEntry]
    exact entry_ld_points p c.thread
  | succ count ih=>
    intro bound
    rw [actual_slice_ld_projection p profile c tail count (by omega),ih (by omega)]
    exact (source_ld_points_succ p c.thread count).symm

theorem actual_full_k_ld_projection (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    ldPoints (runState p profile c.thread (chosenOracle p c tail) (75+15*(p.k.toNat/16))).events=
      sourceLdPoints p c.thread (p.k.toNat/16) :=
  actual_k_ld_projection p profile c tail _ le_rfl

#print axioms source_ld_points_nodup
#print axioms source_ld_points_cases
#print axioms actual_k_ld_projection
end AmpereTiledMatmul.Witness
