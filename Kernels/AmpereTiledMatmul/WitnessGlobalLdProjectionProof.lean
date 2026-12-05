import Kernels.AmpereTiledMatmul.WitnessLdFinalProjectionProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def activeLdPoints (p : Params) (thread : ThreadCoord (geometry p)) : List ProgramPoint:=
  if tileInactive p thread p.m p.n then [] else sourceLdPoints p thread (p.k.toNat/16)
def launchLdPoints (p : Params) : List ProgramPoint:=
  (geometry p).threadCoords.flatMap (activeLdPoints p)

theorem active_ld_points_nodup (p : Params) (thread : ThreadCoord (geometry p)) :
    (activeLdPoints p thread).Nodup := by
  cases inactive : tileInactive p thread p.m p.n <;>
    simp only [activeLdPoints,inactive,↓reduceIte]
  · exact source_ld_points_nodup p thread _
  · exact List.nodup_nil

theorem active_ld_points_thread (p : Params) (thread : ThreadCoord (geometry p))
    (point : ProgramPoint) (member : point∈activeLdPoints p thread) :
    point.thread=(geometry p).threadId thread := by
  cases inactive : tileInactive p thread p.m p.n <;>
    simp only [activeLdPoints,inactive,↓reduceIte] at member
  · exact source_ld_points_thread p thread _ point member
  · exact False.elim (List.not_mem_nil member)

theorem thread_ld_lists_nodup (p : Params) (threads : List (ThreadCoord (geometry p))) (unique : threads.Nodup) :
    (threads.flatMap (activeLdPoints p)).Nodup := by
  induction threads with
  | nil=>exact List.nodup_nil
  | cons thread rest ih=>
    obtain ⟨absent,restUnique⟩:=List.nodup_cons.mp unique
    simp only [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨active_ld_points_nodup p thread,ih restUnique,?_⟩
    intro point first other remaining equal
    subst other
    obtain ⟨peer,peerMember,second⟩:=List.mem_flatMap.mp remaining
    have sameId : (geometry p).threadId thread=(geometry p).threadId peer:=
      (active_ld_points_thread p thread point first).symm.trans
        (active_ld_points_thread p peer point second)
    have sameThread:= (geometry p).threadId_injective sameId
    subst peer
    exact absent peerMember

theorem launch_ld_points_nodup (p : Params) : (launchLdPoints p).Nodup :=
  thread_ld_lists_nodup p _ (geometry p).threadCoords_nodup

theorem observed_ld_projection (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    ldPoints (observed p profile initial a b pre).events=launchLdPoints p := by
  let e:=observed p profile initial a b pre
  have native : ldPoints e.execution.events=launchLdPoints p:=by
    unfold ExecutionCandidate.events
    dsimp only [kernel]
    unfold ldPoints
    rw [List.filterMap_flatMap]
    apply congrArg (fun f : ThreadCoord (geometry p) → List ProgramPoint=>(geometry p).threadCoords.flatMap f)
    funext thread
    exact execution_thread_ld_projection p profile initial a b pre thread
  have observers : ldPoints e.observerEvents=[]:=by
    simp [ObservedExecution.observerEvents,ldPoints,List.filterMap_map,Function.comp_def,
      observerEvent,ldEventPoint]
  change ldPoints
    ([⟨.boundary p.launch,.boundary .kernelStart⟩]++e.execution.events++
      [⟨.boundary p.launch,.boundary .kernelEnd⟩]++e.observerEvents)=_
  simp only [ld_points_append]
  change []++ldPoints e.execution.events++[]++ldPoints e.observerEvents=_
  rw [observers,native]
  simp only [List.nil_append,List.append_nil]

theorem observed_ld_projection_nodup (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    (ldPoints (observed p profile initial a b pre).events).Nodup := by
  rw [observed_ld_projection]
  exact launch_ld_points_nodup p

#print axioms launch_ld_points_nodup
#print axioms observed_ld_projection
#print axioms observed_ld_projection_nodup
end AmpereTiledMatmul.Witness
