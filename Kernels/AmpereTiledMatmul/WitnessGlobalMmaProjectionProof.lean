import Kernels.AmpereTiledMatmul.WitnessMmaFinalProjectionProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def activeMmaPoints (p : Params) (thread : ThreadCoord (geometry p)) : List ProgramPoint:=
  if tileInactive p thread p.m p.n then [] else sourceMmaPoints p thread (p.k.toNat/16)
def launchMmaPoints (p : Params) : List ProgramPoint:=
  (geometry p).threadCoords.flatMap (activeMmaPoints p)

theorem active_mma_points_nodup (p : Params) (thread : ThreadCoord (geometry p)) :
    (activeMmaPoints p thread).Nodup := by
  cases inactive : tileInactive p thread p.m p.n <;>
    simp only [activeMmaPoints,inactive,↓reduceIte]
  · exact source_mma_points_nodup p thread _
  · exact List.nodup_nil

theorem active_mma_points_thread (p : Params) (thread : ThreadCoord (geometry p))
    (point : ProgramPoint) (member : point∈activeMmaPoints p thread) :
    point.thread=(geometry p).threadId thread := by
  cases inactive : tileInactive p thread p.m p.n <;>
    simp only [activeMmaPoints,inactive,↓reduceIte] at member
  · exact source_mma_points_thread p thread _ point member
  · exact False.elim (List.not_mem_nil member)

theorem thread_mma_lists_nodup (p : Params) (threads : List (ThreadCoord (geometry p))) (unique : threads.Nodup) :
    (threads.flatMap (activeMmaPoints p)).Nodup := by
  induction threads with
  | nil=>exact List.nodup_nil
  | cons thread rest ih=>
    obtain ⟨absent,restUnique⟩:=List.nodup_cons.mp unique
    simp only [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨active_mma_points_nodup p thread,ih restUnique,?_⟩
    intro point first other remaining equal
    subst other
    obtain ⟨peer,peerMember,second⟩:=List.mem_flatMap.mp remaining
    have sameId : (geometry p).threadId thread=(geometry p).threadId peer:=
      (active_mma_points_thread p thread point first).symm.trans
        (active_mma_points_thread p peer point second)
    have sameThread:= (geometry p).threadId_injective sameId
    subst peer
    exact absent peerMember

theorem launch_mma_points_nodup (p : Params) : (launchMmaPoints p).Nodup :=
  thread_mma_lists_nodup p _ (geometry p).threadCoords_nodup

theorem observed_mma_projection (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    mmaPoints (observed p profile initial a b pre).events=launchMmaPoints p := by
  let e:=observed p profile initial a b pre
  have native : mmaPoints e.execution.events=launchMmaPoints p:=by
    unfold ExecutionCandidate.events
    dsimp only [kernel]
    unfold mmaPoints
    rw [List.filterMap_flatMap]
    apply congrArg (fun f : ThreadCoord (geometry p) → List ProgramPoint=>(geometry p).threadCoords.flatMap f)
    funext thread
    exact execution_thread_mma_projection p profile initial a b pre thread
  have observers : mmaPoints e.observerEvents=[]:=by
    simp [ObservedExecution.observerEvents,mmaPoints,List.filterMap_map,Function.comp_def,
      observerEvent,mmaEventPoint]
  change mmaPoints
    ([⟨.boundary p.launch,.boundary .kernelStart⟩]++e.execution.events++
      [⟨.boundary p.launch,.boundary .kernelEnd⟩]++e.observerEvents)=_
  simp only [mma_points_append]
  change []++mmaPoints e.execution.events++[]++mmaPoints e.observerEvents=_
  rw [observers,native]
  simp only [List.nil_append,List.append_nil]

theorem observed_mma_projection_nodup (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    (mmaPoints (observed p profile initial a b pre).events).Nodup := by
  rw [observed_mma_projection]
  exact launch_mma_points_nodup p

#print axioms launch_mma_points_nodup
#print axioms observed_mma_projection
#print axioms observed_mma_projection_nodup
end AmpereTiledMatmul.Witness
