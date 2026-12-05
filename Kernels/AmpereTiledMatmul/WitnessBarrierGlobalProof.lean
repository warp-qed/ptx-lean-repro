import Kernels.AmpereTiledMatmul.WitnessBarrierFinalProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def activeBarrierRecords (returning : Bool) (p : Params) (thread : ThreadCoord (geometry p)) :
    List (ProgramPoint × BarrierUse):=
  if tileInactive p thread p.m p.n then [] else sourceBarrierRecords returning p thread (p.k.toNat/16)
def launchBarrierRecords (returning : Bool) (p : Params) : List (ProgramPoint × BarrierUse):=
  (geometry p).threadCoords.flatMap (activeBarrierRecords returning p)

theorem active_barrier_records_nodup (returning : Bool) (p : Params) (thread : ThreadCoord (geometry p)) :
    (activeBarrierRecords returning p thread).Nodup := by
  cases inactive : tileInactive p thread p.m p.n <;>
    simp only [activeBarrierRecords,inactive,↓reduceIte]
  · exact source_barrier_records_nodup returning p thread _
  · exact List.nodup_nil

theorem active_barrier_records_thread (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (record : ProgramPoint × BarrierUse)
    (member : record∈activeBarrierRecords returning p thread) :
    record.1.thread=(geometry p).threadId thread := by
  cases inactive : tileInactive p thread p.m p.n <;>
    simp only [activeBarrierRecords,inactive,↓reduceIte] at member
  · exact source_barrier_records_thread returning p thread _ record member
  · exact False.elim (List.not_mem_nil member)

theorem thread_barrier_lists_nodup (returning : Bool) (p : Params)
    (threads : List (ThreadCoord (geometry p))) (unique : threads.Nodup) :
    (threads.flatMap (activeBarrierRecords returning p)).Nodup := by
  induction threads with
  | nil=>exact List.nodup_nil
  | cons thread rest ih=>
    obtain ⟨absent,restUnique⟩:=List.nodup_cons.mp unique
    simp only [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨active_barrier_records_nodup returning p thread,ih restUnique,?_⟩
    intro record first other remaining equal
    subst other
    obtain ⟨peer,peerMember,second⟩:=List.mem_flatMap.mp remaining
    have sameId : (geometry p).threadId thread=(geometry p).threadId peer:=
      (active_barrier_records_thread returning p thread record first).symm.trans
        (active_barrier_records_thread returning p peer record second)
    have sameThread:= (geometry p).threadId_injective sameId
    subst peer
    exact absent peerMember

theorem launch_barrier_records_nodup (returning : Bool) (p : Params) :
    (launchBarrierRecords returning p).Nodup :=
  thread_barrier_lists_nodup returning p _ (geometry p).threadCoords_nodup

theorem observed_barrier_projection (returning : Bool) (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) :
    barrierRecords returning (observed p profile initial a b pre).events=launchBarrierRecords returning p := by
  let e:=observed p profile initial a b pre
  have native : barrierRecords returning e.execution.events=launchBarrierRecords returning p:=by
    unfold ExecutionCandidate.events
    dsimp only [kernel]
    unfold barrierRecords
    rw [List.filterMap_flatMap]
    apply congrArg (fun f : ThreadCoord (geometry p) → List (ProgramPoint × BarrierUse)=>
      (geometry p).threadCoords.flatMap f)
    funext thread
    exact execution_thread_barrier_records returning p profile initial a b pre thread
  have observers : barrierRecords returning e.observerEvents=[]:=by
    cases returning <;> simp [ObservedExecution.observerEvents,barrierRecords,List.filterMap_map,Function.comp_def,
      observerEvent,barrierProjection,Event.barrierArrival?,Event.barrierReturn?]
  have head : barrierRecords returning [⟨.boundary p.launch,.boundary .kernelStart⟩]=[]:=by
    cases returning <;> rfl
  have tail : barrierRecords returning [⟨.boundary p.launch,.boundary .kernelEnd⟩]=[]:=by
    cases returning <;> rfl
  change barrierRecords returning
    ([⟨.boundary p.launch,.boundary .kernelStart⟩]++e.execution.events++
      [⟨.boundary p.launch,.boundary .kernelEnd⟩]++e.observerEvents)=_
  simp only [barrier_records_append]
  rw [head,tail,observers,native]
  simp only [List.nil_append,List.append_nil]

theorem observed_barrier_projection_nodup (returning : Bool) (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) :
    (barrierRecords returning (observed p profile initial a b pre).events).Nodup := by
  rw [observed_barrier_projection]
  exact launch_barrier_records_nodup returning p

#print axioms observed_barrier_projection
#print axioms observed_barrier_projection_nodup
end AmpereTiledMatmul.Witness
