import Kernels.AmpereTiledMatmul.BarrierGenerationAlignmentProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def sliceBarrierRecord (p : Params) (thread : ThreadCoord (geometry p))
    (index slice : Nat) (phase : Fin 2) : ProgramPoint × BarrierUse :=
  (⟨(geometry p).threadId thread,index+15*slice+(if phase.val=0 then 7 else 11),0,0⟩,⟨0,none,true⟩)

theorem loop_arrival_records_get (p : Params) (thread : ThreadCoord (geometry p)) (index count : Nat) :
    ∀ slice (phase : Fin 2),slice<count →
      (loopArrivalRecords p thread index count)[2*slice+phase.val]?=
        some (sliceBarrierRecord p thread index slice phase) := by
  induction count with
  | zero=>intro slice phase before;omega
  | succ count ih=>
    intro slice phase before
    by_cases earlier : slice<count
    · have inPrevious : 2*slice+phase.val<(loopArrivalRecords p thread index count).length:=by
        rw [loop_arrival_records_length]
        have phaseBound:=phase.isLt
        omega
      rw [loopArrivalRecords,List.getElem?_append_left inPrevious]
      exact ih slice phase earlier
    · have same : slice=count:=by omega
      subst slice
      have inTail : (loopArrivalRecords p thread index count).length≤2*count+phase.val:=by
        rw [loop_arrival_records_length]
        omega
      rw [loopArrivalRecords,List.getElem?_append_right inTail,loop_arrival_records_length]
      have subtract : 2*count+phase.val-2*count=phase.val:=by omega
      rw [subtract]
      fin_cases phase <;> rfl

theorem consistent_active_arrival_record_get (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (phase : Fin 2) :
    (arrivalRecords (e.execution.threadEvents thread))[2*slice+phase.val]?=
      some (sliceBarrierRecord p thread 75 slice phase) := by
  rw [consistent_complete_arrival_records p profile initial a b pre e consistent complete w constraints thread]
  simp only [active,Bool.false_eq_true,reduceIte]
  exact loop_arrival_records_get p thread 75 (p.k.toNat/16) slice phase before

theorem consistent_active_source_generation_get (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (phase : Fin 2) :
    (sourceGenerationList p profile initial e w thread)[2*slice+phase.val]?=
      some (arrivalGeneration (w.graph e) w.barriers (sliceBarrierRecord p thread 75 slice phase)) := by
  unfold sourceGenerationList
  rw [List.getElem?_map,consistent_active_arrival_record_get p profile initial a b pre e consistent complete w constraints thread active slice before phase]
  rfl

theorem consistent_slice_generations_equal (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (sameCTA : ((geometry p).threadId first).cta=((geometry p).threadId second).cta)
    (slice : Nat) (before : slice<p.k.toNat/16) (phase : Fin 2) :
    arrivalGeneration (w.graph e) w.barriers (sliceBarrierRecord p first 75 slice phase)=
      arrivalGeneration (w.graph e) w.barriers (sliceBarrierRecord p second 75 slice phase) := by
  have lists:=consistent_active_generation_lists_equal p profile initial a b pre e consistent complete w constraints first second firstActive secondActive sameCTA
  have slots:=congrArg (fun labels : List Nat=>labels[2*slice+phase.val]?) lists
  rw [consistent_active_source_generation_get p profile initial a b pre e consistent complete w constraints first firstActive slice before phase,
    consistent_active_source_generation_get p profile initial a b pre e consistent complete w constraints second secondActive slice before phase] at slots
  exact Option.some.inj slots

/-- The real publish (phase0) or reuse (phase1) arrival synchronizes with the
same K slice's actual peer return. The relation is derived, never added. -/
theorem consistent_slice_barrier_synchronizes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (sameCTA : ((geometry p).threadId first).cta=((geometry p).threadId second).cta)
    (slice : Nat) (before : slice<p.k.toNat/16) (phase : Fin 2)
    (arrival ret : Nat)
    (arrived : (w.graph e).barrierArrival? arrival=some (sliceBarrierRecord p first 75 slice phase))
    (returned : (w.graph e).barrierReturn? ret=some
      (⟨(sliceBarrierRecord p second 75 slice phase).1.thread,
        (sliceBarrierRecord p second 75 slice phase).1.instruction,1,1⟩,
        (sliceBarrierRecord p second 75 slice phase).2)) :
    (w.graph e).barrierSW w.barriers arrival ret := by
  have secondMember : sliceBarrierRecord p second 75 slice phase∈arrivalRecords (e.execution.threadEvents second):=
    List.mem_of_getElem? (consistent_active_arrival_record_get p profile initial a b pre e consistent complete w constraints second secondActive slice before phase)
  have firstGeneration:=arrival_generation_of_actual (w.graph e) w.barriers constraints.programPoints arrival
    (sliceBarrierRecord p first 75 slice phase).1 (sliceBarrierRecord p first 75 slice phase).2 arrived
  have secondGeneration:=source_generation_eq_return p profile initial a b pre e consistent complete w constraints second
    (sliceBarrierRecord p second 75 slice phase) secondMember ret returned
  have sameGeneration : w.barriers.generation arrival=w.barriers.generation ret:=
    firstGeneration.symm.trans
      ((consistent_slice_generations_equal p profile initial a b pre e consistent complete w constraints
        first second firstActive secondActive sameCTA slice before phase).trans secondGeneration)
  obtain ⟨arrivalEvent,arrivalHere,arrivalOrigin,arrivalKind⟩:=(w.graph e).arrival_info arrival
    (sliceBarrierRecord p first 75 slice phase).1 (sliceBarrierRecord p first 75 slice phase).2 arrived
  obtain ⟨returnEvent,returnHere,returnOrigin,returnKind⟩:=(w.graph e).return_info ret
    ⟨(sliceBarrierRecord p second 75 slice phase).1.thread,
      (sliceBarrierRecord p second 75 slice phase).1.instruction,1,1⟩
    (sliceBarrierRecord p second 75 slice phase).2 returned
  exact ⟨arrivalEvent,returnEvent,_,_,_,_,arrivalHere,returnHere,arrivalOrigin,returnOrigin,
    arrivalKind,returnKind,sameCTA,rfl,sameGeneration⟩

#print axioms loop_arrival_records_get
#print axioms consistent_slice_generations_equal
#print axioms consistent_slice_barrier_synchronizes
end AmpereTiledMatmul.Verification
