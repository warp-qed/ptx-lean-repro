import Kernels.AmpereTiledMatmul.NativeBarrierGenerationAlignmentFrameProof
import Kernels.AmpereTiledMatmul.SliceBarrierSynchronizationProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The real matching generation aligns actual same-slice publication/reuse
barriers in the full enlarged graph; source positions do not select labels. -/
theorem active_arrival_record_get (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (phase : Fin 2) :
    (arrivalRecords (e.execution.threadEvents thread))[2*slice+phase.val]?=
      some (sliceBarrierRecord p thread 75 slice phase) := by
  rw [complete_arrival_records p profile initial a b pre larger extension e complete w constraints thread]
  simp only [active,Bool.false_eq_true,reduceIte]
  exact loop_arrival_records_get p thread 75 (p.k.toNat/16) slice phase before

theorem active_source_generation_get (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (phase : Fin 2) :
    (sourceGenerationList p profile initial larger e w thread)[2*slice+phase.val]?=
      some (arrivalGeneration (w.graph e) w.barriers (sliceBarrierRecord p thread 75 slice phase)) := by
  unfold sourceGenerationList
  rw [List.getElem?_map,active_arrival_record_get p profile initial a b pre larger extension e complete w constraints thread active slice before phase]
  rfl

theorem slice_generations_equal (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (sameCTA : ((geometry p).threadId first).cta=((geometry p).threadId second).cta)
    (slice : Nat) (before : slice<p.k.toNat/16) (phase : Fin 2) :
    arrivalGeneration (w.graph e) w.barriers (sliceBarrierRecord p first 75 slice phase)=
      arrivalGeneration (w.graph e) w.barriers (sliceBarrierRecord p second 75 slice phase) := by
  have lists:=active_generation_lists_equal p profile initial a b pre larger extension e complete w constraints first second firstActive secondActive sameCTA
  have slots:=congrArg (fun labels : List Nat=>labels[2*slice+phase.val]?) lists
  rw [active_source_generation_get p profile initial a b pre larger extension e complete w constraints first firstActive slice before phase,
    active_source_generation_get p profile initial a b pre larger extension e complete w constraints second secondActive slice before phase] at slots
  exact Option.some.inj slots

/-- The real publish (phase0) or reuse (phase1) arrival synchronizes with the
same K slice's actual peer return. The relation is derived, never added. -/
theorem slice_barrier_synchronizes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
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
    List.mem_of_getElem? (active_arrival_record_get p profile initial a b pre larger extension e complete w constraints second secondActive slice before phase)
  have firstGeneration:=arrival_generation_of_actual (w.graph e) w.barriers constraints.programPoints arrival
    (sliceBarrierRecord p first 75 slice phase).1 (sliceBarrierRecord p first 75 slice phase).2 arrived
  have secondGeneration:=source_generation_eq_return p profile initial a b pre larger extension e complete w constraints second
    (sliceBarrierRecord p second 75 slice phase) secondMember ret returned
  have sameGeneration : w.barriers.generation arrival=w.barriers.generation ret:=
    firstGeneration.symm.trans
      ((slice_generations_equal p profile initial a b pre larger extension e complete w constraints
        first second firstActive secondActive sameCTA slice before phase).trans secondGeneration)
  obtain ⟨arrivalEvent,arrivalHere,arrivalOrigin,arrivalKind⟩:=(w.graph e).arrival_info arrival
    (sliceBarrierRecord p first 75 slice phase).1 (sliceBarrierRecord p first 75 slice phase).2 arrived
  obtain ⟨returnEvent,returnHere,returnOrigin,returnKind⟩:=(w.graph e).return_info ret
    ⟨(sliceBarrierRecord p second 75 slice phase).1.thread,
      (sliceBarrierRecord p second 75 slice phase).1.instruction,1,1⟩
    (sliceBarrierRecord p second 75 slice phase).2 returned
  exact ⟨arrivalEvent,returnEvent,_,_,_,_,arrivalHere,returnHere,arrivalOrigin,returnOrigin,
    arrivalKind,returnKind,sameCTA,rfl,sameGeneration⟩

#print axioms slice_generations_equal
#print axioms slice_barrier_synchronizes
end AmpereTiledMatmul.NativeFrame
