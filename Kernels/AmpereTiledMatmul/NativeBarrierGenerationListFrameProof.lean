import Kernels.AmpereTiledMatmul.NativeBarrierPairFrameProof
import Kernels.AmpereTiledMatmul.BarrierGenerationListProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Source arrival labels come from the SAME actual graph and unchanged
matching witness. They are not assigned by source position. -/
theorem source_arrival_has_graph_return (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (record : ProgramPoint × BarrierUse)
    (member : record∈arrivalRecords (e.execution.threadEvents thread)) :
    ∃ ret,(w.graph e).barrierReturn? ret=
      some (⟨record.1.thread,record.1.instruction,1,1⟩,record.2) := by
  rw [complete_arrival_records p profile initial a b pre larger extension e complete w constraints thread] at member
  cases active : tileInactive p thread p.m p.n with
  | true=>simp [active] at member
  | false=>
    simp only [active,Bool.false_eq_true,reduceIte] at member
    obtain ⟨slice,before,shape⟩:=loop_arrival_record_cases p thread 75 (p.k.toNat/16) record member
    obtain ⟨publishArrival,publishReturn,reuseArrival,reuseReturn,publishHere,publishReturned,reuseHere,reuseReturned⟩:=
      actual_slice_barrier_pairs p profile initial a b pre larger extension e complete w constraints thread active slice before
    rcases shape with rfl | rfl
    · exact ⟨publishReturn,publishReturned⟩
    · exact ⟨reuseReturn,reuseReturned⟩


noncomputable def sourceGenerationList (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) : List Nat :=
  (arrivalRecords (e.execution.threadEvents thread)).map (arrivalGeneration (w.graph e) w.barriers)


theorem source_arrival_records_ordered (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) :
    (arrivalRecords (e.execution.threadEvents thread)).Pairwise
      (fun first last=>first.1.instruction<last.1.instruction) := by
  rw [complete_arrival_records p profile initial a b pre larger extension e complete w constraints thread]
  cases active : tileInactive p thread p.m p.n with
  | true=>simp [active]
  | false=>
    simp only [active,Bool.false_eq_true,reduceIte]
    exact loop_arrival_records_ordered p thread 75 (p.k.toNat/16)


theorem source_generations_ordered (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) :
    (sourceGenerationList p profile initial larger e w thread).Pairwise (· < ·) := by
  unfold sourceGenerationList
  apply List.pairwise_map.mpr
  have ordered:=source_arrival_records_ordered p profile initial a b pre larger extension e complete w constraints thread
  apply List.Pairwise.imp_of_mem _ ordered
  intro first last firstMember lastMember before
  obtain ⟨firstId,firstHere⟩:=source_arrival_has_graph_id p profile initial larger e w thread first.1 first.2 firstMember
  obtain ⟨lastId,lastHere⟩:=source_arrival_has_graph_id p profile initial larger e w thread last.1 last.2 lastMember
  have firstMeta:=arrival_record_metadata p profile initial a b pre larger extension e complete w constraints thread first.1 first.2 firstMember
  have lastMeta:=arrival_record_metadata p profile initial a b pre larger extension e complete w constraints thread last.1 last.2 lastMember
  have sameThread : first.1.thread=last.1.thread:=firstMeta.1.trans lastMeta.1.symm
  have sameResource : first.2.resource=last.2.resource:=by rw [firstMeta.2.1,lastMeta.2.1]
  have po : (w.graph e).po firstId lastId:=
    ⟨first.1,last.1,barrier_arrival_program_point _ _ _ _ firstHere,
      barrier_arrival_program_point _ _ _ _ lastHere,sameThread,Or.inl before⟩
  rw [arrival_generation_of_actual _ _ constraints.programPoints firstId _ _ firstHere,
    arrival_generation_of_actual _ _ constraints.programPoints lastId _ _ lastHere]
  exact constraints.barriers.generationOrder firstId lastId first.1 last.1 first.2 last.2
    firstHere lastHere sameThread sameResource po


theorem active_source_generation_length (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    (sourceGenerationList p profile initial larger e w thread).length=2*(p.k.toNat/16) := by
  simp only [sourceGenerationList,List.length_map]
  exact active_arrival_count p profile initial a b pre larger extension e complete w constraints thread active


#print axioms source_arrival_has_graph_return
#print axioms source_generations_ordered
#print axioms active_source_generation_length
end AmpereTiledMatmul.NativeFrame
