import Kernels.AmpereTiledMatmul.BarrierPairExecutionProof
import Common.Proof.Execution.Collectives.BarrierGenerationRules

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem loop_arrival_record_cases (p : Params) (thread : ThreadCoord (geometry p)) (index count : Nat) :
    ∀ record∈loopArrivalRecords p thread index count,∃ slice,slice<count ∧
      (record=(⟨(geometry p).threadId thread,index+15*slice+7,0,0⟩,⟨0,none,true⟩) ∨
       record=(⟨(geometry p).threadId thread,index+15*slice+11,0,0⟩,⟨0,none,true⟩)) := by
  induction count with
  | zero=>intro record member;simp [loopArrivalRecords] at member
  | succ count ih=>
    intro record member
    simp only [loopArrivalRecords,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with old | rfl | rfl
    · obtain ⟨slice,before,shape⟩:=ih record old
      exact ⟨slice,by omega,shape⟩
    · exact ⟨count,by omega,Or.inl rfl⟩
    · exact ⟨count,by omega,Or.inr rfl⟩

theorem source_arrival_has_graph_return (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (record : ProgramPoint × BarrierUse)
    (member : record∈arrivalRecords (e.execution.threadEvents thread)) :
    ∃ ret,(w.graph e).barrierReturn? ret=
      some (⟨record.1.thread,record.1.instruction,1,1⟩,record.2) := by
  rw [consistent_complete_arrival_records p profile initial a b pre e consistent complete w constraints thread] at member
  cases active : tileInactive p thread p.m p.n with
  | true=>simp [active] at member
  | false=>
    simp only [active,Bool.false_eq_true,reduceIte] at member
    obtain ⟨slice,before,shape⟩:=loop_arrival_record_cases p thread 75 (p.k.toNat/16) record member
    obtain ⟨publishArrival,publishReturn,reuseArrival,reuseReturn,publishHere,publishReturned,reuseHere,reuseReturned⟩:=
      consistent_actual_slice_barrier_pairs p profile initial a b pre e consistent complete w constraints thread active slice before
    rcases shape with rfl | rfl
    · exact ⟨publishReturn,publishReturned⟩
    · exact ⟨reuseReturn,reuseReturned⟩

theorem barrier_arrival_program_point (g : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (use : BarrierUse) (here : g.barrierArrival? id=some (point,use)) :
    g.programPoint id=some point := by
  obtain ⟨event,found,origin,_⟩:=g.arrival_info id point use here
  simp [ExecutionGraph.programPoint,found,Event.programPoint,origin,EventOrigin.programPoint]

/-- Proof-only selector of an actual matching label. The default is used only
outside the arrival domain; every application below supplies an actual event. -/
noncomputable def arrivalGeneration (g : ExecutionGraph SymbolicByte) (matching : BarrierMatching)
    (record : ProgramPoint × BarrierUse) : Nat := by
  classical
  exact if present : ∃ id,g.barrierArrival? id=some record then
    matching.generation (Classical.choose present) else 0

theorem arrival_generation_of_actual (g : ExecutionGraph SymbolicByte) (matching : BarrierMatching)
    (unique : g.uniqueProgramPoints) (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (here : g.barrierArrival? id=some (point,use)) :
    arrivalGeneration g matching (point,use)=matching.generation id := by
  classical
  have present : ∃ actual,g.barrierArrival? actual=some (point,use):=⟨id,here⟩
  have chosen:=Classical.choose_spec present
  have same : Classical.choose present=id:=
    unique _ _ point (barrier_arrival_program_point g _ point use chosen)
      (barrier_arrival_program_point g id point use here)
  simp only [arrivalGeneration,dif_pos present,same]

noncomputable def sourceGenerationList (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) : List Nat :=
  (arrivalRecords (e.execution.threadEvents thread)).map (arrivalGeneration (w.graph e) w.barriers)

theorem consistent_source_arrival_records_ordered (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) :
    (arrivalRecords (e.execution.threadEvents thread)).Pairwise
      (fun first last=>first.1.instruction<last.1.instruction) := by
  rw [consistent_complete_arrival_records p profile initial a b pre e consistent complete w constraints thread]
  cases active : tileInactive p thread p.m p.n with
  | true=>simp [active]
  | false=>
    simp only [active,Bool.false_eq_true,reduceIte]
    exact loop_arrival_records_ordered p thread 75 (p.k.toNat/16)

theorem consistent_source_generations_ordered (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) :
    (sourceGenerationList p profile initial e w thread).Pairwise (· < ·) := by
  unfold sourceGenerationList
  apply List.pairwise_map.mpr
  have ordered:=consistent_source_arrival_records_ordered p profile initial a b pre e consistent complete w constraints thread
  apply List.Pairwise.imp_of_mem _ ordered
  intro first last firstMember lastMember before
  obtain ⟨firstId,firstHere⟩:=source_arrival_has_graph_id p profile initial e w thread first.1 first.2 firstMember
  obtain ⟨lastId,lastHere⟩:=source_arrival_has_graph_id p profile initial e w thread last.1 last.2 lastMember
  have firstMeta:=consistent_arrival_record_metadata p profile initial a b pre e consistent complete w constraints thread first.1 first.2 firstMember
  have lastMeta:=consistent_arrival_record_metadata p profile initial a b pre e consistent complete w constraints thread last.1 last.2 lastMember
  have sameThread : first.1.thread=last.1.thread:=firstMeta.1.trans lastMeta.1.symm
  have sameResource : first.2.resource=last.2.resource:=by rw [firstMeta.2.1,lastMeta.2.1]
  have po : (w.graph e).po firstId lastId:=
    ⟨first.1,last.1,barrier_arrival_program_point _ _ _ _ firstHere,
      barrier_arrival_program_point _ _ _ _ lastHere,sameThread,Or.inl before⟩
  rw [arrival_generation_of_actual _ _ constraints.programPoints firstId _ _ firstHere,
    arrival_generation_of_actual _ _ constraints.programPoints lastId _ _ lastHere]
  exact constraints.barriers.generationOrder firstId lastId first.1 last.1 first.2 last.2
    firstHere lastHere sameThread sameResource po

theorem consistent_active_source_generation_length (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    (sourceGenerationList p profile initial e w thread).length=2*(p.k.toNat/16) := by
  simp only [sourceGenerationList,List.length_map]
  exact consistent_active_arrival_count p profile initial a b pre e consistent complete w constraints thread active

#print axioms source_arrival_has_graph_return
#print axioms arrival_generation_of_actual
#print axioms consistent_source_generations_ordered
#print axioms consistent_active_source_generation_length
end AmpereTiledMatmul.Verification
