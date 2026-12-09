import Common.Proof.Relations.CausalityOrderingEvidence
import Kernels.HopperMatmulParam.SourceCtaLookupProof
import Kernels.HopperMatmulParam.CollectiveSourceOrderProof
import Common.Proof.Execution.Collectives.BarrierGenerationRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Lookup of an existing actual arrival's witness generation. Outside the
actual-arrival domain the default is unused; this is proof data only. -/
noncomputable def ctaPointGeneration (graph : ExecutionGraph SymbolicByte)
    (matching : BarrierMatching) (point : ProgramPoint) : Nat := by
  classical
  exact if actual : ∃ (id : Nat) (use : BarrierUse),
      graph.barrierArrival? id=some (point,use) then
    matching.generation (Classical.choose actual) else 0

theorem cta_arrival_program_point (graph : ExecutionGraph SymbolicByte)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : graph.barrierArrival? id=some (point,use)) :
    graph.programPoint id=some point := by
  obtain ⟨event,here,origin,kind⟩:=graph.arrival_info id point use found
  simp [ExecutionGraph.programPoint,here,Event.programPoint,origin,EventOrigin.programPoint]

theorem cta_point_generation_of_arrival (graph : ExecutionGraph SymbolicByte)
    (matching : BarrierMatching) (unique : graph.uniqueProgramPoints)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : graph.barrierArrival? id=some (point,use)) :
    ctaPointGeneration graph matching point=matching.generation id := by
  classical
  have actual : ∃ (id : Nat) (use : BarrierUse),
      graph.barrierArrival? id=some (point,use):=⟨id,use,found⟩
  simp only [ctaPointGeneration,dif_pos actual]
  obtain ⟨otherUse,otherFound⟩:=Classical.choose_spec actual
  have firstPoint:=cta_arrival_program_point graph id point use found
  have otherPoint:=cta_arrival_program_point graph (Classical.choose actual) point otherUse otherFound
  rw [unique _ _ point otherPoint firstPoint]

noncomputable def threadCtaGenerations
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) : List Nat :=
  (sourceCtaPoints false (e.execution.finalState thread).events).map
    (fun item=>ctaPointGeneration (w.graph e) w.barriers item.1)

theorem thread_cta_generation_mem_iff
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (generation : Nat) :
    generation∈threadCtaGenerations p profile initial e w thread ↔
      ∃ id,(w.graph e).arrivalOf w.barriers ((geometry p).threadId thread) 0 generation id := by
  constructor
  · intro member
    obtain ⟨⟨point,use⟩,member,value⟩:=List.mem_map.mp member
    obtain ⟨id,found⟩:=source_cta_point_has_graph_arrival p profile initial e w thread point use member
    have metadata:=complete_source_cta_metadata p profile initial matrixA matrixB pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread) false point use member
    have actual:=cta_point_generation_of_arrival (w.graph e) w.barriers constraints.programPoints id point use found
    exact ⟨id,point,use,found,metadata.1,by rw [metadata.2.2.2],actual.symm.trans value⟩
  · rintro ⟨id,point,use,found,emitter,resource,number⟩
    have member:=graph_cta_arrival_in_given_source_thread p profile initial matrixA matrixB pre e w complete thread
      id point use found emitter
    apply List.mem_map.mpr
    refine ⟨(point,use),member,?_⟩
    exact (cta_point_generation_of_arrival (w.graph e) w.barriers constraints.programPoints
      id point use found).trans number

theorem thread_cta_generations_ordered
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ()) (thread : ThreadCoord (geometry p)) :
    (threadCtaGenerations p profile initial e w thread).Pairwise (· < ·) := by
  have ordered:=complete_thread_source_cta_points_ordered p profile initial matrixA matrixB pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) admission false
  apply List.pairwise_map.mpr
  apply ordered.imp_of_mem
  intro first second firstMember secondMember before
  obtain ⟨firstId,firstHere⟩:=source_cta_point_has_graph_arrival
    p profile initial e w thread first.1 first.2 firstMember
  obtain ⟨secondId,secondHere⟩:=source_cta_point_has_graph_arrival
    p profile initial e w thread second.1 second.2 secondMember
  have firstMeta:=complete_source_cta_metadata p profile initial matrixA matrixB pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) false first.1 first.2 firstMember
  have secondMeta:=complete_source_cta_metadata p profile initial matrixA matrixB pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) false second.1 second.2 secondMember
  have po : (w.graph e).po firstId secondId :=
    ⟨first.1,second.1,cta_arrival_program_point _ _ _ _ firstHere,
      cta_arrival_program_point _ _ _ _ secondHere,firstMeta.1.trans secondMeta.1.symm,Or.inl before⟩
  have phases:=constraints.barriers.generationOrder firstId secondId first.1 second.1 first.2 second.2
    firstHere secondHere (firstMeta.1.trans secondMeta.1.symm)
    (by rw [firstMeta.2.2.2,secondMeta.2.2.2]) po
  rw [cta_point_generation_of_arrival (w.graph e) w.barriers constraints.programPoints
      firstId first.1 first.2 firstHere,
    cta_point_generation_of_arrival (w.graph e) w.barriers constraints.programPoints
      secondId second.1 second.2 secondHere]
  exact phases

/-- The actual matching arrival and return belong to the same invocation
and generation, using original pairedReturn and uniqueProgramPoints. -/
theorem source_cta_point_has_same_generation_return
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (point : ProgramPoint) (use : BarrierUse)
    (member : (point,use)∈sourceCtaPoints false (e.execution.finalState thread).events) :
    ∃ ret actual,(w.graph e).barrierReturn? ret=some (actual,use) ∧
      ⟨actual.thread,actual.instruction,0,0⟩=point ∧
      w.barriers.generation ret=ctaPointGeneration (w.graph e) w.barriers point := by
  have equal:=complete_source_cta_projections_equal p profile initial matrixA matrixB pre thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)
  change sourceCtaPoints true (e.execution.finalState thread).events=
    sourceCtaPoints false (e.execution.finalState thread).events at equal
  have returnMember : (point,use)∈sourceCtaPoints true (e.execution.finalState thread).events := by
    rw [equal];exact member
  obtain ⟨ret,actual,found,normalized⟩:=source_cta_point_has_graph_return p profile initial e w
    thread point use returnMember
  obtain ⟨slot,phase,arrival,arrivalHere,same⟩:=constraints.barriers.pairedReturn ret actual use found
  rw [normalized] at arrivalHere
  exact ⟨ret,actual,found,normalized,
    same.symm.trans (cta_point_generation_of_arrival (w.graph e) w.barriers constraints.programPoints
      arrival point use arrivalHere).symm⟩

#print axioms cta_arrival_program_point
#print axioms cta_point_generation_of_arrival
#print axioms thread_cta_generation_mem_iff
#print axioms thread_cta_generations_ordered
#print axioms source_cta_point_has_same_generation_return
end HopperMatmulParam
