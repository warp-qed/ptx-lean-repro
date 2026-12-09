import Common.Proof.Relations.CausalityOrderingEvidence
import Kernels.HopperMatmulParam.SourceWgmmaLookupProof
import Kernels.HopperMatmulParam.CollectiveGenerationProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Proof-only lookup of an existing witness generation by actual source
point. The default is outside the actual-issue domain; the lookup theorem
below proves the value for every point used in the source generation lists.
This function is not an Oracle, evaluator or acceptance constraint. -/
noncomputable def pointGeneration (graph : ExecutionGraph SymbolicByte)
    (matching : WgmmaMatching) (point : ProgramPoint) : Nat := by
  classical
  exact if actual : ∃ (id : Nat) (n : WgmmaN) (record : WgmmaIssueRecord n),
      graph.wgmmaIssue? id=some (point,⟨n,record⟩) then
    matching.generation (Classical.choose actual) else 0

theorem point_generation_of_issue (graph : ExecutionGraph SymbolicByte) (matching : WgmmaMatching)
    (unique : graph.uniqueProgramPoints) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : graph.wgmmaIssue? id=some (point,⟨n,record⟩)) :
    pointGeneration graph matching point=matching.generation id := by
  classical
  have actual : ∃ (id : Nat) (n : WgmmaN) (record : WgmmaIssueRecord n),
      graph.wgmmaIssue? id=some (point,⟨n,record⟩) := ⟨id,n,record,found⟩
  simp only [pointGeneration,dif_pos actual]
  obtain ⟨otherN,otherRecord,otherFound⟩:=Classical.choose_spec actual
  have firstEvent:=graph.event_of_wgmma_issue id point n record found
  have otherEvent:=graph.event_of_wgmma_issue (Classical.choose actual) point otherN otherRecord otherFound
  have firstPoint : graph.programPoint id=some point := by
    simp [ExecutionGraph.programPoint,firstEvent,Event.programPoint,EventOrigin.programPoint]
  have otherPoint : graph.programPoint (Classical.choose actual)=some point := by
    simp [ExecutionGraph.programPoint,otherEvent,Event.programPoint,EventOrigin.programPoint]
  rw [unique _ _ point otherPoint firstPoint]

noncomputable def threadWgmmaGenerations
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) : List Nat :=
  (sourceWgmmaPoints (e.execution.finalState thread).events).map
    (pointGeneration (w.graph e) w.wgmma)

theorem thread_wgmma_generation_mem_iff
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (generation : Nat) :
    generation∈threadWgmmaGenerations p profile initial e w thread ↔
      (w.graph e).wgmmaGenerationPresent w.wgmma ((geometry p).threadId thread) generation := by
  constructor
  · intro member
    obtain ⟨point,member,value⟩:=List.mem_map.mp member
    obtain ⟨id,n,record,found⟩:=source_wgmma_point_has_graph_issue p profile initial e w thread point member
    have emitter:=(complete_source_wgmma_point_emitter p profile initial matrixA matrixB pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread) point member).1
    have actual:=point_generation_of_issue (w.graph e) w.wgmma constraints.programPoints id point n record found
    exact ⟨id,point,n,record,found,emitter,actual.symm.trans value⟩
  · rintro ⟨id,point,n,record,found,emitter,number⟩
    have member:=graph_wgmma_point_in_given_source_thread
      p profile initial matrixA matrixB pre e w complete thread id point n record found emitter
    apply List.mem_map.mpr
    refine ⟨point,member,?_⟩
    exact (point_generation_of_issue (w.graph e) w.wgmma constraints.programPoints id point n record found).trans number

theorem thread_wgmma_generations_ordered
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ()) (thread : ThreadCoord (geometry p)) :
    (threadWgmmaGenerations p profile initial e w thread).Pairwise (· < ·) := by
  have ordered:=complete_thread_source_wgmma_points_ordered p profile initial matrixA matrixB pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) admission
  apply List.pairwise_map.mpr
  apply ordered.imp_of_mem
  intro first second firstMember secondMember before
  obtain ⟨firstId,firstN,firstRecord,firstHere⟩:=
    source_wgmma_point_has_graph_issue p profile initial e w thread first firstMember
  obtain ⟨secondId,secondN,secondRecord,secondHere⟩:=
    source_wgmma_point_has_graph_issue p profile initial e w thread second secondMember
  have firstEmitter:=(complete_source_wgmma_point_emitter p profile initial matrixA matrixB pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) first firstMember).1
  have secondEmitter:=(complete_source_wgmma_point_emitter p profile initial matrixA matrixB pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) second secondMember).1
  have firstEvent:=(w.graph e).event_of_wgmma_issue firstId first firstN firstRecord firstHere
  have secondEvent:=(w.graph e).event_of_wgmma_issue secondId second secondN secondRecord secondHere
  have firstPoint : (w.graph e).programPoint firstId=some first := by
    simp [ExecutionGraph.programPoint,firstEvent,Event.programPoint,EventOrigin.programPoint]
  have secondPoint : (w.graph e).programPoint secondId=some second := by
    simp [ExecutionGraph.programPoint,secondEvent,Event.programPoint,EventOrigin.programPoint]
  have po : (w.graph e).po firstId secondId :=
    ⟨first,second,firstPoint,secondPoint,firstEmitter.trans secondEmitter.symm,Or.inl before⟩
  have phases:=constraints.wgmmaGroups.generationOrder firstId secondId first second
    firstN secondN firstRecord secondRecord firstHere secondHere po
  rw [point_generation_of_issue (w.graph e) w.wgmma constraints.programPoints firstId first firstN firstRecord firstHere,
    point_generation_of_issue (w.graph e) w.wgmma constraints.programPoints secondId second secondN secondRecord secondHere]
  exact phases

/-- Actual WGMMA generation sequences, in source order, are identical across
all threads. Generation numbers are allowed to have arbitrary gaps. This
uses full collective participation rather than a CTA exit-exemption argument. -/
theorem graph_thread_wgmma_generation_lists_equal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (first second : ThreadCoord (geometry p)) :
    threadWgmmaGenerations p profile initial e w first=
      threadWgmmaGenerations p profile initial e w second := by
  have firstOrder:=thread_wgmma_generations_ordered p profile initial matrixA matrixB pre e w constraints complete admission first
  have secondOrder:=thread_wgmma_generations_ordered p profile initial matrixA matrixB pre e w constraints complete admission second
  have members : ∀ generation,generation∈threadWgmmaGenerations p profile initial e w first ↔
      generation∈threadWgmmaGenerations p profile initial e w second := by
    intro generation
    exact (thread_wgmma_generation_mem_iff p profile initial matrixA matrixB pre e w constraints complete first generation).trans
      ((graph_wgmma_generation_presence_uniform p profile initial e w constraints first second generation).trans
        (thread_wgmma_generation_mem_iff p profile initial matrixA matrixB pre e w constraints complete second generation).symm)
  have firstNodup : (threadWgmmaGenerations p profile initial e w first).Nodup :=
    firstOrder.imp (fun before=>Nat.ne_of_lt before)
  have secondNodup : (threadWgmmaGenerations p profile initial e w second).Nodup :=
    secondOrder.imp (fun before=>Nat.ne_of_lt before)
  have perm:=(List.perm_ext_iff_of_nodup firstNodup secondNodup).mpr members
  apply List.Perm.eq_of_pairwise _ firstOrder secondOrder perm
  intro a b aMember bMember forward backward
  exact False.elim (Nat.lt_asymm forward backward)

/-- The original collective rules force equal actual iteration counts.
This independent source projection agrees with the fixed launch-parameter prefix. -/
theorem graph_actual_wgmma_iteration_counts_equal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (first second : ThreadCoord (geometry p))
    (firstSnapshot : RawExecutionSnapshot p initial profile first (e.execution.oracle first) (e.execution.steps first))
    (secondSnapshot : RawExecutionSnapshot p initial profile second (e.execution.oracle second) (e.execution.steps second)) :
    max 1 firstSnapshot.entry.tripCount.toNat=max 1 secondSnapshot.entry.tripCount.toNat := by
  have sizes:=congrArg List.length
    (graph_thread_wgmma_generation_lists_equal p profile initial matrixA matrixB pre e w constraints complete admission first second)
  simp only [threadWgmmaGenerations,List.length_map] at sizes
  change (sourceWgmmaPoints (runState p profile initial first (e.execution.oracle first) (e.execution.steps first)).events).length=
    (sourceWgmmaPoints (runState p profile initial second (e.execution.oracle second) (e.execution.steps second)).events).length at sizes
  rw [firstSnapshot.completedRun,secondSnapshot.completedRun,
    firstSnapshot.source_wgmma_count matrixA matrixB pre (complete first),secondSnapshot.source_wgmma_count matrixA matrixB pre (complete second)] at sizes
  exact sizes

theorem graph_loaded_trip_counts_agree
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (first second : ThreadCoord (geometry p))
    (firstSnapshot : RawExecutionSnapshot p initial profile first (e.execution.oracle first) (e.execution.steps first))
    (secondSnapshot : RawExecutionSnapshot p initial profile second (e.execution.oracle second) (e.execution.steps second))
    (positive : 2 ≤ secondSnapshot.entry.tripCount.toNat) :
    firstSnapshot.entry.tripCount=secondSnapshot.entry.tripCount := by
  have counts:=graph_actual_wgmma_iteration_counts_equal p profile initial matrixA matrixB pre e w constraints complete admission
    first second firstSnapshot secondSnapshot
  apply BitVec.eq_of_toNat_eq
  omega

#print axioms point_generation_of_issue
#print axioms thread_wgmma_generation_mem_iff
#print axioms thread_wgmma_generations_ordered
#print axioms graph_thread_wgmma_generation_lists_equal
#print axioms graph_actual_wgmma_iteration_counts_equal
#print axioms graph_loaded_trip_counts_agree
end HopperMatmulParam
