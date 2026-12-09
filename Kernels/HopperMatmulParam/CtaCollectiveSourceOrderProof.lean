import Common.Proof.Relations.CausalityOrderingEvidence
import Kernels.HopperMatmulParam.CtaSourceGenerationProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The existing full-CTA ready alternatives, expressed over exact actual
source generation lists. The exited-thread option retains its all-earlier
requirement; it is not treated as unconditional participation. -/
theorem thread_cta_generation_ready_alternatives
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (first second : ThreadCoord (geometry p)) (generation : Nat)
    (member : generation∈threadCtaGenerations p profile initial e w first) :
    generation∈threadCtaGenerations p profile initial e w second ∨
      ∀ other∈threadCtaGenerations p profile initial e w second,other<generation := by
  obtain ⟨⟨point,use⟩,source,value⟩:=List.mem_map.mp member
  have metadata:=complete_source_cta_metadata p profile initial matrixA matrixB pre first (e.execution.oracle first)
    (e.execution.steps first) (complete first) false point use source
  obtain ⟨ret,actual,found,normalized,same⟩:=source_cta_point_has_same_generation_return
    p profile initial matrixA matrixB pre e w constraints complete first point use source
  have retEmitter : actual.thread=(geometry p).threadId first :=
    (congrArg ProgramPoint.thread normalized).trans metadata.1
  have sameGeneration : w.barriers.generation ret=generation:=same.trans value
  have ready:=constraints.barriers.ready ret actual use found
    (by rw [metadata.2.2.2]) ((geometry p).threadId second)
    ((geometry p).threadId_mem second) (by rw [retEmitter,thread_cta,thread_cta])
  have resource : use.resource=0:=by rw [metadata.2.2.2]
  rw [resource,sameGeneration] at ready
  rcases ready with present | exited
  · exact Or.inl ((thread_cta_generation_mem_iff p profile initial matrixA matrixB pre e w constraints complete second generation).mpr present)
  · right
    intro other otherMember
    obtain ⟨id,otherPoint,otherUse,otherHere,emitter,otherResource,otherNumber⟩:=
      (thread_cta_generation_mem_iff p profile initial matrixA matrixB pre e w constraints complete second other).mp otherMember
    have before:=exited.2 id otherPoint otherUse otherHere emitter otherResource
    rw [otherNumber] at before
    exact before

/-- WGMMA's independently derived actual iteration-count agreement gives
equal lengths of the CTA source lists. No desired loaded T is assumed. -/
theorem graph_thread_cta_generation_lengths_equal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (first second : ThreadCoord (geometry p)) :
    (threadCtaGenerations p profile initial e w first).length=
      (threadCtaGenerations p profile initial e w second).length := by
  obtain ⟨firstSnapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre first
    (e.execution.oracle first) (e.execution.steps first) (complete first)
  obtain ⟨secondSnapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre second
    (e.execution.oracle second) (e.execution.steps second) (complete second)
  have counts:=graph_actual_wgmma_iteration_counts_equal p profile initial matrixA matrixB pre e w constraints complete
    admission first second firstSnapshot secondSnapshot
  simp only [threadCtaGenerations,List.length_map]
  change (sourceCtaPoints false (runState p profile initial first (e.execution.oracle first) (e.execution.steps first)).events).length=
    (sourceCtaPoints false (runState p profile initial second (e.execution.oracle second) (e.execution.steps second)).events).length
  rw [firstSnapshot.completedRun,secondSnapshot.completedRun,
    firstSnapshot.source_cta_count matrixA matrixB pre (complete first) false,
    secondSnapshot.source_cta_count matrixA matrixB pre (complete second) false,counts]

/-- All 128 actual threads use the same ordered CTA generation sequence.
The proof combines exact source returns, ready's exit alternatives, equal
actual loop counts, and strict source generation order. Labels may have gaps. -/
theorem graph_thread_cta_generation_lists_equal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (first second : ThreadCoord (geometry p)) :
    threadCtaGenerations p profile initial e w first=
      threadCtaGenerations p profile initial e w second := by
  exact ExecutionGraph.barrier_generation_lists_equal _ _
    (thread_cta_generations_ordered p profile initial matrixA matrixB pre e w constraints complete admission first)
    (thread_cta_generations_ordered p profile initial matrixA matrixB pre e w constraints complete admission second)
    (graph_thread_cta_generation_lengths_equal p profile initial matrixA matrixB pre e w constraints complete admission first second)
    (fun generation member=>thread_cta_generation_ready_alternatives p profile initial matrixA matrixB pre e w
      constraints complete first second generation member)
    (fun generation member=>thread_cta_generation_ready_alternatives p profile initial matrixA matrixB pre e w
      constraints complete second first generation member)

#print axioms thread_cta_generation_ready_alternatives
#print axioms graph_thread_cta_generation_lengths_equal
#print axioms graph_thread_cta_generation_lists_equal
end HopperMatmulParam
