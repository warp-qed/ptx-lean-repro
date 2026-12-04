import Kernels.HopperMatmul.CollectiveSourceOrderProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

noncomputable def sourceWgmmaOrdinal (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (thread : ThreadCoord (geometry p)) (point : ProgramPoint) : Nat :=
  (sourceWgmmaPoints (e.execution.finalState thread).events).idxOf point

theorem graph_issue_generation_at_source_ordinal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩))
    (emitter : point.thread=(geometry p).threadId thread) :
    (threadWgmmaGenerations p profile initial e w thread)[
      sourceWgmmaOrdinal p profile initial e thread point]?=some (w.wgmma.generation id) := by
  have member:=graph_wgmma_point_in_given_source_thread p profile initial e w complete
    thread id point n record found emitter
  let points:=sourceWgmmaPoints (e.execution.finalState thread).events
  have bound : points.idxOf point < points.length := List.idxOf_lt_length_of_mem member
  have here : points[points.idxOf point]?=some point := by
    rw [List.getElem?_eq_getElem bound,List.getElem_idxOf bound]
  change (points.map (pointGeneration (w.graph e) w.wgmma))[points.idxOf point]?=_
  rw [List.getElem?_map,here]
  simp only [Option.map_some]
  exact congrArg some (point_generation_of_issue (w.graph e) w.wgmma constraints.programPoints
    id point n record found)

/-- Equal actual collective generations identify equal actual source
iteration ordinals in any two participating threads. Neither parity,
descriptor equality nor an assumed dense generation numbering substitutes
for this source-position argument. -/
theorem graph_same_generation_source_ordinals_equal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (first second : ThreadCoord (geometry p))
    (a b : Nat) (pa pb : ProgramPoint) (n m : WgmmaN)
    (ra : WgmmaIssueRecord n) (rb : WgmmaIssueRecord m)
    (foundA : (w.graph e).wgmmaIssue? a=some (pa,⟨n,ra⟩))
    (foundB : (w.graph e).wgmmaIssue? b=some (pb,⟨m,rb⟩))
    (threadA : pa.thread=(geometry p).threadId first)
    (threadB : pb.thread=(geometry p).threadId second)
    (sameGeneration : w.wgmma.generation a=w.wgmma.generation b) :
    sourceWgmmaOrdinal p profile initial e first pa=
      sourceWgmmaOrdinal p profile initial e second pb := by
  have firstRank:=graph_issue_generation_at_source_ordinal p profile initial e w constraints complete
    first a pa n ra foundA threadA
  have secondRank:=graph_issue_generation_at_source_ordinal p profile initial e w constraints complete
    second b pb m rb foundB threadB
  have lists:=graph_thread_wgmma_generation_lists_equal p profile initial e w constraints complete
    admission first second
  rw [←lists] at secondRank
  rw [sameGeneration] at firstRank
  have ordered:=thread_wgmma_generations_ordered p profile initial e w constraints complete admission first
  have nodup : (threadWgmmaGenerations p profile initial e w first).Nodup :=
    ordered.imp (fun before=>Nat.ne_of_lt before)
  exact nodup.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp firstRank).1
    (firstRank.trans secondRank.symm)

#print axioms graph_issue_generation_at_source_ordinal
#print axioms graph_same_generation_source_ordinals_equal
end HopperMatmul
