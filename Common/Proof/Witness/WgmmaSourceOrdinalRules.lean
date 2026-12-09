import Common.Proof.Execution.Collectives.WgmmaGenerationRules
import Common.Proof.Execution.Collectives.WgmmaObservedEventRules
import Common.Proof.Execution.Collectives.AsyncProgramPointRules
import Mathlib.Order.Hom.Set
namespace PTX.Model.ExecutionGraph
/-- A finite source-ordered inventory of all actual WGMMA instructions of
one thread. It contains no assumption about consecutive generation labels. -/
structure WgmmaSourceSequence (g : ExecutionGraph SymbolicByte) (thread : ThreadId)
    (count : Nat) where
  id : Fin count → Nat
  point : Fin count → ProgramPoint
  record : (i : Fin count) → Σ n : WgmmaN,WgmmaIssueRecord n
  found : ∀ i,g.wgmmaIssue? (id i)=some (point i,record i)
  owner : ∀ i,(point i).thread=thread
  ordered : StrictMono (fun i=>(point i).instruction)
  covers : ∀ actualId point n (record : WgmmaIssueRecord n),
    g.wgmmaIssue? actualId=some (point,⟨n,record⟩) → point.thread=thread →
      ∃ i, id i=actualId

namespace WgmmaSourceSequence
theorem generation_strictMono
    {g : ExecutionGraph SymbolicByte} {geometry : LaunchGeometry} {matching : WgmmaMatching}
    (rules : g.WgmmaGroupRules geometry matching) {thread : ThreadId} {count : Nat}
    (sequence : WgmmaSourceSequence g thread count) :
    StrictMono (fun i=>matching.generation (sequence.id i)) := by
  intro first last before
  have firstPoint:=g.program_point_of_event (sequence.id first)
    _ (sequence.point first)
      (g.event_of_wgmma_issue _ _ _ _ (sequence.found first)) rfl
  have lastPoint:=g.program_point_of_event (sequence.id last)
    _ (sequence.point last)
      (g.event_of_wgmma_issue _ _ _ _ (sequence.found last)) rfl
  have po : g.po (sequence.id first) (sequence.id last):=
    ⟨sequence.point first,sequence.point last,firstPoint,lastPoint,
      (sequence.owner first).trans (sequence.owner last).symm,Or.inl (sequence.ordered before)⟩
  exact rules.generationOrder _ _ _ _ _ _ _ _ (sequence.found first) (sequence.found last) po

theorem generation_range
    {g : ExecutionGraph SymbolicByte} {matching : WgmmaMatching}
    {thread : ThreadId} {count : Nat} (sequence : WgmmaSourceSequence g thread count) :
    Set.range (fun i=>matching.generation (sequence.id i))=
      {generation | g.wgmmaGenerationPresent matching thread generation} := by
  ext generation
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨sequence.id i,sequence.point i,(sequence.record i).1,(sequence.record i).2,
      sequence.found i,sequence.owner i,rfl⟩
  · rintro ⟨id,point,n,record,found,owner,equal⟩
    obtain ⟨i,same⟩:=sequence.covers id point n record found owner
    exact ⟨i,(congrArg matching.generation same).trans equal⟩

/-- Full collective participation and per-thread source order force equal
source ordinals. Generation labels may have arbitrary common gaps. -/
theorem same_generation_same_index
    {g : ExecutionGraph SymbolicByte} {geometry : LaunchGeometry} {matching : WgmmaMatching}
    (rules : g.WgmmaGroupRules geometry matching) {firstThread lastThread : ThreadId} {count : Nat}
    (first : WgmmaSourceSequence g firstThread count)
    (last : WgmmaSourceSequence g lastThread count)
    (same : sameWarpgroup firstThread lastThread)
    (i j : Fin count) (generation : matching.generation (first.id i)=matching.generation (last.id j)) :
    i=j := by
  have rangeEqual : Set.range (fun i=>matching.generation (first.id i))=
      Set.range (fun j=>matching.generation (last.id j)) := by
    rw [first.generation_range,last.generation_range]
    ext number
    exact rules.generation_presence_iff g geometry matching firstThread lastThread same number
  have equal:=(generation_strictMono rules first).eq_of_range_eq
    (generation_strictMono rules last) rangeEqual
  apply (generation_strictMono rules last).injective
  exact (congrFun equal i).symm.trans generation
end WgmmaSourceSequence
#print axioms WgmmaSourceSequence.same_generation_same_index
end PTX.Model.ExecutionGraph
