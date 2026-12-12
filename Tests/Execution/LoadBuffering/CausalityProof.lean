import Tests.Execution.LoadBuffering.MemoryProof
import Tests.Execution.LoadBuffering.OrderingProof
import Common.Proof.Relations.CauseEndpointRules

namespace PTX.Model.Tests.LoadBufferingExecution
open PTX.Model
set_option maxHeartbeats 4000000

theorem access_cases (id : Nat) (address : ByteAddress) (byte : PhysicalByte)
    (accessed : graph.accessesAddress id address byte) :
    validByte byte ∧ (programRead byte id ∨ id=writer byte ∨ id=10+byte.offset) := by
  obtain ⟨op,access,value,found,read | write,physical⟩:=
    graph.accessesAddress_has_actual_payload id address byte accessed
  · have reading : graph.toByteGraph.reads id byte value:=⟨op,found,access,read,physical⟩
    obtain ⟨valid,program | observer,_⟩:=(reads_canonical id byte value).mp reading
    · exact ⟨valid,Or.inl program⟩
    · exact ⟨valid,Or.inr (Or.inr observer)⟩
  · have writing : graph.toByteGraph.writes id byte value:=⟨op,found,access,write,physical⟩
    obtain ⟨valid,writer,_⟩:=(writes_canonical id byte value).mp writing
    exact ⟨valid,Or.inr (Or.inl writer)⟩

theorem proxy_bounded (byte : PhysicalByte) (x y : Nat)
    (h : graph.proxyPreservedBaseFor (witness.base observed) byte x y) : orderBound x y :=
  ExecutionGraph.PlainEvents.proxy_base_into graph plain (witness.base observed) orderBound
    orderBound_transitive base_bounded (fun {_ _} h=>completion_bound _ _ h) byte x y h

/-- A same-byte base/proxy edge in this real graph can end only at an
Observer. Each thread's load and store access different cells; list indices
do not create an inter-thread order. -/
theorem proxy_targets_observer (byte : PhysicalByte) (x y : Nat)
    (h : graph.proxyPreservedBaseFor (witness.base observed) byte x y) : 10≤y := by
  have preserved : graph.wgmmaAwareProxyPreserved witness.barriers witness.mbarriers byte x y:=
    Or.inl h
  obtain ⟨ax,ay,hx,hy⟩:=graph.wgmmaAwareProxyPreserved_accesses
    witness.barriers witness.mbarriers byte x y preserved
  have first:=access_cases x ax byte hx
  have last:=access_cases y ay byte hy
  have bounded:=proxy_bounded byte x y h
  by_cases low : byte.offset<4
  · simp only [programRead,writer,if_pos low] at first last
    unfold orderBound at bounded
    omega
  · simp only [programRead,writer,if_neg low] at first last
    unfold orderBound at bounded
    omega

theorem cause_targets_observer (byte : PhysicalByte) (x y : Nat)
    (h : witness.cause observed byte x y) : 10≤y := by
  have reduced:=(graph.wgmmaAwareCause_iff_without_completions witness.barriers witness.mbarriers
    (ExecutionGraph.PlainEvents.no_mbarrier graph plain)
    (ExecutionGraph.PlainEvents.no_asyncWait graph plain) byte x y).mp h
  rcases reduced with preserved | ⟨middle,_,preserved⟩
  · exact proxy_targets_observer byte x y preserved
  · exact proxy_targets_observer byte middle y preserved

theorem causal_coherence : graph.toByteGraph.CoherenceAxiom (witness.cause observed) := by
  intro x y byte vx vy hx hy hc
  have target:=cause_targets_observer byte x y hc
  have actual:=(writes_canonical y byte vy).mp hy
  unfold writer at actual
  split at actual <;> omega

theorem causality_read_before_write :
    graph.toByteGraph.CausalityReadBeforeWrite (witness.cause observed) := by
  intro read write byte _ _ hc hrf
  have target:=cause_targets_observer byte read write hc
  have selected : WriteSource.event write=.event (writer byte):=hrf.2.2.1
  have same:=WriteSource.event.inj selected
  unfold writer at same
  split at same <;> omega

theorem causality_write_before_read :
    graph.toByteGraph.CausalityWriteBeforeRead (witness.cause observed) := by
  rintro write read byte source value hw hr hc ⟨_,_,rfl,_⟩ ⟨_,_,bad,_⟩
  cases bad

theorem program_memory_index (id : Nat) (op : MemoryOperation SymbolicByte)
    (hm : graph.memory? id=some op) (bound : id<9) :
    id=2 ∨ id=3 ∨ id=6 ∨ id=7 := by
  by_contra absent
  have h2 : id≠2:=by tauto
  have h3 : id≠3:=by tauto
  have h6 : id≠6:=by tauto
  have h7 : id≠7:=by tauto
  rw [operation_lookup] at hm
  have hn : ¬(10 ≤ id ∧ id < 18):=by omega
  simp [operation,h2,h3,h6,h7,hn] at hm

theorem po_not_strong (x y : Nat) (ordered : graph.po x y) :
    ¬graph.toByteGraph.strong graph.po x y := by
  rintro ⟨a,b,ha,hb,hs⟩
  have bound:=po_bound x y ordered
  obtain ⟨p,q,hp,hq,_⟩:=ordered
  have hxBound:=point_bound x p hp
  have hyBound:=point_bound y q hq
  have hx:=program_memory_index x a ha (by omega)
  have hy:=program_memory_index y b hb (by omega)
  change graph.memory? x=some a at ha
  change graph.memory? y=some b at hb
  rcases hx with rfl | rfl | rfl | rfl
  all_goals rcases hy with rfl | rfl | rfl | rfl
  all_goals simp [orderBound] at bound
  all_goals rw [operation_lookup] at ha hb
  all_goals simp only [operation,ite_true,ite_false,reduceCtorEq] at ha hb
  all_goals cases ha;cases hb
  all_goals simp [MemoryOperation.morallyStrong,store,load,access,
    Footprint.completelyOverlap] at hs

def communicationRank (id : Nat) : Nat := if id=3 ∨ id=7 then 0 else 1

theorem communication_increases (x y : Nat) (h : graph.toByteGraph.communication x y) :
    communicationRank x<communicationRank y := by
  obtain ⟨byte,hr | hc | ⟨_,hf⟩⟩:=h
  · obtain ⟨_,_,eq,reading⟩:=hr
    have same:=WriteSource.event.inj eq
    rw [same]
    rcases reading with program | observer
    · unfold programRead at program
      unfold writer
      split <;> rcases program with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    · rw [observer]
      have n3 : 10+byte.offset≠3:=by omega
      have n7 : 10+byte.offset≠7:=by omega
      unfold writer
      split <;> simp [communicationRank,n3,n7]
  · rcases hc with ⟨_,_,bad,_⟩;cases bad
  · exact False.elim (from_read_empty byte x y hf)

theorem sc_per_location : graph.toByteGraph.SCPerLocation graph.po := by
  intro slice pairwise id path
  have increasing : Rel.Subset
      (Rel.restrict (Rel.union graph.po
        (Rel.inter (graph.toByteGraph.strong graph.po) graph.toByteGraph.communication)) slice)
      (fun x y=>communicationRank x<communicationRank y) := by
    intro x y edge
    obtain ⟨hx,hpo | ⟨_,hc⟩,hy⟩:=edge
    · have distinct : x≠y := by intro eq;subst y;exact graph.po_irreflexive x hpo
      exact False.elim (po_not_strong x y hpo (pairwise x y hx hy distinct))
    · exact communication_increases x y hc
  have same : communicationRank id<communicationRank id :=
    Rel.tc_of_transitive (r:=fun x y=>communicationRank x<communicationRank y)
      (fun {_ _ _} h k=>Nat.lt_trans h k) (Rel.tc_mono increasing path)
  exact Nat.lt_irrefl _ same

theorem enabled_memory_laws :
    graph.toByteGraph.EnabledMemoryLaws graph.po (witness.cause observed) :=
  ⟨read_sources,value_agreement,coherence_structure,coherence_comparability,coherence_races,
    causal_coherence,single_copy,rmw_atomicity,sc_per_location,
    causality_read_before_write,causality_write_before_read⟩

end PTX.Model.Tests.LoadBufferingExecution
