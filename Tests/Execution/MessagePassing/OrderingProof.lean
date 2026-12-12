import Tests.Execution.MessagePassing.StructuralProof
import Common.Proof.Correspondence.OrdinaryAcquireReleaseContextRules

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable (e : ObservedExecution kernel) (witness : ConsistencyWitness) (flag data : BitVec 32)
    (source : e.execution.events = writerEvents ++ readerEvents flag data)
local notation "g" => witness.graph e
include source

theorem flag_writer_reader_strength : (g).toByteGraph.strong (g).po 3 6 := by
  refine ⟨flagWrite,flagRead flag,?_,?_,?_,rfl,?_⟩
  · change (g).memory? 3 = some flagWrite
    rw [operation_lookup e witness flag data source]
    rfl
  · exact reader_memory e witness flag data source 1
  · exact Or.inr (Or.inr ⟨.gpu,.gpu,rfl,rfl,by rfl,by rfl⟩)
  · intro a b first second
    rcases first with first | first <;> rcases second with second | second
    · cases first
    · cases first
    · cases first
      cases second
      exact ⟨rfl,rfl,rfl⟩
    · cases second

theorem flag_release_pattern : (g).ordinaryReleasePattern 3 3 := by
  have here := actual_prefix_event e witness flag data source ⟨3,by decide⟩
  exact Or.inl ⟨rfl,⟨_,here,flagWrite,access 1 1,.gpu,rfl,rfl,rfl⟩,_,here,rfl⟩

theorem flag_acquire_pattern : (g).ordinaryAcquirePattern 6 6 := by
  have here := actual_prefix_event e witness flag data source ⟨6,by decide⟩
  exact Or.inl ⟨rfl,⟨_,here,flagRead flag,access 1 flag,.gpu,rfl,rfl,(by intro impossible; cases impossible),rfl⟩,_,here,rfl⟩

theorem flag_from_publication (checks : CandidateConstraints e witness)
    (complete : e.execution.Complete) (published : flag=1) : witness.rf ⟨0,4⟩ (.event 3) 6 := by
  subst flag
  have reading := flag_read_bytes e witness 1 data source 0
  have untainted := flag_untainted e witness 1 data source 0
  have laws := checks.memory (no_mixed e complete witness)
  obtain ⟨selected,existsSource,selectedRF,_⟩ := laws.sources 6 ⟨0,4⟩ ⟨_,reading⟩ untainted
  cases selected with
  | initial =>
      have agreement := laws.values 6 ⟨0,4⟩ .initial _ reading untainted selectedRF
      have different : (SymbolicByte.bits 0) ≠ integerBytes 4 (1 : BitVec 32) 0 := by
        intro equal
        exact (by decide : (0 : BitVec 8) ≠ 1) (SymbolicByte.bits.inj equal)
      exact False.elim (different agreement)
  | event id =>
      obtain ⟨value,writing⟩ := existsSource
      have same := (single_writer e witness 1 data source id 3 ⟨0,4⟩ value _ writing
        (flag_write_bytes e witness 1 data source 0)).1
      subst id
      exact selectedRF

theorem flag_publication_base (checks : CandidateConstraints e witness)
    (complete : e.execution.Complete) (published : flag=1) : witness.base e 3 6 := by
  have selected := flag_from_publication e witness flag data source checks complete published
  have observed : (g).toByteGraph.Observation (g).po 3 6 :=
    .direct (flag_writer_reader_strength e witness flag data source) ⟨⟨0,4⟩,selected⟩
  apply witness.ordinary_sw_into_base e 3 6
  refine ⟨3,6,flag_release_pattern e witness flag data source,
    flag_acquire_pattern e witness flag data source,observed,?_⟩
  have left := actual_prefix_event e witness flag data source ⟨3,by decide⟩
  have right := actual_prefix_event e witness flag data source ⟨6,by decide⟩
  refine ⟨_,_,left,right,?_⟩
  obtain ⟨a,b,first,last,moral⟩ := flag_writer_reader_strength e witness flag data source
  have af : a=flagWrite := Option.some.inj (first.symm.trans (by
    change (g).memory? 3=some flagWrite
    rw [operation_lookup e witness flag data source];rfl))
  have bf : b=flagRead flag := Option.some.inj (last.symm.trans (reader_memory e witness flag data source 1))
  subst a
  subst b
  exact moral

theorem writer_data_before_flag : (g).po 2 3 := by
  refine ⟨⟨thread 0,5,0,0⟩,⟨thread 0,7,0,0⟩,?_,?_,rfl,Or.inl (by decide)⟩
  · change ((g).event? 2).bind Event.programPoint = _
    rw [actual_prefix_event e witness flag data source ⟨2,by decide⟩]
    rfl
  · change ((g).event? 3).bind Event.programPoint = _
    rw [actual_prefix_event e witness flag data source ⟨3,by decide⟩]
    rfl

theorem reader_flag_before_data : (g).po 6 7 := by
  refine ⟨⟨thread 1,4,0,0⟩,⟨thread 1,5,0,0⟩,?_,?_,rfl,Or.inl (by decide)⟩
  · change ((g).event? 6).bind Event.programPoint = _
    rw [actual_prefix_event e witness flag data source ⟨6,by decide⟩]
    rfl
  · change ((g).event? 7).bind Event.programPoint = _
    rw [actual_prefix_event e witness flag data source ⟨7,by decide⟩]
    rfl

theorem publication_data_base (checks : CandidateConstraints e witness)
    (complete : e.execution.Complete) (published : flag=1) : witness.base e 2 7 := by
  have left := (g).po_into_wgmma_base witness.barriers witness.mbarriers
    (writer_data_before_flag e witness flag data source)
  have middle := flag_publication_base e witness flag data source checks complete published
  have right := (g).po_into_wgmma_base witness.barriers witness.mbarriers
    (reader_flag_before_data e witness flag data source)
  exact Rel.tc_trans left (Rel.tc_trans middle right)

#print axioms flag_from_publication
#print axioms publication_data_base
end PTX.Model.Tests.MessagePassing
