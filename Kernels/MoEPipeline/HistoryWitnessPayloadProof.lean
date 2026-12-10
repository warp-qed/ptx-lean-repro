import Kernels.MoEPipeline.HistoryWitnessOrderProof
import Common.Proof.Composition.SequentialPersistentPayloadRules

namespace MoEPipeline.HistoryWitness
open PTX.Model
variable {cfg : Config} {profile : MachineProfile} {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Every actual read payload of this candidate is justified against the
ONE shared root/birth image or a real preceding store. Local candidate
evidence is used constructively;no shared memory axiom or Consistent is
assumed in order to prove the shared witness. -/
theorem payload (trace : SequentialTrace (stages cfg profile) initial final)
    (handoffs : trace.DirectHandoffs)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed) :
    ∀ read byte value,(baseGraph trace).toByteGraph.reads read byte value →
      (value=(baseGraph trace).toByteGraph.initial byte ∧
        ∀ write written,(baseGraph trace).toByteGraph.writes write byte written → ¬write<read) ∨
      ∃ write,write<read ∧ (baseGraph trace).toByteGraph.writes write byte value := by
  intro read physical value reading
  rcases historyMemoryPlan.graph_payload_from_snapshot trace
      (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) evidence read physical value reading with
      ⟨located,localByte,found,resolved,initialValue,noLocal⟩ | prior
  · have rawRead:=(historyMemoryPlan.graph_reads_resolved_iff trace history_plan_noncollapsing
      (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
      read located found localByte physical resolved value).mp reading
    obtain ⟨source,operation,sourceFound,record,access,selected,address,readValue,layout⟩:=rawRead
    have sourceSame : located=source:=Option.some.inj (found.symm.trans sourceFound)
    subst source
    have storage:=actual_history_storage cfg profile trace read located found address localByte layout
    have normalized:=actual_storage_resolve_eq trace read located found localByte storage
    have snapshotFound:=trace.locate_snapshot read located found
    have snapshotMember : located.snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨located.stage,snapshotFound⟩
    by_cases parameter : localByte.allocation=3
    · have physicalSame : physical=⟨10+located.stage,localByte.offset⟩ := by
        exact Option.some.inj (resolved.symm.trans (by simpa only [ite_eq_left parameter] using normalized))
      have localShape : localByte=⟨3,localByte.offset⟩ := by
        cases localByte with | mk allocation offset=>simp_all
      have birth : historyMemoryPlan.initialByte? trace physical=
          some (located.snapshot.kernel.initial localByte) := by
        rw [physicalSame]
        exact (history_parameter_W0 trace located.stage localByte.offset located.snapshot snapshotFound).trans
          (congrArg some (congrArg located.snapshot.kernel.initial localShape.symm))
      have initialImage:=historyMemoryPlan.initialImage_of_resolved_origin trace physical
        (located.snapshot.kernel.initial localByte) birth
      refine Or.inl ⟨initialValue.trans initialImage.symm,?_⟩
      intro write written actual _
      apply actual_history_private_allocation_unwritten cfg profile trace
        (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write physical written _ actual
      rw [physicalSame]
      change 10≤10+located.stage
      omega
    · have physicalSame : physical=localByte := by
        have normal : historyMemoryPlan.resolve trace located.stage localByte=some localByte := by
          simpa only [ite_eq_right parameter] using normalized
        exact Option.some.inj (resolved.symm.trans normal)
      subst physical
      obtain ⟨buffer,allocationSame⟩ : ∃ buffer : Buffer,localByte.allocation=allocation buffer := by
        rcases storage with global | impossible
        · exact global
        · exact False.elim (parameter impossible)
      have byteShape : localByte=⟨allocation buffer,localByte.offset⟩ := by
        cases localByte with | mk allocation offset=>simp_all
      have bindings : ∀ stage,historyMemoryPlan.resolve trace stage localByte=some localByte := by
        intro stage
        conv_lhs=>rw [byteShape]
        conv_rhs=>rw [byteShape]
        exact history_buffer_resolves trace stage buffer localByte.offset
      have addressSpace : address.space=.global cfg.arena.device := by
        rcases actual_history_address cfg profile trace read located found address localByte layout with
          ⟨_,impossible⟩ | ⟨space,_⟩
        · exact False.elim (parameter impossible)
        · exact space
      rcases address with ⟨space,offset⟩
      change space=.global cfg.arena.device at addressSpace
      subst space
      have globalLayout : cfg.arena.globalLayout ⟨.global cfg.arena.device,offset⟩=some localByte :=
        (actual_history_global_layout cfg profile trace read located found cfg.arena.device offset).symm.trans layout
      have layouts : ∀ snapshot∈trace.snapshots,
          snapshot.kernel.memory.layout ⟨.global cfg.arena.device,offset⟩=some localByte := by
        intro snapshot member
        rw [actual_snapshot_global_layout cfg profile trace snapshot member]
        exact globalLayout
      have notEntry : ∀ snapshot∈trace.snapshots,¬snapshot.kernel.entryParameterByte localByte := by
        intro snapshot member entry
        exact parameter (actual_snapshot_parameter_allocation cfg profile trace snapshot member localByte entry)
      have W0 : historyMemoryPlan.initialByte? trace localByte=some (initial localByte) := by
        conv_lhs=>rw [byteShape]
        conv_rhs=>rw [byteShape]
        exact history_buffer_W0 trace buffer localByte.offset
      have root : initial localByte=historyMemoryPlan.initialImage trace localByte :=
        (historyMemoryPlan.initialImage_of_resolved_origin trace localByte _ W0).symm
      have inputs:=historyMemoryPlan.fixed_global_input history_plan_noncollapsing trace handoffs
        cfg.arena.device offset localByte localByte layouts bindings notEntry root
      have bound:=(List.getElem?_eq_some_iff.mp snapshotFound).1
      have frontier:=historyMemoryPlan.image_before_prefix_source history_plan_noncollapsing trace
        (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) evidence
        cfg.arena.device offset localByte localByte layouts bindings inputs located.stage (Nat.le_of_lt bound)
      have asPrefix : value=historyMemoryPlan.imageBefore trace located.stage localByte :=
        initialValue.trans (inputs located.stage located.snapshot snapshotFound)
      rw [←asPrefix] at frontier
      have bounds:=trace.located_index_bounds read located found
      rcases frontier with ⟨rootValue,noEarlier⟩ | ⟨write,before,written⟩
      · refine Or.inl ⟨rootValue,?_⟩
        intro write written actual beforeRead
        have before:=historyMemoryPlan.no_writes_in_snapshot trace history_plan_noncollapsing
          (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
          located.stage located.snapshot snapshotFound localByte localByte (bindings located.stage)
          noLocal write written actual (by omega)
        have opposite:=noEarlier write written actual
        omega
      · exact Or.inr ⟨write,by omega,written⟩
  · exact Or.inr prior

theorem source_evidence (valid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (handoffs : trace.DirectHandoffs)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch) :
    ForwardSingleWriter.Evidence (baseGraph trace).toByteGraph :=
  ⟨actual_single_writer valid trace complete evidence owners,payload trace handoffs evidence⟩

#print axioms payload
#print axioms source_evidence
end MoEPipeline.HistoryWitness
