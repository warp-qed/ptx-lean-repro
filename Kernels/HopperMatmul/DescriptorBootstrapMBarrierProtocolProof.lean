import Kernels.HopperMatmul.DescriptorBootstrapMBarrierProgramOrderProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem diagnosticBarrierOperation_wait_target (index : Nat) (wait : MBarrierWaitRecord)
    (operation : diagnosticBarrierOperation index=.wait wait) : wait.target=.parity 0:=by
  unfold diagnosticBarrierOperation at operation
  split_ifs at operation <;> cases operation <;> rfl

/-- One explicit candidate relation/matching object, now including the
constructed mbarrier history. Its remaining original protocols still need
proof; this definition asserts neither CausalityProtocolEvidence nor Consistent. -/
noncomputable def diagnosticHistoryWitness {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) : ConsistencyWitness:=
  diagnosticWitness e (diagnosticMBarrierMatching (diagnosticGraph e))

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem investigation_history_record_data (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition (diagnosticMBarrierMatching (diagnosticGraph e)) object index id)
    (found : (diagnosticGraph e).mbarrier? id=some record) :
    ∃ stage : Fin 2,∃ site : Fin 132,object=stageObject stage ∧ index=site.val ∧
      id=(diagnosticGraph e).indexOfEvent (diagnosticBarrierSiteEvent stage site) ∧
      record=diagnosticBarrierRecord stage site.val:=by
  obtain ⟨stage,site,objectEq,indexEq,idEq⟩:=diagnosticHistory_position_data (diagnosticGraph e) object index id position
  have actual:=investigation_site_mbarrier_record profile initial a b pre answers two tail e same stage site
  rw [idEq] at found
  exact ⟨stage,site,objectEq,indexEq,idEq,Option.some.inj (found.symm.trans actual)⟩

theorem investigation_history_program_order (object : PhysicalByte) (i j first last : Nat)
    (firstPos : ExecutionGraph.mbarrierPosition (diagnosticMBarrierMatching (diagnosticGraph e)) object i first)
    (lastPos : ExecutionGraph.mbarrierPosition (diagnosticMBarrierMatching (diagnosticGraph e)) object j last)
    (order : (diagnosticGraph e).po first last) : i<j:=by
  obtain ⟨stageA,siteA,objectA,indexA,idA⟩:=diagnosticHistory_position_data (diagnosticGraph e) object i first firstPos
  obtain ⟨stageB,siteB,objectB,indexB,idB⟩:=diagnosticHistory_position_data (diagnosticGraph e) object j last lastPos
  have stages:=stage_object_injective (objectA.symm.trans objectB)
  subst stageB
  obtain ⟨point,actual,firstLookup,lastLookup,before⟩:=order
  have ha:=investigation_site_event_index profile initial a b pre answers two tail e same stageA siteA
  have hb:=investigation_site_event_index profile initial a b pre answers two tail e same stageA siteB
  rw [idA] at firstLookup
  rw [idB] at lastLookup
  simp only [ExecutionGraph.programPoint,ha,Option.bind_some] at firstLookup
  simp only [ExecutionGraph.programPoint,hb,Option.bind_some] at lastLookup
  rw [diagnosticBarrierSiteEvent_programPoint] at firstLookup lastLookup
  rw [indexA,indexB]
  exact diagnostic_site_program_order stageA siteA siteB point actual firstLookup lastLookup before

/-- Complete original opaque-object protocol for the SAME actual T=2 graph
and the concrete two-object history. This is not causality compatibility,
bulk completion, WGMMA or final Consistent. -/
theorem investigation_mbarrier_protocol :
    (diagnosticGraph e).MBarrierProtocol (diagnosticMBarrierMatching (diagnosticGraph e)):=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact investigation_history_unique profile initial a b pre answers two tail e same
  · exact investigation_history_covers profile initial a b pre answers two tail e same
  · exact investigation_history_entries profile initial a b pre answers two tail e same
  · exact diagnosticMBarrierMatching_initial (diagnosticGraph e)
  · exact investigation_history_transition profile initial a b pre answers two tail e same
  · exact investigation_history_program_order profile initial a b pre answers two tail e same
  · intro object index id record wait token position found operation target
    obtain ⟨stage,site,objectEq,indexEq,idEq,recordEq⟩:=
      investigation_history_record_data profile initial a b pre answers two tail e same object index id record position found
    have actualOperation : diagnosticBarrierOperation site.val=.wait wait:=by
      simpa only [recordEq,diagnosticBarrierRecord] using operation
    have parity:=diagnosticBarrierOperation_wait_target site.val wait actualOperation
    have impossible:=parity.symm.trans target
    cases impossible
  · intro object index id record count drop tx noComplete token state position found operation active positive
    obtain ⟨stage,site,objectEq,indexEq,idEq,recordEq⟩:=
      investigation_history_record_data profile initial a b pre answers two tail e same object index id record position found
    have actualOperation : diagnosticBarrierOperation site.val=.update (.arrive count drop tx noComplete) token:=by
      simpa only [recordEq,diagnosticBarrierRecord] using operation
    have actualState : (diagnosticBarrierLife site.val).active=some state:=by
      simpa only [objectEq,indexEq,diagnosticMBarrierMatching_state] using active
    have zero:=diagnosticBarrierLife_arrival_primary_zero site.val count tx drop noComplete token state actualOperation actualState
    exfalso
    omega
/-- Five original protocol fields on ONE concrete witness. Full base
causality compatibility, bulk completion and WGMMA remain separate obligations. -/
theorem investigation_five_protocol_fields :
    ((diagnosticHistoryWitness e).graph e).uniqueProgramPoints ∧
    ((diagnosticHistoryWitness e).graph e).AsyncIdentityRules ∧
    ((diagnosticHistoryWitness e).graph e).SCStructure ∧
    ((diagnosticHistoryWitness e).graph e).FullCTABarrierRules
      (geometry params) (diagnosticHistoryWitness e).barriers ∧
    ((diagnosticHistoryWitness e).graph e).MBarrierProtocol (diagnosticHistoryWitness e).mbarriers:=by
  have four:=diagnosticWitness_four_protocol_fields profile initial a b pre answers two tail e same
    (diagnosticMBarrierMatching (diagnosticGraph e))
  exact ⟨four.1,four.2.1,four.2.2.1,four.2.2.2,
    investigation_mbarrier_protocol profile initial a b pre answers two tail e same⟩

end Actual
#print axioms diagnosticBarrierOperation_wait_target
#print axioms investigation_history_record_data
#print axioms investigation_history_program_order
#print axioms investigation_mbarrier_protocol
#print axioms investigation_five_protocol_fields
end HopperMatmul.DescriptorBootstrap
