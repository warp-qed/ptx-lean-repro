import Kernels.MoERouting.WitnessPositionsProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem witness_read_is_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).toByteGraph.reads id byte value)
    (output : byte.allocation=2) :
    ∃ site ∈ observationSites p,
      ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial score0 score1 site.physical)) := by
  obtain ⟨op,hm,access,hr,hphysical⟩:=h
  change ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at hphysical
  cases he : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at hm
  | some event=>
    have memory : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using hm
    rcases witness_event_partition p profile initial score0 score1 pre rf co sc id event he with
      rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
    · cases memory
    · simp only [ThreadData.events,List.mem_append,List.mem_singleton] at ht
      rcases ht with ((start | parameter) | active) | exited
      · subst event;cases memory
      · obtain ⟨slot,_,rfl⟩:=List.mem_map.mp parameter
        cases memory;cases hr
        have allocation:=parameter_access_allocation p thread slot (parameterArguments p slot) byte value hphysical
        omega
      · by_cases hi : index p thread<p.n.toNat
        · simp only [witnessData,hi,↓reduceDIte,List.mem_cons,List.not_mem_nil,or_false] at active
          rcases active with rfl | rfl | rfl
          · cases memory;cases hr
            obtain ⟨j,hbyte,_⟩:=buffer_access_physical p initial score0 score1 pre .score0
              ⟨index p thread,hi⟩ (realBytes .f32 (score0 ⟨index p thread,hi⟩)) byte value hphysical
            have allocation:=congrArg PhysicalByte.allocation hbyte
            change byte.allocation=0 at allocation
            omega
          · cases memory;cases hr
            obtain ⟨j,hbyte,_⟩:=buffer_access_physical p initial score0 score1 pre .score1
              ⟨index p thread,hi⟩ (realBytes .f32 (score1 ⟨index p thread,hi⟩)) byte value hphysical
            have allocation:=congrArg PhysicalByte.allocation hbyte
            change byte.allocation=1 at allocation
            omega
          · cases memory;cases hr
        · simp [witnessData,hi] at active
      · subst event;cases memory
    · cases memory
    · exact ⟨site,hs,rfl⟩

theorem witness_write_before_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (write read : Nat) (byte : PhysicalByte) (written value : SymbolicByte)
    (hw : (IndependentWriterWitness.baseGraph (witnessObserved p profile initial score0 score1 pre)).toByteGraph.writes write byte written)
    (hr : (IndependentWriterWitness.baseGraph (witnessObserved p profile initial score0 score1 pre)).toByteGraph.reads read byte value) :
    write<read := by
  obtain ⟨thread,hi,j,event,physical,payload⟩:=witness_write_cases p profile initial score0 score1 pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write byte written hw
  have allocation : byte.allocation=2:=congrArg PhysicalByte.allocation physical
  obtain ⟨site,hs,observer⟩:=witness_read_is_observer p profile initial score0 score1 pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read byte value hr allocation
  have before:=witness_program_position p profile initial score0 score1 pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write _ event
    ⟨(geometry p).threadId thread,19,0,0⟩ rfl
  have after:=witness_observer_position p profile initial score0 score1 pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read _ observer
    (geometry p).launch site.address rfl
  omega

theorem witness_evidence (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) :
    IndependentWriterWitness.Evidence (witnessObserved p profile initial score0 score1 pre) := by
  refine
    { complete:=witness_execution_complete p profile initial score0 score1 pre
      plain:=?_
      ownership:=?_
      points:=witness_program_points_unique p profile initial score0 score1 pre _ _ _
      noRelease:=?_
      poForward:=witness_po_forward p profile initial score0 score1 pre _ _ _
      completionForward:=witness_completion_forward p profile initial score0 score1 pre _ _ _
      singleWriter:=witness_writes_unique p profile initial score0 score1 pre _ _ _
      payload:=witness_read_payload p profile initial score0 score1 pre
      writeBeforeRead:=witness_write_before_read p profile initial score0 score1 pre }
  · intro id event he
    exact (witness_event_basic p profile initial score0 score1 pre _ _ _ id event he).1
  · intro id event he
    exact (witness_event_basic p profile initial score0 score1 pre _ _ _ id event he).2.1
  · intro id event he
    exact (witness_event_basic p profile initial score0 score1 pre _ _ _ id event he).2.2

theorem joint_nonvacuity (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) :
    ∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete :=
  ⟨witnessObserved p profile initial score0 score1 pre,
    IndependentWriterWitness.consistent _ (witness_evidence p profile initial score0 score1 pre)
      (kernel_admitted p profile initial score0 score1 pre),
    witness_execution_complete p profile initial score0 score1 pre⟩

theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) :
    (∀ e : ObservedExecution (kernel p profile initial),Consistent e → e.execution.Complete →
      Post p score0 score1 e.observe) ∧
    (∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete) :=
  ⟨fun e hc he=>universal_correctness p profile initial score0 score1 pre e hc he,
    joint_nonvacuity p profile initial score0 score1 pre⟩

#print axioms witness_read_is_observer
#print axioms witness_write_before_read
#print axioms witness_evidence
#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity
end MoERouting
