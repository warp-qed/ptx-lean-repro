import Kernels.MoERouting.NativeWitnessPayloadFrameProof
import Kernels.MoERouting.NativeWitnessOrderFrameProof
import Common.Proof.Witness.IndependentWriterWitnessRules

namespace MoERouting.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem witness_read_is_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial score0 score1 pre larger domain).toGraph rf co sc).toByteGraph.reads id byte value)
    (output : byte.allocation=2) :
    ∃ site ∈ domain.sites,
      ((witnessObserved p profile initial score0 score1 pre larger domain).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial score0 score1 site.physical)) := by
  obtain ⟨op,hm,access,hr,hphysical⟩:=h
  change ((witnessObserved p profile initial score0 score1 pre larger domain).toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical larger.layout byte value at hphysical
  cases he : ((witnessObserved p profile initial score0 score1 pre larger domain).toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at hm
  | some event=>
    have memory : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using hm
    rcases witness_event_partition p profile initial score0 score1 pre larger extension domain rf co sc id event he with
      rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
    · cases memory
    · simp only [ThreadData.events,List.mem_append,List.mem_singleton] at ht
      rcases ht with ((start | parameter) | active) | exited
      · subst event;cases memory
      · obtain ⟨slot,_,rfl⟩:=List.mem_map.mp parameter
        cases memory;cases hr
        have allocation:=parameter_access_allocation p larger extension thread slot (parameterArguments p slot) byte value hphysical
        omega
      · by_cases hi : index p thread<p.n.toNat
        · simp only [witnessData,hi,↓reduceDIte,List.mem_cons,List.not_mem_nil,or_false] at active
          rcases active with rfl | rfl | rfl
          · cases memory;cases hr
            obtain ⟨j,hbyte,_⟩:=buffer_physical p initial score0 score1 pre larger extension .score0
              ⟨index p thread,hi⟩ (realBytes .f32 (score0 ⟨index p thread,hi⟩)) byte value hphysical
            have allocation:=congrArg PhysicalByte.allocation hbyte
            change byte.allocation=0 at allocation
            omega
          · cases memory;cases hr
            obtain ⟨j,hbyte,_⟩:=buffer_physical p initial score0 score1 pre larger extension .score1
              ⟨index p thread,hi⟩ (realBytes .f32 (score1 ⟨index p thread,hi⟩)) byte value hphysical
            have allocation:=congrArg PhysicalByte.allocation hbyte
            change byte.allocation=1 at allocation
            omega
          · cases memory;cases hr
        · simp [witnessData,hi] at active
      · subst event;cases memory
    · cases memory
    · exact ⟨site,hs,rfl⟩
section Nonvacuity
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
local notation "fixture" => witnessObserved p profile initial score0 score1 pre larger domain
local notation "g" => IndependentWriterWitness.baseGraph (witnessObserved p profile initial score0 score1 pre larger domain)
include pre extension

theorem witness_write_before_read (write read : Nat) (byte : PhysicalByte) (written value : SymbolicByte)
    (writing : (g).toByteGraph.writes write byte written) (reading : (g).toByteGraph.reads read byte value) : write<read := by
  obtain ⟨thread,inside,j,event,byteEq,payload⟩ := witness_write_cases p profile initial score0 score1 pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write byte written writing
  have allocation : byte.allocation=2 := congrArg PhysicalByte.allocation byteEq
  obtain ⟨site,member,observer⟩ := witness_read_is_observer p profile initial score0 score1 pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read byte value reading allocation
  have first := witness_program_position p profile initial score0 score1 pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write _ event
    ⟨(geometry p).threadId thread,19,0,0⟩ rfl
  have last := witness_observer_position p profile initial score0 score1 pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read _ observer (geometry p).launch site.address rfl
  omega

theorem extended_admitted : KernelAdmitted (extendedKernel p profile initial larger) := by
  have old := kernel_admitted p profile initial score0 score1 pre
  refine ⟨old.geometry,old.instructions,?_⟩
  change larger.addressing.compatibleWindows
  rw [extension.addressing]
  exact old.addressWindows

/-- This builder uses the original22 constraints and all actual added
Observer reads. No custom legality predicate or projected old Consistent. -/
theorem witness_evidence : IndependentWriterWitness.Evidence fixture :=
  {complete := witness_execution_complete p profile initial score0 score1 pre larger extension
   plain := fun id event found => (witness_event_basic p profile initial score0 score1 pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) id event found).1
   ownership := fun id event found => (witness_event_basic p profile initial score0 score1 pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) id event found).2.1
   points := witness_program_points_unique p profile initial score0 score1 pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
   noRelease := fun id event found => (witness_event_basic p profile initial score0 score1 pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) id event found).2.2
   poForward := witness_po_forward p profile initial score0 score1 pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
   completionForward := witness_completion_forward p profile initial score0 score1 pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
   singleWriter := witness_writes_unique p profile initial score0 score1 pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
   payload := witness_read_payload p profile initial score0 score1 pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
   writeBeforeRead := witness_write_before_read p profile initial score0 score1 pre larger extension domain}

include domain in
theorem joint_nonvacuity : ∃ e : ObservedExecution (extendedKernel p profile initial larger),
    Consistent e ∧ e.execution.Complete :=
  ⟨fixture,IndependentWriterWitness.consistent fixture
    (witness_evidence p profile initial score0 score1 pre larger extension domain)
    (extended_admitted p profile initial score0 score1 pre larger extension),
    witness_execution_complete p profile initial score0 score1 pre larger extension⟩

include domain in
theorem correctness_and_nonvacuity :
    (∀ e : ObservedExecution (extendedKernel p profile initial larger),
      Consistent e → e.execution.Complete → Post p score0 score1 e.observe) ∧
    (∃ e : ObservedExecution (extendedKernel p profile initial larger),Consistent e ∧ e.execution.Complete) :=
  ⟨universal_correctness p profile initial score0 score1 pre larger extension,
    joint_nonvacuity p profile initial score0 score1 pre larger extension domain⟩
end Nonvacuity

#print axioms witness_evidence
#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity
end
end MoERouting.NativeFrame
