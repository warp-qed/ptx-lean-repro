import Kernels.Elementwise.NativeWitnessPayloadFrameProof

namespace Elementwise.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem witness_read_is_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).toByteGraph.reads id byte value)
    (hb : byte.allocation=1) :
    ∃ site ∈ domain.sites,
      ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial xs alpha beta site.physical)) := by
  obtain ⟨op,hm,access,hr,hphysical⟩:=h
  change ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical larger.layout byte value at hphysical
  rcases complete_event_memory_cases p profile initial xs alpha beta pre larger extension (witnessObserved p profile initial xs alpha beta pre larger domain)
    (witness_execution_complete p profile initial xs alpha beta pre larger extension) rf co sc id op hm with
      ⟨thread,slot,answer,rfl⟩ |
      ⟨thread,d,hd,ha,hfinal,x,read,write,ho,hkind⟩ |
      ⟨site,hs,rfl,hevent⟩
  · cases hr
    have hparam:=parameter_access_allocation p initial larger extension thread slot answer byte value hphysical
    omega
  · obtain ⟨hi,hread,hwrite⟩:=witness_any_active_accesses p initial xs alpha beta pre thread d hd ha x read write ho
    rcases hkind with ⟨rfl,hevent⟩ | ⟨rfl,hevent⟩
    · cases hr
      rw [hread] at hphysical
      obtain ⟨j,hbyte,hvalue⟩:=buffer_physical p initial xs alpha beta pre larger extension .x
        ⟨index p thread,hi⟩ x byte value hphysical
      have halloc : byte.allocation=0:=congrArg PhysicalByte.allocation hbyte
      omega
    · cases hr
  · exact ⟨site,hs,hevent⟩
section Nonvacuity
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
local notation "fixture" => witnessObserved p profile initial xs alpha beta pre larger domain
local notation "g" => IndependentWriterWitness.baseGraph (witnessObserved p profile initial xs alpha beta pre larger domain)
include pre extension

theorem witness_write_before_read (write read : Nat) (byte : PhysicalByte) (written value : SymbolicByte)
    (writing : (g).toByteGraph.writes write byte written) (reading : (g).toByteGraph.reads read byte value) : write<read := by
  obtain ⟨thread,inside,j,event,byteEq,payload⟩ := witness_write_cases p profile initial xs alpha beta pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write byte written writing
  have allocation : byte.allocation=1 := congrArg PhysicalByte.allocation byteEq
  obtain ⟨site,member,observer⟩ := witness_read_is_observer p profile initial xs alpha beta pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read byte value reading allocation
  have first := witness_program_position p profile initial xs alpha beta pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write _ event
    ⟨(geometry p).threadId thread,17,0,0⟩ rfl
  have last := witness_observer_position p profile initial xs alpha beta pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read _ observer (geometry p).launch site.address rfl
  omega

theorem extended_admitted : KernelAdmitted (extendedKernel p profile initial larger) := by
  have old := kernel_admitted p profile initial xs alpha beta pre
  refine ⟨old.geometry,old.instructions,?_⟩
  change larger.addressing.compatibleWindows
  rw [extension.addressing]
  exact old.addressWindows

/-- This builder uses the original22 constraints and all actual added
Observer reads. No custom legality predicate or projected old Consistent. -/
theorem witness_evidence : IndependentWriterWitness.Evidence fixture :=
  {complete := witness_execution_complete p profile initial xs alpha beta pre larger extension
   plain := fun id event found => (witness_event_basic p profile initial xs alpha beta pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) id event found).1
   ownership := fun id event found => (witness_event_basic p profile initial xs alpha beta pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) id event found).2.1
   points := witness_program_points_unique p profile initial xs alpha beta pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
   noRelease := fun id event found => (witness_event_basic p profile initial xs alpha beta pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) id event found).2.2
   poForward := witness_po_forward p profile initial xs alpha beta pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
   completionForward := witness_completion_forward p profile initial xs alpha beta pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
   singleWriter := witness_writes_unique p profile initial xs alpha beta pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
   payload := witness_read_payload p profile initial xs alpha beta pre larger extension domain
     (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
   writeBeforeRead := witness_write_before_read p profile initial xs alpha beta pre larger extension domain}

include domain in
theorem joint_nonvacuity : ∃ e : ObservedExecution (extendedKernel p profile initial larger),
    Consistent e ∧ e.execution.Complete :=
  ⟨fixture,IndependentWriterWitness.consistent fixture
    (witness_evidence p profile initial xs alpha beta pre larger extension domain)
    (extended_admitted p profile initial xs alpha beta pre larger extension),
    witness_execution_complete p profile initial xs alpha beta pre larger extension⟩

include domain in
theorem correctness_and_nonvacuity :
    (∀ e : ObservedExecution (extendedKernel p profile initial larger),
      Consistent e → e.execution.Complete → Post p xs alpha beta e.observe) ∧
    (∃ e : ObservedExecution (extendedKernel p profile initial larger),Consistent e ∧ e.execution.Complete) :=
  ⟨universal_correctness p profile initial xs alpha beta pre larger extension,
    joint_nonvacuity p profile initial xs alpha beta pre larger extension domain⟩
end Nonvacuity

#print axioms witness_evidence
#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity
end
end Elementwise.NativeFrame
