import Kernels.MoECombine.NativeWitnessPayloadFrameProof
import Kernels.MoECombine.NativeWitnessOrderFrameProof
import Common.Proof.Witness.IndependentWriterWitnessRules

namespace MoECombine.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem witness_read_is_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).toByteGraph.reads id byte value)
    (output : byte.allocation=9) :
    ∃ site∈domain.sites,
      ((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial first second site.physical)) := by
  obtain ⟨op,hm,access,hr,physical⟩:=h
  rcases witness_memory_cases p profile initial first second pre larger extension domain rf co sc id op hm with
    ⟨thread,slot,rfl⟩ | ⟨thread,rowBound,colBound,buffer,rfl,event⟩ | ⟨site,member,rfl,event⟩
  · cases hr
    let arg:=parameterArguments p slot
    have original:=(extension.memoryAccess_physical_iff ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 (slotOffset slot)) arg.encoded arg.encoded.size _
      (parameter_access_valid p thread slot arg.encoded arg.size) byte value).mpr physical
    have parameters:=MoECombine.witness_parameter_read_initial p initial first second pre slot byte value original
    omega
  · fin_cases buffer
    · cases hr
      obtain ⟨j,byteEq,valueEq⟩:=buffer_physical p initial first second pre larger extension 0
        ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt rowBound colBound⟩
        (realBytes .f32 (first ⟨row p thread,rowBound⟩ ⟨col p thread,colBound⟩)) byte value physical
      have allocation:=congrArg PhysicalByte.allocation byteEq
      change byte.allocation=7 at allocation
      omega
    · cases hr
      obtain ⟨j,byteEq,valueEq⟩:=buffer_physical p initial first second pre larger extension 1
        ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt rowBound colBound⟩
        (realBytes .f32 (second ⟨row p thread,rowBound⟩ ⟨col p thread,colBound⟩)) byte value physical
      have allocation:=congrArg PhysicalByte.allocation byteEq
      change byte.allocation=8 at allocation
      omega
    · cases hr
  · exact ⟨site,member,event⟩

theorem witness_write_before_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (write read : Nat) (byte : PhysicalByte) (written value : SymbolicByte)
    (hw : (IndependentWriterWitness.baseGraph (witnessObserved p profile initial score0 score1 pre larger domain)).toByteGraph.writes write byte written)
    (hr : (IndependentWriterWitness.baseGraph (witnessObserved p profile initial score0 score1 pre larger domain)).toByteGraph.reads read byte value) :
    write<read := by
  obtain ⟨thread,rowBound,colBound,j,event,physical,payload⟩:=witness_write_cases p profile initial score0 score1 pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write byte written hw
  have allocation : byte.allocation=9:=congrArg PhysicalByte.allocation physical
  obtain ⟨site,hs,observer⟩:=witness_read_is_observer p profile initial score0 score1 pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read byte value hr allocation
  have before:=witness_program_position p profile initial score0 score1 pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write _ event
    ⟨(geometry p).threadId thread,28,0,0⟩ rfl
  have after:=witness_observer_position p profile initial score0 score1 pre larger extension domain
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read _ observer
    (geometry p).launch site.address rfl
  omega

section Nonvacuity
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
local notation "fixture" => witnessObserved p profile initial score0 score1 pre larger domain
local notation "g" => IndependentWriterWitness.baseGraph (witnessObserved p profile initial score0 score1 pre larger domain)
include pre extension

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
end MoECombine.NativeFrame
