import Kernels.MoECombine.WitnessPositionsProof
import Kernels.MoECombine.AdmissionProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem witness_read_is_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial first second pre).toGraph rf co sc).toByteGraph.reads id byte value)
    (output : byte.allocation=9) :
    ∃ site∈observationSites p,
      ((witnessObserved p profile initial first second pre).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial first second site.physical)) := by
  obtain ⟨op,hm,access,hr,physical⟩:=h
  rcases witness_memory_cases p profile initial first second pre rf co sc id op hm with
    ⟨thread,slot,rfl⟩ | ⟨thread,rowBound,colBound,buffer,rfl,event⟩ | ⟨site,member,rfl,event⟩
  · cases hr
    have parameters:=witness_parameter_read_initial p initial first second pre slot byte value physical
    omega
  · fin_cases buffer
    · cases hr
      obtain ⟨j,byteEq,valueEq⟩:=buffer_access_physical p initial first second pre 0
        ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt rowBound colBound⟩
        (realBytes .f32 (first ⟨row p thread,rowBound⟩ ⟨col p thread,colBound⟩)) byte value physical
      have allocation:=congrArg PhysicalByte.allocation byteEq
      change byte.allocation=7 at allocation
      omega
    · cases hr
      obtain ⟨j,byteEq,valueEq⟩:=buffer_access_physical p initial first second pre 1
        ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt rowBound colBound⟩
        (realBytes .f32 (second ⟨row p thread,rowBound⟩ ⟨col p thread,colBound⟩)) byte value physical
      have allocation:=congrArg PhysicalByte.allocation byteEq
      change byte.allocation=8 at allocation
      omega
    · cases hr
  · exact ⟨site,member,event⟩

theorem witness_write_before_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1)
    (write read : Nat) (byte : PhysicalByte) (written value : SymbolicByte)
    (hw : (IndependentWriterWitness.baseGraph (witnessObserved p profile initial score0 score1 pre)).toByteGraph.writes write byte written)
    (hr : (IndependentWriterWitness.baseGraph (witnessObserved p profile initial score0 score1 pre)).toByteGraph.reads read byte value) :
    write<read := by
  obtain ⟨thread,rowBound,colBound,j,event,physical,payload⟩:=witness_write_cases p profile initial score0 score1 pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write byte written hw
  have allocation : byte.allocation=9:=congrArg PhysicalByte.allocation physical
  obtain ⟨site,hs,observer⟩:=witness_read_is_observer p profile initial score0 score1 pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read byte value hr allocation
  have before:=witness_program_position p profile initial score0 score1 pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write _ event
    ⟨(geometry p).threadId thread,28,0,0⟩ rfl
  have after:=witness_observer_position p profile initial score0 score1 pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read _ observer
    (geometry p).launch site.address rfl
  omega

theorem witness_evidence (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1) :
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
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1) :
    ∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete :=
  ⟨witnessObserved p profile initial score0 score1 pre,
    IndependentWriterWitness.consistent _ (witness_evidence p profile initial score0 score1 pre)
      (kernel_admitted p profile initial score0 score1 pre),
    witness_execution_complete p profile initial score0 score1 pre⟩

theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1) :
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
end MoECombine
