import Kernels.TwoThreadAdd.NativeWitnessFrameProof
namespace TwoThreadAdd.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

section WitnessPayload
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "fixture" => witnessObserved p profile initial a b larger domain
local notation "g" => ObservedExecution.toGraph (fixture) rf co sc
include pre extension

theorem witness_parameter_physical_index (slot : Fin 3) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (parameterAccess slot (parameterPointer p slot.val)).atPhysical larger.layout byte value) :
    ∃ i : Fin 8,byte=⟨3,8*slot.val+i.val⟩ ∧ value=integerBytes 8 (parameterPointer p slot.val) i := by
  obtain ⟨i,mapped,payload⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have old := parameter_byte_resolves p slot (parameterPointer p slot.val) i
  have same := Option.some.inj ((extension.layout _ _ old).symm.trans mapped)
  exact ⟨i,same.symm,payload.symm⟩

theorem witness_unwritten_outside_output (byte : PhysicalByte)
    (outside : byte.allocation≠2 ∨ 8≤byte.offset) (write : Nat) (written : SymbolicByte) :
    ¬(g).toByteGraph.writes write byte written := by
  intro actual
  obtain ⟨t,i,_,same,_⟩ := witness_write_cases p profile initial a b pre larger extension domain
    rf co sc write byte written actual
  subst byte
  rcases outside with impossible | bounds
  · exact impossible rfl
  · have ti := t.isLt;have ii := i.isLt
    change 8≤4*t.val+i.val at bounds
    omega

/-- A witness payload is justified for every extra byte as well as A/B/C.
Extra aliases and allocation-2 offsets beyond the actual output retain W0. -/
theorem witness_result_payload (byte : PhysicalByte) :
    (resultMemory initial a b byte=initial byte ∧
      ∀ write written,¬(g).toByteGraph.writes write byte written) ∨
    ∃ write,(g).toByteGraph.writes write byte (resultMemory initial a b byte) := by
  by_cases allocation : byte.allocation=2
  · by_cases bounds : byte.offset<8
    · let t : Tid := ⟨byte.offset/4,by omega⟩
      let i : Fin 4 := ⟨byte.offset%4,by omega⟩
      have index : 4*t.val+i.val=byte.offset := by dsimp [t,i];omega
      have physical : (⟨2,4*t.val+i.val⟩ : PhysicalByte)=byte := by
        cases byte
        simp_all only [PhysicalByte.mk.injEq]
      have written := witness_write_bytes p profile initial a b pre larger extension domain rf co sc t i
      rw [physical] at written
      have payload : resultMemory initial a b byte=integerBytes 4 (a t+b t) i := by
        simp only [resultMemory,ite_eq_left allocation,inputByte,dite_eq_left bounds]
        rfl
      exact Or.inr ⟨7+8*t.val,by simpa only [payload] using written⟩
    · exact Or.inl ⟨by simp [resultMemory,allocation,inputByte,bounds],
        witness_unwritten_outside_output p profile initial a b pre larger extension domain rf co sc byte (Or.inr (by omega))⟩
  · exact Or.inl ⟨by simp [resultMemory,allocation],
      witness_unwritten_outside_output p profile initial a b pre larger extension domain rf co sc byte (Or.inl allocation)⟩

theorem witness_payload (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (g).toByteGraph.reads id byte value) :
    (value=initial byte ∧ ∀ write written,¬(g).toByteGraph.writes write byte written) ∨
    ∃ write,(g).toByteGraph.writes write byte value := by
  obtain ⟨operation,found,access,selected,physical⟩ := reading
  rcases witness_memory_cases p profile initial a b pre larger extension domain rf co sc id operation found with
    ⟨t,slot,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨site,member,_,rfl⟩
  · cases selected
    obtain ⟨i,rfl,rfl⟩ := witness_parameter_physical_index p initial a b pre larger extension slot byte value physical
    exact Or.inl ⟨(pre_parameter_slot p initial a b pre slot i).symm,
      witness_unwritten_outside_output p profile initial a b pre larger extension domain rf co sc _ (Or.inl (by change 3≠2;decide))⟩
  · cases selected
    obtain ⟨i,rfl,rfl⟩ := buffer_physical_index p initial a b pre larger extension .a t (a t) byte value physical
    exact Or.inl ⟨(pre.inputA t i).symm,
      witness_unwritten_outside_output p profile initial a b pre larger extension domain rf co sc _ (Or.inl (by change 0≠2;decide))⟩
  · cases selected
    obtain ⟨i,rfl,rfl⟩ := buffer_physical_index p initial a b pre larger extension .b t (b t) byte value physical
    exact Or.inl ⟨(pre.inputB t i).symm,
      witness_unwritten_outside_output p profile initial a b pre larger extension domain rf co sc _ (Or.inl (by change 1≠2;decide))⟩
  · cases selected
  · cases selected
    have same := observer_access_physical_unique larger.layout site (resultMemory initial a b site.physical)
      byte value (domain.resolved site member) physical
    rw [same.1,same.2]
    exact witness_result_payload p profile initial a b pre larger extension domain rf co sc site.physical

theorem witness_reads_output_observer (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.reads id byte value) (hb : byte.allocation=2) : 18 ≤ id := by
  obtain ⟨op,hop,access,hr,hphysical⟩:=h
  rcases witness_memory_cases p profile initial a b pre larger extension domain rf co sc id op hop with
    ⟨t,slot,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨site,hs,hid,rfl⟩
  · cases hr
    have ha:=parameter_access_allocation p larger extension slot (parameterPointer p slot.val) byte value hphysical
    omega
  · cases hr
    obtain ⟨i,heq,_⟩:=buffer_physical_index p initial a b pre larger extension .a t (a t) byte value hphysical
    have ha:=congrArg PhysicalByte.allocation heq
    change byte.allocation=0 at ha
    omega
  · cases hr
    obtain ⟨i,heq,_⟩:=buffer_physical_index p initial a b pre larger extension .b t (b t) byte value hphysical
    have ha:=congrArg PhysicalByte.allocation heq
    change byte.allocation=1 at ha
    omega
  · cases hr
  · exact hid


theorem witness_write_before_read (write read : Nat) (byte : PhysicalByte) (written value : SymbolicByte)
    (hw : (g).toByteGraph.writes write byte written) (hr : (g).toByteGraph.reads read byte value) : write<read := by
  obtain ⟨t,i,rfl,rfl,_⟩ := witness_write_cases p profile initial a b pre larger extension domain rf co sc write byte written hw
  have observer := witness_reads_output_observer p profile initial a b pre larger extension domain rf co sc read _ value hr rfl
  have bound := t.isLt
  omega
end WitnessPayload

theorem witness_evidence (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) :
    IndependentWriterWitness.Evidence (witnessObserved p profile initial a b larger domain) := by
  exact
    { complete := witness_execution_complete p profile initial a b pre larger extension
      plain := witness_plain_events p profile initial a b pre larger extension domain _ _ _
      ownership := witness_ownership p profile initial a b pre larger extension domain _ _ _
      points := witness_program_points_unique p profile initial a b pre larger extension domain _ _ _
      noRelease := witness_no_release p profile initial a b pre larger extension domain _ _ _
      poForward := witness_po_forward p profile initial a b pre larger extension domain _ _ _
      completionForward := witness_completion_forward p profile initial a b pre larger extension domain _ _ _
      singleWriter := witness_writes_unique p profile initial a b pre larger extension domain _ _ _
      payload := witness_payload p profile initial a b pre larger extension domain _ _ _
      writeBeforeRead := witness_write_before_read p profile initial a b pre larger extension domain _ _ _ }

theorem extended_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger) :
    KernelAdmitted (extendedKernel p profile initial larger) := by
  have old := admitted p profile initial
  refine ⟨old.geometry,old.instructions,?_⟩
  change larger.addressing.compatibleWindows
  rw [extension.addressing]
  exact old.addressWindows

/-- The SAME actual expanded candidate supplies all 22 constraints and Complete.
The domain covers every allocated global physical byte, including all extra views. -/
theorem joint_nonvacuity (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) :
    ∃ e : ObservedExecution (extendedKernel p profile initial larger),Consistent e ∧ e.execution.Complete :=
  ⟨witnessObserved p profile initial a b larger domain,
    IndependentWriterWitness.consistent _ (witness_evidence p profile initial a b pre larger extension domain)
      (extended_admitted p profile initial larger extension),
    witness_execution_complete p profile initial a b pre larger extension⟩

theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) :
    (∀ e : ObservedExecution (extendedKernel p profile initial larger),Consistent e → e.execution.Complete → Post a b e.observe) ∧
    (∃ e : ObservedExecution (extendedKernel p profile initial larger),Consistent e ∧ e.execution.Complete) :=
  ⟨fun e consistent complete => universal_correctness p profile initial a b pre larger extension e consistent complete,
    joint_nonvacuity p profile initial a b pre larger extension domain⟩

#print axioms witness_result_payload
#print axioms witness_payload
#print axioms witness_evidence
#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity
end TwoThreadAdd.Unified.NativeFrame
