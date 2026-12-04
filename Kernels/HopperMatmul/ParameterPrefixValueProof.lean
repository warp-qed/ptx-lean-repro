import Kernels.HopperMatmul.ParameterValueProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem complete_parameter_normal_form (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ answers : ∀ slot,ParameterAnswer slot,
      (∀ slot,O slot.val=.scalar (answers slot).value) ∧
      ∀ count,count≤4 → runState p profile thread O count=parameterPrefix p thread answers count := by
  classical
  have existence : ∀ slot : ParameterSlot,
      ∃ answer : ParameterAnswer slot,
        O slot.val=.scalar answer.value ∧
        runState p profile thread O (slot.val+1)=
          parameterResult p thread (runState p profile thread O slot.val) slot
            answer.value answer.encoded answer.size := by
    intro slot
    obtain ⟨value,encoded,hsize,ho,ht,he,hn⟩ :=
      complete_actual_parameter p profile thread O steps hexit slot
    exact ⟨⟨value,encoded,hsize,ht,he⟩,ho,hn⟩
  let answers : ∀ slot,ParameterAnswer slot:=fun slot=>Classical.choose (existence slot)
  have selected (slot : ParameterSlot) := Classical.choose_spec (existence slot)
  refine ⟨answers,fun slot=>(selected slot).1,?_⟩
  intro count hc
  induction count with
  | zero => rfl
  | succ count ih =>
    have hlt : count<4 := by omega
    let slot : ParameterSlot:=⟨count,hlt⟩
    have hnext := (selected slot).2
    change runState p profile thread O (count+1)=
      parameterResult p thread (runState p profile thread O count) slot
        (answers slot).value (answers slot).encoded (answers slot).size at hnext
    rw [hnext,ih (by omega)]
    simp [parameterPrefix,hlt,slot]

theorem parameter_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) (count : Nat) (hc : count≤4) :
    (parameterPrefix p thread answers count).pc=count ∧
    (parameterPrefix p thread answers count).status=.running ∧
    (parameterPrefix p thread answers count).query=count ∧
    (parameterPrefix p thread answers count).instruction=count+1 := by
  induction count with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ count ih =>
    obtain ⟨hpc,hs,hq,hi⟩:=ih (by omega)
    have hlt : count<4 := by omega
    simp only [parameterPrefix,hlt,↓reduceDIte,parameterResult,MachineState.write,
      MachineState.advance,MachineState.emitMemory]
    exact ⟨congrArg (·+1) hpc,hs,congrArg (·+1) hq,congrArg (·+1) hi⟩

theorem parameter_prefix_register (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) (slot : ParameterSlot) :
    (parameterPrefix p thread answers 4).registers (slotDst slot)=some (answers slot).value := by
  fin_cases slot <;> simp [parameterPrefix,parameterResult,MachineState.write,
    MachineState.advance,MachineState.emitMemory,MachineState.initial,slotDst,PTX.put]


theorem parameter_registers_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (runState p profile thread (e.execution.oracle thread) 4).registers (slotDst slot)=
      some (expectedParameterValue p slot) := by
  obtain ⟨answers,ho,hprefix⟩:=complete_parameter_normal_form p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  rw [hprefix 4 (by decide),parameter_prefix_register]
  have known:=parameter_oracle_of_enabled_witness p profile initial a b pre e admission complete w laws thread slot
  have eq:= (ho slot).symm.trans known
  have valueEq : (answers slot).value=expectedParameterValue p slot := by
    injection eq
  rw [valueEq]


#print axioms complete_parameter_normal_form
#print axioms parameter_prefix_frame
#print axioms parameter_prefix_register
#print axioms parameter_registers_of_enabled_witness

/-- The actual entry words are original launch parameters when the SAME
witness's guarded memory laws have been enabled. This does not prove that
the guard holds, nor change the original launch Pre. -/
theorem entry_parameters_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p))
    (snapshot : EntrySnapshot p profile thread (e.execution.oracle thread)) :
    snapshot.mapA=p.mapA ∧ snapshot.mapB=p.mapB ∧ snapshot.output=p.c ∧ snapshot.tripCount=p.slices := by
  have first:=parameter_registers_of_enabled_witness p profile initial a b pre e admission complete w laws thread ⟨0,by decide⟩
  have second:=parameter_registers_of_enabled_witness p profile initial a b pre e admission complete w laws thread ⟨1,by decide⟩
  have output:=parameter_registers_of_enabled_witness p profile initial a b pre e admission complete w laws thread ⟨2,by decide⟩
  have trip:=parameter_registers_of_enabled_witness p profile initial a b pre e admission complete w laws thread ⟨3,by decide⟩
  change (runState p profile thread (e.execution.oracle thread) 4).registers 20=some (.bits 64 p.mapA) at first
  change (runState p profile thread (e.execution.oracle thread) 4).registers 21=some (.bits 64 p.mapB) at second
  change (runState p profile thread (e.execution.oracle thread) 4).registers 22=some (.bits 64 p.c) at output
  change (runState p profile thread (e.execution.oracle thread) 4).registers 4=some (.bits 32 p.slices) at trip
  rw [snapshot.parameterWords.1] at first
  rw [snapshot.parameterWords.2.1] at second
  rw [snapshot.parameterWords.2.2.1] at output
  rw [snapshot.parameterWords.2.2.2] at trip
  exact ⟨by simpa using first,by simpa using second,by simpa using output,by simpa using trip⟩

#print axioms entry_parameters_of_enabled_witness
end HopperMatmul
