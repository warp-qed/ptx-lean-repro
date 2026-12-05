import Kernels.AmpereTiledMatmul.WitnessExecutionProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A particular observer-byte choice for the existence construction.
This is not the model's observe definition or a new consistency rule.
Agreement with actual writes and all original memory laws remains to prove. -/
noncomputable def finalByte (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (physical : PhysicalByte) : SymbolicByte:=
  if physical.allocation=2 then
    if inside : physical.offset<4*(p.m.toNat*p.n.toNat) then
      matrixByte .f32 false p.m.toNat p.n.toNat (product p a b) ⟨physical.offset,inside⟩
    else initial physical
  else initial physical

/-- The actual whole-kernel execution and the ORIGINAL global observation
domain. No component or final Consistent certificate is assumed here. -/
noncomputable def observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    ObservedExecution (kernel p profile initial):=
  ⟨execution p profile initial a b pre,observationDomain p initial a b pre,finalByte p initial a b⟩

theorem observed_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    (observed p profile initial a b pre).execution.Complete :=
  execution_complete p profile initial a b pre

/-- Interpreter MachineFault freedom only, not external ISA/compiler UB-freedom. -/
theorem observed_fault_free (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    (observed p profile initial a b pre).execution.FaultFree :=
  execution_fault_free p profile initial a b pre

theorem final_byte_outside_C (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (physical : PhysicalByte)
    (outside : physical.allocation≠2) : finalByte p initial a b physical=initial physical := by
  simp only [finalByte,outside,ite_false]

#print axioms observed_complete
#print axioms observed_fault_free
#print axioms final_byte_outside_C
end AmpereTiledMatmul.Witness
