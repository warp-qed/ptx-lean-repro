import Kernels.HopperMatmulParam.ScalarInputProof
import Common.Proof.Execution.Trace.RunRules
namespace HopperMatmulParam
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def descriptorParameterResult (p : Params) (state : MachineState) (slot : Fin 2) : MachineState:=
  state.advance.write (20+slot.val)
    (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*slot.val)))

theorem actual_descriptor_conversion (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (slot : Fin 2) :
    state.evalCvtaParam (geometry p) thread (memory p initial) (descriptorConversion slot)=
      .ok (descriptorParameterResult p state slot):=by
  obtain ⟨next,success,_,_,_,stateEq⟩:=descriptor_conversion_exists p initial a b pre thread state slot
  simpa only [stateEq,descriptorParameterResult] using success

def descriptorEntry (p : Params) (thread : ThreadCoord (geometry p)) : MachineState:=
  descriptorParameterResult p
    (descriptorParameterResult p (MachineState.initial (geometry p) thread) 0) 1

def fixedEntry (p : Params) (thread : ThreadCoord (geometry p)) : MachineState:=
  scalarParameterResult p thread (scalarParameterResult p thread (descriptorEntry p thread) .output) .slices

/-- The four ACTUAL decoded source instructions execute under original Pre,
for every data Oracle. This is an entry bridge for the pipeline proof. -/
theorem actual_fixed_entry (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) :
    MachineState.run program (geometry p) thread profile (memory p initial) oracle 4=fixedEntry p thread:=by
  let start:=MachineState.initial (geometry p) thread
  let first:=descriptorParameterResult p start 0
  let second:=descriptorEntry p thread
  let third:=scalarParameterResult p thread second .output
  have run1 : MachineState.run program (geometry p) thread profile (memory p initial) oracle 1=first:=by
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) oracle
      0 start first (.cvtaParam (descriptorConversion 0)) rfl rfl
      (source_descriptor_fetch 0) (actual_descriptor_conversion p initial a b pre thread start 0)
  have run2 : MachineState.run program (geometry p) thread profile (memory p initial) oracle 2=second:=by
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) oracle
      1 first second (.cvtaParam (descriptorConversion 1)) run1 rfl
      (source_descriptor_fetch 1) (actual_descriptor_conversion p initial a b pre thread first 1)
  have run3 : MachineState.run program (geometry p) thread profile (memory p initial) oracle 3=third:=by
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) oracle
      2 second third (.load (scalarParameterLoad .output)) run2 rfl
      (source_scalar_parameter_fetch .output) (actual_scalar_parameter_load p initial a b pre thread second oracle .output)
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) oracle
    3 third (fixedEntry p thread) (.load (scalarParameterLoad .slices)) run3 rfl
    (source_scalar_parameter_fetch .slices) (actual_scalar_parameter_load p initial a b pre thread third oracle .slices)

theorem fixed_entry_inputs (p : Params) (thread : ThreadCoord (geometry p)) :
    (fixedEntry p thread).registers 20=some (.bits 64 p.parameterWindow.base) ∧
    (fixedEntry p thread).registers 21=some (.bits 64 (p.parameterWindow.base+128)) ∧
    (fixedEntry p thread).registers 22=some (.bits 64 p.c) ∧
    (fixedEntry p thread).registers 4=some (.bits 32 p.slices) ∧
    (fixedEntry p thread).pc=4 ∧ (fixedEntry p thread).query=0:=by
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    ScalarParameter.register,scalarParameterValue,ScalarParameter.width,scalarParameterBits,IntegerWidth.bits,
    MachineState.write,PTX.put,MachineState.advance,MachineState.emitMemory,MachineState.initial]

#print axioms actual_fixed_entry
#print axioms fixed_entry_inputs
end HopperMatmulParam
