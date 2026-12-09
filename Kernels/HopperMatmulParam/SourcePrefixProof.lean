import Kernels.HopperMatmulParam.ParameterInputProof
import Common.Proof.Execution.State.CvtaParamRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def descriptorConversion (slot : Fin 2) : CvtaParamInstruction:=
  ⟨.b64,20+slot.val,.immediate (.bits 64 (BitVec.ofNat 64 (128*slot.val)))⟩

/-- These are the first two instructions of the decoded actual PTX, rather
than a separate handwritten program. -/
theorem source_descriptor_fetch (slot : Fin 2) :
    program[slot.val]?=some ⟨none,.cvtaParam (descriptorConversion slot)⟩:=by
  fin_cases slot <;> rfl

/-- A successful actual cvta at source slot0 retains a checked alias.
The following descriptor read is the host input for EVERY Oracle. -/
theorem successful_descriptor_A_conversion (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (s next : MachineState)
    (success : s.evalCvtaParam (geometry p) thread (memory p initial)
      (descriptorConversion 0)=.ok next) :
    ∃ converted : (memory p initial).addressing.ParameterGenericAddress ((geometry p).threadId thread)
        ⟨.kernelParam p.launch.device p.launch.grid,0⟩,
      next.registers 20=some (.bits 64 converted.address) ∧ next.query=s.query ∧
      ∀ (oracle : Oracle) (query : Nat),
        MachineState.readTensorMapInput (memory p initial) ((geometry p).threadId thread) oracle query
          .generic converted.address=.ok (aMap p,query):=by
  obtain ⟨value,raw,converted,hvalue,hraw,_,_,nextState⟩:=
    MachineState.evalCvtaParam_provenance s next (geometry p) thread (memory p initial)
      (descriptorConversion 0) success
  have valueEq : value=.bits 64 (0:BitVec 64):=Except.ok.inj hvalue.symm
  subst value
  have rawEq : raw=(0:BitVec 64):=Except.ok.inj hraw.symm
  subst raw
  refine ⟨converted,?_,?_,?_⟩
  · rw [nextState]
    simp [descriptorConversion,MachineState.write,PTX.put,AddressWidth.bits]
  · rw [nextState];rfl
  · intro oracle query
    exact descriptor_A_input p initial a b pre thread oracle query converted

/-- A successful actual cvta at source slot1 retains a checked alias.
The following descriptor read is the host input for EVERY Oracle. -/
theorem successful_descriptor_B_conversion (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (s next : MachineState)
    (success : s.evalCvtaParam (geometry p) thread (memory p initial)
      (descriptorConversion 1)=.ok next) :
    ∃ converted : (memory p initial).addressing.ParameterGenericAddress ((geometry p).threadId thread)
        ⟨.kernelParam p.launch.device p.launch.grid,128⟩,
      next.registers 21=some (.bits 64 converted.address) ∧ next.query=s.query ∧
      ∀ (oracle : Oracle) (query : Nat),
        MachineState.readTensorMapInput (memory p initial) ((geometry p).threadId thread) oracle query
          .generic converted.address=.ok (bMap p,query):=by
  obtain ⟨value,raw,converted,hvalue,hraw,_,_,nextState⟩:=
    MachineState.evalCvtaParam_provenance s next (geometry p) thread (memory p initial)
      (descriptorConversion 1) success
  have valueEq : value=.bits 64 (128:BitVec 64):=Except.ok.inj hvalue.symm
  subst value
  have rawEq : raw=(128:BitVec 64):=Except.ok.inj hraw.symm
  subst raw
  refine ⟨converted,?_,?_,?_⟩
  · rw [nextState]
    simp [descriptorConversion,MachineState.write,PTX.put,AddressWidth.bits]
  · rw [nextState];rfl
  · intro oracle query
    exact descriptor_B_input p initial a b pre thread oracle query converted

#print axioms source_descriptor_fetch
#print axioms successful_descriptor_A_conversion
#print axioms successful_descriptor_B_conversion
end HopperMatmulParam
