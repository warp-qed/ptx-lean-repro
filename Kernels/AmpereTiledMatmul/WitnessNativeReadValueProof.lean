import Kernels.AmpereTiledMatmul.WitnessSharedReadValueProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- All native interpreter reads, including inactive-thread parameter
reads. Observer reads are a separate remaining obligation. -/
theorem ranked_native_read_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (read : Nat) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈(observed p profile initial a b pre).execution.threadEvents thread)
    (found : (rankedGraph p (observed p profile initial a b pre)).event? read=some event)
    (hasMemory : event.memory?=some operation) (reading : operation.read=some access)
    (byte : PhysicalByte) (value : SymbolicByte) (source : WriteSource)
    (physical : access.atPhysical (memory p).layout byte value)
    (selected : (rankedGraph p (observed p profile initial a b pre)).rf byte source read) :
    (rankedGraph p (observed p profile initial a b pre)).toByteGraph.sourceValue byte source value := by
  rcases execution_thread_read_cases p profile initial a b pre thread event operation access member hasMemory reading with
    input|⟨active,known⟩
  · exact ranked_input_read_value p profile initial a b pre access input read byte value source physical selected
  · let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
    rcases known with input|⟨slice,⟨component,origin,accessEq⟩|⟨component,origin,accessEq⟩⟩
    · exact ranked_input_read_value p profile initial a b pre access input read byte value source physical selected
    · rw [accessEq] at physical
      exact ranked_a_read_value p profile c slice component read event byte value source found origin physical selected
    · rw [accessEq] at physical
      exact ranked_b_read_value p profile c slice component read event byte value source found origin physical selected

#print axioms ranked_native_read_value
end AmpereTiledMatmul.Witness
