import Kernels.HopperMatmulParam.InputByteLayoutProof
import Kernels.HopperMatmulParam.InputReadonlyProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Recover actual source-read bytes from original storage on the SAME
candidate. The access constructor, source event and full original bounds
are retained; this is not a replacement Oracle. -/
theorem source_read_bytes_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (offset : Nat)
    (payload : EncodedScalar) (access : MemoryAccess SymbolicByte)
    (span : offset+payload.size≤p.byteLength buffer)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)) payload payload.size=.ok access)
    (notOutput : buffer.allocation≠2) (notShared : buffer.allocation≠6)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (read : operation.read=some access)
    (i : Fin access.footprint.size) :
    access.payload i=initial ⟨buffer.allocation,offset+i.val⟩ := by
  have layout:=source_access_byte_layout p initial a b pre thread buffer offset payload access span made i
  have reads : (w.graph e).toByteGraph.reads id ⟨buffer.allocation,offset+i.val⟩ (access.payload i):=
    ⟨operation,found,access,read,access.footprint.byteAt i,access.atAddress_byteAt i,layout⟩
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨buffer.allocation,offset+i.val⟩ (access.payload i) reads
    (input_untainted_of_original_pre p profile initial a b pre e admission complete w
      _ notOutput notShared id)
    (fun write written=>input_unwritten_of_original_pre p profile initial a b pre e admission complete w
      _ notOutput notShared write written)

#print axioms source_read_bytes_of_enabled_laws
end HopperMatmulParam
