import Kernels.AmpereTiledMatmul.NativeWitnessProgramMemoryFrameProof
import Kernels.AmpereTiledMatmul.NativeWitnessAsyncProtocolFrameProof
import Kernels.AmpereTiledMatmul.NativeSharedAccessOrderingFrameProof
import Kernels.AmpereTiledMatmul.WitnessWritePhysicalProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
include extension

/-- Actual write classification and its original physical byte are obtained
from the positive execution, without new Consistent or no-race assumptions. -/
theorem graph_positive_written_byte (w : ConsistencyWitness) (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph (observed p profile initial a b pre larger domain bytes)).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte),
      (w.graph (observed p profile initial a b pre larger domain bytes)).event? id=some event ∧
      PositiveWriteAt p ⟨initial,a,b,pre,thread,active⟩ event access ∧
      access.atPhysical (memory p).layout byte value := by
  have oldWrite : (w.graph (Witness.observed p profile initial a b pre)).toByteGraph.writes id byte value:=
    (observed_writes_original_iff p profile initial a b pre larger extension domain bytes id byte value).mp written
  obtain ⟨thread,active,event,access,found,classified,physical⟩:=
    Witness.graph_positive_written_byte p profile initial a b pre w id byte value oldWrite
  have native : ∀ launch address,event.origin≠.observer launch address:=by
    intro launch address
    rcases classified with ⟨slice,isB,shape⟩|⟨i,eventEq,_⟩
    · rw [shape.1];intro impossible;cases impossible
    · rw [eventEq];intro impossible;cases impossible
  exact ⟨thread,active,event,access,
    (native_event_lookup_iff p profile initial a b pre larger extension domain bytes w.rf w.co w.sc id event native).mpr found,
    classified,physical⟩

/-- Original shared-offset injectivity supplies a common virtual byte.
The extension maps both endpoints into the actual enlarged graph. -/
theorem shared_byte_cause_of_ordered_accesses (w : ConsistencyWitness)
    (first second : Nat) (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte) (cta : CTAId)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstHere : (w.graph (observed p profile initial a b pre larger domain bytes)).memory? first=some firstOperation)
    (secondHere : (w.graph (observed p profile initial a b pre larger domain bytes)).memory? second=some secondOperation)
    (firstSelected : firstOperation.read=some firstAccess ∨ firstOperation.write=some firstAccess)
    (secondSelected : secondOperation.read=some secondAccess ∨ secondOperation.write=some secondAccess)
    (firstSpace : firstAccess.footprint.space=.shared cta)
    (secondSpace : secondAccess.footprint.space=.shared cta)
    (firstPhysical : firstAccess.atPhysical (memory p).layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical (memory p).layout byte secondValue)
    (firstProxy : firstOperation.attributes.proxy=.generic)
    (secondProxy : secondOperation.attributes.proxy=.generic)
    (ordered : w.base (observed p profile initial a b pre larger domain bytes) first second ∨
      w.base (observed p profile initial a b pre larger domain bytes) second first) :
    w.cause (observed p profile initial a b pre larger domain bytes) byte first second ∨
      w.cause (observed p profile initial a b pre larger domain bytes) byte second first := by
  let e:=observed p profile initial a b pre larger domain bytes
  obtain ⟨i,firstMapped,_⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp firstPhysical
  obtain ⟨j,secondMapped,_⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp secondPhysical
  have same:=Verification.shared_physical_same_address p cta _ _ byte
    (show (firstAccess.footprint.byteAt i).space=.shared cta from firstSpace)
    (show (secondAccess.footprint.byteAt j).space=.shared cta from secondSpace) firstMapped secondMapped
  have firstEndpoint : (w.graph e).accessesAddress first (firstAccess.footprint.byteAt i) byte:=
    ⟨extension.layout _ _ firstMapped,firstOperation,firstAccess,firstHere,firstSelected,firstAccess.footprint.at_mem i⟩
  have secondEndpoint : (w.graph e).accessesAddress second (firstAccess.footprint.byteAt i) byte:=by
    rw [same]
    exact ⟨extension.layout _ _ secondMapped,secondOperation,secondAccess,secondHere,secondSelected,secondAccess.footprint.at_mem j⟩
  exact NativeFrame.classified_shared_byte_cause_of_base_order p profile initial larger e w first second byte _ ordered
    firstEndpoint secondEndpoint ⟨firstOperation,firstHere,firstProxy⟩ ⟨secondOperation,secondHere,secondProxy⟩

end
end AmpereTiledMatmul.NativeWitness
