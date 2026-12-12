import Kernels.AmpereTiledMatmul.NativeSharedAccessOrderingFrameProof
import Kernels.AmpereTiledMatmul.SharedPhysicalAddressProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
include pre extension complete constraints

/-- Every actual shared facet is a program access whose entire old physical
footprint has been proved covered. Actual global Observer aliases are kept
in the graph and excluded here only by their virtual footprint space. -/
theorem selected_shared_original_physical (id : Nat) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (cta : CTAId)
    (found : (w.graph e).memory? id=some operation)
    (selected : operation.read=some access ∨ operation.write=some access)
    (shared : access.footprint.space=.shared cta) (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical larger.layout byte value) : access.atPhysical (memory p).layout byte value := by
  rcases graph_memory_cases p profile initial larger e w id operation found with
    ⟨event,member,here,memory⟩ | ⟨site,inside,observer,_⟩
  · exact (program_access_physical_iff p profile initial a b pre larger extension e complete w constraints
      event operation access member memory selected byte value).mpr physical
  · rw [observer] at selected
    rcases selected with reading | writing
    · cases reading
      change site.address.space=.shared cta at shared
      obtain ⟨device,space⟩:=e.domain.global site inside
      rw [space] at shared;cases shared
    · cases writing

/-- Old source coverage supplies the original shared-offset injectivity.
Both endpoints are then mapped into the actual enlarged graph; no global
no-alias assumption or extra Pre restriction is introduced. -/
theorem shared_accesses_common_address (first second : Nat)
    (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte) (cta : CTAId)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstHere : (w.graph e).memory? first=some firstOperation)
    (secondHere : (w.graph e).memory? second=some secondOperation)
    (firstSelected : firstOperation.read=some firstAccess ∨ firstOperation.write=some firstAccess)
    (secondSelected : secondOperation.read=some secondAccess ∨ secondOperation.write=some secondAccess)
    (firstSpace : firstAccess.footprint.space=.shared cta)
    (secondSpace : secondAccess.footprint.space=.shared cta)
    (firstPhysical : firstAccess.atPhysical larger.layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical larger.layout byte secondValue) :
    ∃ address,(w.graph e).accessesAddress first address byte ∧ (w.graph e).accessesAddress second address byte := by
  have firstOld:=selected_shared_original_physical p profile initial a b pre larger extension e complete w constraints
    first firstOperation firstAccess cta firstHere firstSelected firstSpace byte firstValue firstPhysical
  have secondOld:=selected_shared_original_physical p profile initial a b pre larger extension e complete w constraints
    second secondOperation secondAccess cta secondHere secondSelected secondSpace byte secondValue secondPhysical
  obtain ⟨i,firstMapped,_⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp firstOld
  obtain ⟨j,secondMapped,_⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp secondOld
  have same:=shared_physical_same_address p cta _ _ byte
    (show (firstAccess.footprint.byteAt i).space=.shared cta from firstSpace)
    (show (secondAccess.footprint.byteAt j).space=.shared cta from secondSpace) firstMapped secondMapped
  refine ⟨firstAccess.footprint.byteAt i,⟨extension.layout _ _ firstMapped,firstOperation,firstAccess,
    firstHere,firstSelected,firstAccess.footprint.at_mem i⟩,?_,secondOperation,secondAccess,secondHere,secondSelected,?_⟩
  · change larger.layout (firstAccess.footprint.byteAt i)=some byte
    rw [same];exact extension.layout _ _ secondMapped
  · rw [same];exact secondAccess.footprint.at_mem j

/-- Publication/reuse base order becomes byte/proxy cause only after
checking both actual physical endpoints and their generic proxies. -/
theorem shared_byte_cause_of_ordered_accesses (first second : Nat)
    (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte) (cta : CTAId)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstHere : (w.graph e).memory? first=some firstOperation)
    (secondHere : (w.graph e).memory? second=some secondOperation)
    (firstSelected : firstOperation.read=some firstAccess ∨ firstOperation.write=some firstAccess)
    (secondSelected : secondOperation.read=some secondAccess ∨ secondOperation.write=some secondAccess)
    (firstSpace : firstAccess.footprint.space=.shared cta)
    (secondSpace : secondAccess.footprint.space=.shared cta)
    (firstPhysical : firstAccess.atPhysical larger.layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical larger.layout byte secondValue)
    (firstProxy : firstOperation.attributes.proxy=.generic)
    (secondProxy : secondOperation.attributes.proxy=.generic)
    (ordered : w.base e first second ∨ w.base e second first) :
    w.cause e byte first second ∨ w.cause e byte second first := by
  obtain ⟨address,firstEndpoint,secondEndpoint⟩:=shared_accesses_common_address p profile initial a b pre
    larger extension e complete w constraints first second firstOperation secondOperation firstAccess secondAccess cta
    byte firstValue secondValue firstHere secondHere firstSelected secondSelected firstSpace secondSpace firstPhysical secondPhysical
  exact classified_shared_byte_cause_of_base_order p profile initial larger e w first second byte address ordered
    firstEndpoint secondEndpoint ⟨firstOperation,firstHere,firstProxy⟩ ⟨secondOperation,secondHere,secondProxy⟩

end
#print axioms selected_shared_original_physical
#print axioms shared_accesses_common_address
#print axioms shared_byte_cause_of_ordered_accesses
end AmpereTiledMatmul.NativeFrame
