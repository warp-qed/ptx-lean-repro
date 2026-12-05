import Kernels.AmpereTiledMatmul.SharedAccessOrderingProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem shared_layout_physical_offset (p : Params) (cta : CTAId) (address : ByteAddress)
    (byte : PhysicalByte) (space : address.space=.shared cta)
    (mapped : (memory p).layout address=some byte) :
    byte.offset=address.offset.toNat := by
  simp only [memory,space] at mapped
  split at mapped
  · cases mapped;rfl
  · cases mapped

/-- Within one actual shared namespace this layout preserves byte offsets.
Physical equality therefore does not hide a virtual alias requiring a fence. -/
theorem shared_physical_same_address (p : Params) (cta : CTAId)
    (first second : ByteAddress) (byte : PhysicalByte)
    (firstSpace : first.space=.shared cta) (secondSpace : second.space=.shared cta)
    (firstMapped : (memory p).layout first=some byte)
    (secondMapped : (memory p).layout second=some byte) : first=second := by
  have firstOffset:=shared_layout_physical_offset p cta first byte firstSpace firstMapped
  have secondOffset:=shared_layout_physical_offset p cta second byte secondSpace secondMapped
  have offset : first.offset=second.offset:=BitVec.eq_of_toNat_eq (firstOffset.symm.trans secondOffset)
  have space : first.space=second.space:=firstSpace.trans secondSpace.symm
  cases first;cases second
  dsimp only at offset space
  cases space;cases offset;rfl

theorem shared_accesses_common_address (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (first second : Nat) (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte) (cta : CTAId)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstHere : (w.graph e).memory? first=some firstOperation)
    (secondHere : (w.graph e).memory? second=some secondOperation)
    (firstSelected : firstOperation.read=some firstAccess ∨ firstOperation.write=some firstAccess)
    (secondSelected : secondOperation.read=some secondAccess ∨ secondOperation.write=some secondAccess)
    (firstSpace : firstAccess.footprint.space=.shared cta)
    (secondSpace : secondAccess.footprint.space=.shared cta)
    (firstPhysical : firstAccess.atPhysical (memory p).layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical (memory p).layout byte secondValue) :
    ∃ address,(w.graph e).accessesAddress first address byte ∧
      (w.graph e).accessesAddress second address byte := by
  obtain ⟨i,firstMapped,_⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp firstPhysical
  obtain ⟨j,secondMapped,_⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp secondPhysical
  have firstByteSpace : (firstAccess.footprint.byteAt i).space=.shared cta:=firstSpace
  have secondByteSpace : (secondAccess.footprint.byteAt j).space=.shared cta:=secondSpace
  have same:=shared_physical_same_address p cta _ _ byte firstByteSpace secondByteSpace firstMapped secondMapped
  refine ⟨firstAccess.footprint.byteAt i,⟨firstMapped,firstOperation,firstAccess,firstHere,firstSelected,
    firstAccess.footprint.at_mem i⟩,?_,secondOperation,secondAccess,secondHere,secondSelected,?_⟩
  · change (memory p).layout (firstAccess.footprint.byteAt i)=some byte
    rw [same];exact secondMapped
  · rw [same]
    exact secondAccess.footprint.at_mem j

theorem shared_byte_cause_of_ordered_accesses (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (first second : Nat) (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte) (cta : CTAId)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstHere : (w.graph e).memory? first=some firstOperation)
    (secondHere : (w.graph e).memory? second=some secondOperation)
    (firstSelected : firstOperation.read=some firstAccess ∨ firstOperation.write=some firstAccess)
    (secondSelected : secondOperation.read=some secondAccess ∨ secondOperation.write=some secondAccess)
    (firstSpace : firstAccess.footprint.space=.shared cta)
    (secondSpace : secondAccess.footprint.space=.shared cta)
    (firstPhysical : firstAccess.atPhysical (memory p).layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical (memory p).layout byte secondValue)
    (firstProxy : firstOperation.attributes.proxy=.generic)
    (secondProxy : secondOperation.attributes.proxy=.generic)
    (ordered : w.base e first second ∨ w.base e second first) :
    w.cause e byte first second ∨ w.cause e byte second first := by
  obtain ⟨address,firstEndpoint,secondEndpoint⟩:=shared_accesses_common_address p profile initial e w
    first second firstOperation secondOperation firstAccess secondAccess cta byte firstValue secondValue
    firstHere secondHere firstSelected secondSelected firstSpace secondSpace firstPhysical secondPhysical
  exact classified_shared_byte_cause_of_base_order p profile initial e w first second byte address ordered
    firstEndpoint secondEndpoint ⟨firstOperation,firstHere,firstProxy⟩ ⟨secondOperation,secondHere,secondProxy⟩

#print axioms shared_physical_same_address
#print axioms shared_accesses_common_address
#print axioms shared_byte_cause_of_ordered_accesses
end AmpereTiledMatmul.Verification
