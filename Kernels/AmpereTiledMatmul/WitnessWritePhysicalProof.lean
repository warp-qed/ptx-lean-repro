import Kernels.AmpereTiledMatmul.WitnessCopyCompletionProof
import Kernels.AmpereTiledMatmul.AccessAllocationProof
import Kernels.AmpereTiledMatmul.OutputOwnerUniquenessProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem output_access_physical_byte (p : Params) (c : ActiveInput p) (i : Fin 4)
    (byte : PhysicalByte) (value : SymbolicByte)
    (actual : (outputAccess p c (finalAccumulator p c) i).atPhysical (memory p).layout byte value) :
    ∃ offset : Fin 4,byte=⟨2,4*outputElementIndex p c.thread i+offset.val⟩ ∧
      value=realBytes .f32 (finalAccumulator p c i) offset := by
  exact global_access_physical_bytes p c.thread (outputStoreAddress p c.thread i)
    (outputStorePayload (finalAccumulator p c) i) 4 2
    (fun offset=>4*outputElementIndex p c.thread i+offset.val)
    (outputAccess p c (finalAccumulator p c) i) (output_access_valid p c (finalAccumulator p c) i).1
    (by intro offset;exact output_store_byte_layout p c.initial c.a c.b c.pre c.thread c.active i offset)
    byte value actual

theorem positive_copy_physical_allocation (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (isB : Bool) (event : Event SymbolicByte)
    (access : MemoryAccess SymbolicByte)
    (classified : SharedCopyWriteAt p c.thread isB
      ((if isB then 79 else 78)+15*slice.val) event access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (actual : access.atPhysical (memory p).layout byte value) : 4≤byte.allocation :=
  shared_access_allocation_ge_four p c.thread access classified.2.2.1 byte value actual

/-- Every actual written byte carries its real source event and its
classified access/payload, independently of consistency. -/
theorem graph_positive_written_byte (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph (observed p profile initial a b pre)).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte),
      (w.graph (observed p profile initial a b pre)).event? id=some event ∧
      PositiveWriteAt p ⟨initial,a,b,pre,thread,active⟩ event access ∧
      access.atPhysical (memory p).layout byte value := by
  obtain ⟨operation,found,access,written,physical⟩:=written
  obtain ⟨thread,active,event,here,classified⟩:=
    graph_positive_write p profile initial a b pre w.rf w.co w.sc id operation access found written
  exact ⟨thread,active,event,access,here,classified,physical⟩

theorem output_same_byte_owner (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false)
    (secondActive : tileInactive p second p.m p.n=false)
    (i j : Fin 4) (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstPhysical : (outputAccess p ⟨initial,a,b,pre,first,firstActive⟩
      (finalAccumulator p ⟨initial,a,b,pre,first,firstActive⟩) i).atPhysical (memory p).layout byte firstValue)
    (secondPhysical : (outputAccess p ⟨initial,a,b,pre,second,secondActive⟩
      (finalAccumulator p ⟨initial,a,b,pre,second,secondActive⟩) j).atPhysical (memory p).layout byte secondValue) :
    first=second ∧ i=j := by
  obtain ⟨left,leftByte,_⟩:=output_access_physical_byte p ⟨initial,a,b,pre,first,firstActive⟩
    i byte firstValue firstPhysical
  obtain ⟨right,rightByte,_⟩:=output_access_physical_byte p ⟨initial,a,b,pre,second,secondActive⟩
    j byte secondValue secondPhysical
  have sameOffset:=congrArg PhysicalByte.offset (leftByte.symm.trans rightByte)
  have leftBound:=left.isLt
  have rightBound:=right.isLt
  have same : outputElementIndex p first i=outputElementIndex p second j:=by
    dsimp only at sameOffset
    omega
  exact output_element_owner_unique p initial a b pre first second firstActive secondActive i j same

#print axioms output_access_physical_byte
#print axioms graph_positive_written_byte
#print axioms output_same_byte_owner
end AmpereTiledMatmul.Witness
