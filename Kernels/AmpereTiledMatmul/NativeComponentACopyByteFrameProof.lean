import Kernels.AmpereTiledMatmul.NativeMatrixAComponentAddressFrameProof
import Kernels.AmpereTiledMatmul.ComponentACopyByteProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Every actual ldMatrix component byte is identified with the real
producer copy byte using checked source coordinates and complete footprints. -/
theorem actual_a_component_copy_byte (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (s : MachineState) (d : MachineState.LdMatrixData loadAInstruction)
    (pc : s.pc=82) (id : Nat)
    (found : (w.graph e).ldMatrix? id=
      some (⟨(geometry p).threadId thread,s.instruction,0,0⟩,d.record s))
    (matrix : Fin 4) (half : Fin 2)
    (size : (d.accesses (ldMatrixComponentIndex .four matrix half)).footprint.size=2)
    (instruction : Nat) (event : Event SymbolicByte) (write : MemoryAccess SymbolicByte)
    (classified : SharedCopyWriteAt p
      (warpPeer p thread (aComponentProducer ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩))
      false instruction event write) :
    ∀ i : Fin (d.accesses (ldMatrixComponentIndex .four matrix half)).footprint.size,
      ∃ j : Fin write.footprint.size,
        j.val=(aComponentCopyByte ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩ (i.cast size)).val ∧
        (d.accesses (ldMatrixComponentIndex .four matrix half)).footprint.byteAt i=
          write.footprint.byteAt j := by
  intro i
  let element : Fin 8:=⟨2*matrix.val+half.val,by omega⟩
  let lane:=((geometry p).threadId thread).lane
  let producer:=warpPeer p thread (aComponentProducer lane element)
  let selected:=aComponentCopyByte lane element (i.cast size)
  have writeSize : write.footprint.size=16:=classified.2.2.2.1
  let j : Fin write.footprint.size:=selected.cast writeSize.symm
  refine ⟨j,rfl,?_⟩
  have readAddress:=actual_a_component_address p profile initial a b pre larger extension e complete w constraints
    thread s d pc id found matrix half
  have spaces : (d.accesses (ldMatrixComponentIndex .four matrix half)).footprint.space=write.footprint.space:=by
    exact readAddress.1.trans ((congrArg MemorySpace.shared (warp_peer_cta p thread _)).symm.trans classified.2.2.1.symm)
  have writeBase : write.footprint.base.toNat=(sharedACopy p producer).toNat:=by
    rw [classified.2.2.2.2,shared_pointer_truncate_toNat]
    rfl
  have cover:=a_component_copy_cover p thread pre.fullWarps.2 element (i.cast size)
  have offsets : ((d.accesses (ldMatrixComponentIndex .four matrix half)).footprint.byteAt i).offset=
      (write.footprint.byteAt j).offset:=by
    apply BitVec.eq_of_toNat_eq
    rw [Footprint.at_toNat,Footprint.at_toNat,readAddress.2,writeBase]
    change warpRank p thread*768+2*aComponentLinear lane element+i.val=(sharedACopy p producer).toNat+selected.val
    exact cover.symm
  have spaceAt : ((d.accesses (ldMatrixComponentIndex .four matrix half)).footprint.byteAt i).space=
      (write.footprint.byteAt j).space:=spaces
  cases hread : (d.accesses (ldMatrixComponentIndex .four matrix half)).footprint.byteAt i with
  | mk readSpace readOffset=>
    cases hwrite : write.footprint.byteAt j with
    | mk writeSpace writeOffset=>
      simp only [hread,hwrite] at spaceAt offsets
      cases spaceAt;cases offsets;rfl

#print axioms actual_a_component_copy_byte
end AmpereTiledMatmul.NativeFrame
