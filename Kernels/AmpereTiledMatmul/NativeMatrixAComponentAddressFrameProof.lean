import Kernels.AmpereTiledMatmul.NativeMatrixSupplierFrameProof
import Kernels.AmpereTiledMatmul.MatrixAComponentAddressProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The unchanged actual ldMatrix protocol selects real enlarged-graph row
suppliers. ISA component coordinates and original warp bounds determine
each emitted half-element address without expected data values. -/
theorem actual_a_component_address (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (s : MachineState) (d : MachineState.LdMatrixData loadAInstruction)
    (pc : s.pc=82) (id : Nat)
    (found : (w.graph e).ldMatrix? id=
      some (⟨(geometry p).threadId thread,s.instruction,0,0⟩,d.record s))
    (matrix : Fin 4) (half : Fin 2) :
    let access:=d.accesses (ldMatrixComponentIndex .four matrix half)
    let element : Fin 8:=⟨2*matrix.val+half.val,by omega⟩
    access.footprint.space=.shared ((geometry p).threadId thread).cta ∧
    access.footprint.base.toNat=warpRank p thread*768+
      2*(16*(mma16816A ((geometry p).threadId thread).lane element).row.val+
        (mma16816A ((geometry p).threadId thread).lane element).column.val) := by
  dsimp only
  let point : ProgramPoint:=⟨(geometry p).threadId thread,s.instruction,0,0⟩
  let selection:=ldMatrixSelection .four false ((geometry p).threadId thread).lane matrix half
  obtain ⟨supplier,sameCTA,sameWarp,sameLane,source⟩:=
    matrix_source_from_actual_supplier p profile initial larger extension pre.innerDivisible e complete w constraints
      id point (d.record s) found false pc matrix half
  have spaces:=congrArg ByteAddress.space source
  have offsets:=congrArg (fun address : ByteAddress=>address.offset.toNat) source
  have warpEqual : warpRank p supplier=warpRank p thread:=
    (thread_id_warp p supplier).symm.trans (sameWarp.trans (thread_id_warp p thread))
  have laneEqual : ((geometry p).threadId supplier).lane=selection.addressLane:=sameLane
  have rowBound:=(lane_shared_offsets ((geometry p).threadId supplier).lane).2.2.2.1
  have columnBound:=selection.column.isLt
  have warpBound:=warp_rank_lt p supplier
  have warpLimit:=pre.fullWarps.2
  have sameLayout:=a_ldmatrix_matches_mma ((geometry p).threadId thread).lane matrix half
  refine ⟨?_,?_⟩
  · change (d.accesses (ldMatrixComponentIndex .four matrix half)).footprint.space=
      (actualSharedARow p supplier).space at spaces
    exact spaces.trans (congrArg MemorySpace.shared sameCTA)
  · change (d.accesses (ldMatrixComponentIndex .four matrix half)).footprint.base.toNat=
      ((actualSharedARow p supplier).offset+BitVec.ofNat 64 (2*selection.column.val)).toNat at offsets
    rw [BitVec.toNat_add] at offsets
    have rowValue : (actualSharedARow p supplier).offset.toNat=
        warpRank p supplier*768+2*aRowOffset ((geometry p).threadId supplier).lane:=by
      change (AddressWidth.b32.truncate ((sharedARow p supplier).setWidth 64)).toNat=_
      rw [shared_pointer_truncate_toNat]
      exact shared_a_row_value p supplier pre.fullWarps.2
    rw [rowValue,BitVec.toNat_ofNat] at offsets
    have smallColumn : (2*selection.column.val)%2^64=2*selection.column.val:=Nat.mod_eq_of_lt (by omega)
    rw [smallColumn,Nat.mod_eq_of_lt (by omega)] at offsets
    rw [laneEqual,warpEqual] at offsets
    change aRowOffset selection.addressLane+selection.column.val=_ at sameLayout
    omega

#print axioms actual_a_component_address
end AmpereTiledMatmul.NativeFrame
