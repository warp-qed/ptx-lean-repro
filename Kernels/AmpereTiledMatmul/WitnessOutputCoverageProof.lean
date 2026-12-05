import Kernels.AmpereTiledMatmul.WitnessOutputByteProof
import Kernels.AmpereTiledMatmul.OutputOwnerCoverageProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem actual_output_cell_write (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (row : Fin p.m.toNat) (column : Fin p.n.toNat) (byte : Fin 4)
    (w : ConsistencyWitness) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (i : Fin 4) (id : Nat),
      (w.graph (observed p profile initial a b pre)).event? id=some
        ⟨.program ⟨(geometry p).threadId thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
          .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,
            none,some (outputAccess p ⟨initial,a,b,pre,thread,active⟩
              (finalAccumulator p ⟨initial,a,b,pre,thread,active⟩) i)⟩⟩ ∧
      (w.graph (observed p profile initial a b pre)).toByteGraph.writes id
        ⟨2,4*(row.val*p.n.toNat+column.val)+byte.val⟩
        (realBytes .f32 (product p a b row column) byte) := by
  obtain ⟨thread,i,active,rowEq,columnEq⟩:=output_owner_exists p initial a b pre row column
  let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  obtain ⟨id,here,written⟩:=actual_output_byte_write p profile c i byte w
  have indexEq : outputElementIndex p thread i=row.val*p.n.toNat+column.val:=by
    dsimp only [outputElementIndex]
    rw [rowEq,columnEq]
  have productRow : outputRow p initial a b pre thread active i=row:=Fin.ext rowEq
  have productColumn : outputColumn p initial a b pre thread active i=column:=Fin.ext columnEq
  have productEq : finalAccumulator p c i=product p a b row column:=by
    change partialProduct p initial a b pre thread active (p.k.toNat/16) i=_
    rw [partial_product_final p initial a b pre thread active i,productRow,productColumn]
  rw [indexEq,productEq] at written
  exact ⟨thread,active,i,id,here,written⟩

#print axioms actual_output_cell_write
end AmpereTiledMatmul.Witness
