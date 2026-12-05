import Kernels.AmpereTiledMatmul.WitnessOutputUniqueProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every byte in the original C specification is written by an actual
original store with its original product encoding. -/
theorem actual_all_C_bytes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (offset : Fin (4*(p.m.toNat*p.n.toNat))) (w : ConsistencyWitness) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (i : Fin 4) (id : Nat),
      (w.graph (observed p profile initial a b pre)).event? id=some
        ⟨.program ⟨(geometry p).threadId thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
          .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,
            none,some (outputAccess p ⟨initial,a,b,pre,thread,active⟩
              (finalAccumulator p ⟨initial,a,b,pre,thread,active⟩) i)⟩⟩ ∧
      (w.graph (observed p profile initial a b pre)).toByteGraph.writes id ⟨2,offset.val⟩
        (matrixByte .f32 false p.m.toNat p.n.toNat (product p a b) offset) := by
  let cell:=offset.val/4
  have cellBound : cell<p.m.toNat*p.n.toNat:=by
    have bound:=offset.isLt
    dsimp only [cell]
    omega
  have positive : 0<p.n.toNat:=by
    by_contra notPositive
    have zero : p.n.toNat=0:=by omega
    simp [zero] at cellBound
  let row : Fin p.m.toNat:=⟨cell/p.n.toNat,(Nat.div_lt_iff_lt_mul positive).mpr cellBound⟩
  let column : Fin p.n.toNat:=⟨cell%p.n.toNat,Nat.mod_lt _ positive⟩
  let byte : Fin 4:=⟨offset.val%4,Nat.mod_lt _ (by decide)⟩
  have split : 4*(row.val*p.n.toNat+column.val)+byte.val=offset.val:=by
    have division:=Nat.mod_add_div cell p.n.toNat
    rw [Nat.mul_comm p.n.toNat (cell/p.n.toNat)] at division
    have byteDivision:=Nat.mod_add_div offset.val 4
    change offset.val%4+4*cell=offset.val at byteDivision
    dsimp only [row,column,byte]
    omega
  have valueEq : matrixByte .f32 false p.m.toNat p.n.toNat (product p a b) offset=
      realBytes .f32 (product p a b row column) byte:=rfl
  obtain ⟨thread,active,i,id,here,written⟩:=
    actual_output_cell_write p profile initial a b pre row column byte w
  rw [split,← valueEq] at written
  exact ⟨thread,active,i,id,here,written⟩

#print axioms actual_all_C_bytes
end AmpereTiledMatmul.Witness
