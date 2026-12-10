import Kernels.MoECombine.OutputThreadProof

namespace MoECombine.HistoryTrace
open PTX.Model
set_option autoImplicit false

/-- Only original static geometry/coverage fields,for constructing an
actual producer thread. This record is proof-side and is not a Kernel Pre
or an admission rule;no mathematical input values are present. -/
structure CoverageFacts (p : Params) : Prop where
  geometry : (geometry p).structuralValidity
  rowsCovered : p.arena.n.toNat≤p.grid.y*p.block.y
  columnsCovered : p.arena.h.toNat≤p.grid.x*p.block.x
  gridZ : p.grid.z=1
  blockZ : p.block.z=1

def outputThread (p : Params) (facts : CoverageFacts p)
    (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) : ThreadCoord (geometry p) :=
  ⟨⟨⟨j.val/p.block.x,by
        have positive : 0<p.block.x:=facts.geometry.2.2.2.1
        exact (Nat.div_lt_iff_lt_mul positive).mpr (lt_of_lt_of_le j.isLt facts.columnsCovered)⟩,
      ⟨i.val/p.block.y,by
        have positive : 0<p.block.y:=facts.geometry.2.2.2.2.1
        exact (Nat.div_lt_iff_lt_mul positive).mpr (lt_of_lt_of_le i.isLt facts.rowsCovered)⟩,
      ⟨0,by change 0<p.grid.z;rw [facts.gridZ];decide⟩⟩,
    ⟨⟨j.val%p.block.x,Nat.mod_lt _ facts.geometry.2.2.2.1⟩,
      ⟨i.val%p.block.y,Nat.mod_lt _ facts.geometry.2.2.2.2.1⟩,
      ⟨0,by change 0<p.block.z;rw [facts.blockZ];decide⟩⟩⟩

theorem output_thread_row (p : Params) (facts : CoverageFacts p)
    (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) :
    row p (outputThread p facts i j)=i.val := by
  change (i.val/p.block.y)*p.block.y+i.val%p.block.y=i.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div i.val p.block.y
theorem output_thread_col (p : Params) (facts : CoverageFacts p)
    (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) :
    col p (outputThread p facts i j)=j.val := by
  change (j.val/p.block.x)*p.block.x+j.val%p.block.x=j.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div j.val p.block.x

#print axioms output_thread_row
#print axioms output_thread_col
end MoECombine.HistoryTrace
