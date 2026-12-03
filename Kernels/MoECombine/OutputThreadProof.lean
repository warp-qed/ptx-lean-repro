import Kernels.MoECombine.DispatchProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000

private theorem pair_unique (size ab al bb bl : Nat) (ha : al<size) (hb : bl<size)
    (same : ab*size+al=bb*size+bl) : ab=bb ∧ al=bl := by
  have locals : al=bl:=by
    have hm:=congrArg (fun n=>n%size) same
    simpa [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hm
  have products : ab*size=bb*size:=by omega
  exact ⟨Nat.mul_right_cancel (Nat.zero_lt_of_lt ha) products,locals⟩
private theorem coord_eq_of_xy {dim : Dim3} (z : dim.z=1) (a b : Coord3 dim)
    (hx : a.x=b.x) (hy : a.y=b.y) : a=b := by
  have hz : a.z=b.z:=by
    apply Fin.ext
    have ha : a.z.val<1:=by simpa only [z] using a.z.isLt
    have hb : b.z.val<1:=by simpa only [z] using b.z.isLt
    omega
  cases a;cases b;cases hx;cases hy;cases hz;rfl

theorem row_col_unique (p : Params) (gridZ : p.grid.z=1) (blockZ : p.block.z=1)
    (a b : ThreadCoord (geometry p)) (hr : row p a=row p b) (hc : col p a=col p b) : a=b := by
  have cols:=pair_unique p.block.x a.block.x.val a.localThread.x.val b.block.x.val b.localThread.x.val
    a.localThread.x.isLt b.localThread.x.isLt hc
  have rows:=pair_unique p.block.y a.block.y.val a.localThread.y.val b.block.y.val b.localThread.y.val
    a.localThread.y.isLt b.localThread.y.isLt hr
  have blocks : a.block=b.block:=coord_eq_of_xy gridZ a.block b.block (Fin.ext cols.1) (Fin.ext rows.1)
  have locals : a.localThread=b.localThread:=
    coord_eq_of_xy blockZ a.localThread b.localThread (Fin.ext cols.2) (Fin.ext rows.2)
  cases a;cases b;cases blocks;cases locals;rfl

theorem cell_unique (p : Params) (gridZ : p.grid.z=1) (blockZ : p.block.z=1)
    (a b : ThreadCoord (geometry p)) (ha : col p a<p.arena.h.toNat) (hb : col p b<p.arena.h.toNat)
    (same : row p a*p.arena.h.toNat+col p a=row p b*p.arena.h.toNat+col p b) : a=b := by
  obtain ⟨rows,cols⟩:=pair_unique p.arena.h.toNat (row p a) (col p a) (row p b) (col p b) ha hb same
  exact row_col_unique p gridZ blockZ a b rows cols

def outputThread (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) : ThreadCoord (geometry p) :=
  ⟨⟨⟨j.val/p.block.x,by
        have positive : 0<p.block.x:=pre.geometry.2.2.2.1
        exact (Nat.div_lt_iff_lt_mul positive).mpr (lt_of_lt_of_le j.isLt pre.columnsCovered)⟩,
      ⟨i.val/p.block.y,by
        have positive : 0<p.block.y:=pre.geometry.2.2.2.2.1
        exact (Nat.div_lt_iff_lt_mul positive).mpr (lt_of_lt_of_le i.isLt pre.rowsCovered)⟩,
      ⟨0,by change 0<p.grid.z;rw [pre.gridZ];decide⟩⟩,
    ⟨⟨j.val%p.block.x,Nat.mod_lt _ pre.geometry.2.2.2.1⟩,
      ⟨i.val%p.block.y,Nat.mod_lt _ pre.geometry.2.2.2.2.1⟩,
      ⟨0,by change 0<p.block.z;rw [pre.blockZ];decide⟩⟩⟩

theorem output_thread_row (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) :
    row p (outputThread p initial first second pre i j)=i.val := by
  change (i.val/p.block.y)*p.block.y+i.val%p.block.y=i.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div i.val p.block.y
theorem output_thread_col (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) :
    col p (outputThread p initial first second pre i j)=j.val := by
  change (j.val/p.block.x)*p.block.x+j.val%p.block.x=j.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div j.val p.block.x

#print axioms row_col_unique
#print axioms cell_unique
#print axioms output_thread_row
#print axioms output_thread_col
end MoECombine
