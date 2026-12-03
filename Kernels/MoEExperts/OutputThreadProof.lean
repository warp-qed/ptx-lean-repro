import Kernels.MoEExperts.OutputValueProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

private theorem pair_unique (size ab al bb bl : Nat) (ha : al<size) (hb : bl<size)
    (same : ab*size+al=bb*size+bl) : ab=bb ∧ al=bl := by
  have locals : al=bl:=by
    have hm:=congrArg (fun n=>n%size) same
    simpa [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hm
  have products : ab*size=bb*size:=by omega
  exact ⟨Nat.mul_right_cancel (Nat.zero_lt_of_lt ha) products,locals⟩
private theorem coord_eq_of_xyz {dim : Dim3} (a b : Coord3 dim)
    (hx : a.x=b.x) (hy : a.y=b.y) (hz : a.z=b.z) : a=b := by
  cases a;cases b;cases hx;cases hy;cases hz;rfl
private theorem coord_eq_of_xy {dim : Dim3} (z : dim.z=1) (a b : Coord3 dim)
    (hx : a.x=b.x) (hy : a.y=b.y) : a=b := by
  have hz : a.z=b.z:=by
    apply Fin.ext
    have ha : a.z.val<1:=by simpa only [z] using a.z.isLt
    have hb : b.z.val<1:=by simpa only [z] using b.z.isLt
    omega
  exact coord_eq_of_xyz a b hx hy hz

theorem row_col_expert_unique (p : Params) (blockZ : p.block.z=1)
    (a b : ThreadCoord (geometry p)) (expert : a.block.z=b.block.z)
    (hr : row p a=row p b) (hc : col p a=col p b) : a=b := by
  have cols:=pair_unique p.block.x a.block.x.val a.localThread.x.val b.block.x.val b.localThread.x.val
    a.localThread.x.isLt b.localThread.x.isLt hc
  have rows:=pair_unique p.block.y a.block.y.val a.localThread.y.val b.block.y.val b.localThread.y.val
    a.localThread.y.isLt b.localThread.y.isLt hr
  have blocks : a.block=b.block:=coord_eq_of_xyz a.block b.block (Fin.ext cols.1) (Fin.ext rows.1) expert
  have locals : a.localThread=b.localThread:=
    coord_eq_of_xy blockZ a.localThread b.localThread (Fin.ext cols.2) (Fin.ext rows.2)
  cases a;cases b;cases blocks;cases locals;rfl

theorem cell_expert_unique (p : Params) (blockZ : p.block.z=1)
    (a b : ThreadCoord (geometry p)) (expert : a.block.z=b.block.z)
    (ha : col p a<p.arena.h.toNat) (hb : col p b<p.arena.h.toNat)
    (same : row p a*p.arena.h.toNat+col p a=row p b*p.arena.h.toNat+col p b) : a=b := by
  obtain ⟨rows,cols⟩:=pair_unique p.arena.h.toNat (row p a) (col p a) (row p b) (col p b) ha hb same
  exact row_col_expert_unique p blockZ a b expert rows cols

def outputThread (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (expert : Fin 2) (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) : ThreadCoord (geometry p) :=
  ⟨⟨⟨j.val/p.block.x,by
        have positive : 0<p.block.x:=pre.geometry.2.2.2.1
        exact (Nat.div_lt_iff_lt_mul positive).mpr (lt_of_lt_of_le j.isLt pre.columnsCovered)⟩,
      ⟨i.val/p.block.y,by
        have positive : 0<p.block.y:=pre.geometry.2.2.2.2.1
        exact (Nat.div_lt_iff_lt_mul positive).mpr (lt_of_lt_of_le i.isLt pre.rowsCovered)⟩,
      ⟨expert.val,by change expert.val<p.grid.z;rw [pre.expertGrids];exact expert.isLt⟩⟩,
    ⟨⟨j.val%p.block.x,Nat.mod_lt _ pre.geometry.2.2.2.1⟩,
      ⟨i.val%p.block.y,Nat.mod_lt _ pre.geometry.2.2.2.2.1⟩,
      ⟨0,by change 0<p.block.z;rw [pre.expertBlock];decide⟩⟩⟩

theorem output_thread_row (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (expert : Fin 2) (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) :
    row p (outputThread p initial routes inputs weights pre expert i j)=i.val := by
  change (i.val/p.block.y)*p.block.y+i.val%p.block.y=i.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div i.val p.block.y
theorem output_thread_col (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (expert : Fin 2) (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) :
    col p (outputThread p initial routes inputs weights pre expert i j)=j.val := by
  change (j.val/p.block.x)*p.block.x+j.val%p.block.x=j.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div j.val p.block.x
theorem output_thread_expert (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (expert : Fin 2) (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) :
    expertIndex p (outputThread p initial routes inputs weights pre expert i j) pre.expertGrids=expert:=
  Fin.ext rfl

#print axioms row_col_expert_unique
#print axioms cell_expert_unique
#print axioms output_thread_row
#print axioms output_thread_col
#print axioms output_thread_expert
end MoEExperts
