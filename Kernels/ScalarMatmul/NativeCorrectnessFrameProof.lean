import Kernels.ScalarMatmul.NativeOutputCorrectnessFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) : Post p a b e.observe := by
  intro i
  let cell:=i.val/4
  have hcell : cell<p.m.toNat*p.n.toNat := by have hi:=i.isLt;dsimp [cell];omega
  have hn : 0<p.n.toNat := by
    by_contra hz
    have hz : p.n.toNat=0 := by omega
    simp [hz] at hcell
  let r : Fin p.m.toNat:=⟨cell/p.n.toNat,(Nat.div_lt_iff_lt_mul hn).mpr hcell⟩
  let c : Fin p.n.toNat:=⟨cell%p.n.toNat,Nat.mod_lt _ hn⟩
  let j : Fin 4:=⟨i.val%4,by omega⟩
  have hrp : 0<p.blockRows:=pre.geometry.2.2.2.2.1
  have hcp : 0<p.blockCols:=pre.geometry.2.2.2.1
  let thread:=outputThread p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hrow : row p thread=r.val:=output_thread_row p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hcol : col p thread=c.val:=output_thread_col p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hr : row p thread<p.m.toNat:=by rw [hrow];exact r.isLt
  have hc : col p thread<p.n.toNat:=by rw [hcol];exact c.isLt
  have hindex : (outputCell p thread hr hc).val=cell := by
    change row p thread*p.n.toNat+col p thread=cell
    rw [hrow,hcol]
    dsimp [r,c]
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div cell p.n.toNat
  have hbyte : 4*cell+j.val=i.val := by dsimp [cell,j];omega
  have hvalue:=consistent_output_bytes p profile initial a b pre larger extension e consistent complete thread hr hc j
  have hrfin : (⟨row p thread,hr⟩ : Fin p.m.toNat)=r := Fin.ext hrow
  have hcfin : (⟨col p thread,hc⟩ : Fin p.n.toNat)=c := Fin.ext hcol
  change e.observe ⟨2,i.val⟩=realBytes .f32 (product p a b r c) j
  simpa only [hindex,hbyte,outputProduct,hrfin,hcfin] using hvalue


#print axioms universal_correctness

end
end ScalarMatmul.NativeFrame
