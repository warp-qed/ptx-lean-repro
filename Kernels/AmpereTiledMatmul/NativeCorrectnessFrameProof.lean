import Kernels.AmpereTiledMatmul.NativeOutputCellByteFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Original Ampere Pre/Post for every actual complete execution in an
arbitrary compatible allocation extension satisfying unified Consistent.
The full enlarged Observer domain is retained. No old consistency, expected
Oracle or stronger Pre is assumed; joint existence remains a separate goal. -/
theorem original_pre_correct (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete) : Post p a b e.observe := by
  obtain ⟨w,constraints⟩:=consistent.witness
  intro i
  have bound:=i.isLt
  have cellBound : i.val/4<p.m.toNat*p.n.toNat:=by omega
  have columnsPositive : 0<p.n.toNat:=by
    by_contra absent
    have zero : p.n.toNat=0:=by omega
    have zeroProduct : p.m.toNat*p.n.toNat=0:=by rw [zero,Nat.mul_zero]
    omega
  let row : Fin p.m.toNat:=
    ⟨(i.val/4)/p.n.toNat,(Nat.div_lt_iff_lt_mul columnsPositive).mpr cellBound⟩
  let column : Fin p.n.toNat:=⟨(i.val/4)%p.n.toNat,Nat.mod_lt _ columnsPositive⟩
  let byte : Fin 4:=⟨i.val%4,Nat.mod_lt _ (by decide)⟩
  have cellEq : row.val*p.n.toNat+column.val=i.val/4:=by
    dsimp only [row,column]
    rw [Nat.mul_comm]
    have division:=Nat.mod_add_div (i.val/4) p.n.toNat
    omega
  have offsetEq : 4*(row.val*p.n.toNat+column.val)+byte.val=i.val:=by
    rw [cellEq]
    dsimp only [byte]
    omega
  change e.observe ⟨2,i.val⟩=realBytes .f32 (product p a b row column) byte
  have observed:=consistent_output_cell_observed_byte p profile initial a b pre larger extension e complete w constraints row column byte
  simpa only [offsetEq] using observed

#print axioms original_pre_correct
end AmpereTiledMatmul.NativeFrame
