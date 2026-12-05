
import Kernels.FlashAttention.OuterHistoryProof
namespace FlashAttention.Outer
open PTX.Model

theorem dimension_stride_closed (dimension : BitVec 32) :
    dimension.setWidth 64*4=BitVec.ofNat 64 (4*dimension.toNat) := by
  have cast : dimension.setWidth 64=BitVec.ofNat 64 dimension.toNat:=by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [cast]
  change BitVec.ofNat 64 dimension.toNat*BitVec.ofNat 64 4=_
  rw [←BitVec.ofNat_mul]
  congr 1
  omega

theorem q_row_pointer_closed (p : Params) (thread : ThreadCoord (geometry p))
    (nowrap : p.gridRows*p.blockRows≤2^32) :
    p.q+rowElements p thread*4=elementAddress p .q (row p thread*p.d.toNat) := by
  rw [row_elements_closed p thread nowrap]
  change p.q+BitVec.ofNat 64 (row p thread*p.d.toNat)*BitVec.ofNat 64 4=_
  rw [←BitVec.ofNat_mul]
  simp [elementAddress,Params.pointer,Nat.mul_comm]

/-- The actual parameter/coordinate/dispatch/initialization prefix supplies
the complete loop invariant, including real scale and all matrix pointers. -/
theorem consistent_initial_loop_entry (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat),
      let start:=runState (initial:=initial) p profile thread (e.execution.oracle thread) 35
      start.pc=35 ∧ start.status=.running ∧
      LoopRegisters p alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ 0 start := by
  let start:=runState (initial:=initial) p profile thread (e.execution.oracle thread) 8
  have hkey:=active_keys_nonzero p initial q k v alpha pre thread hrow hcol
  have hr:=active_row_lt p thread pre.rowNoWrap hrow
  have hc:=active_col_lt p thread pre.colNoWrap hcol
  refine ⟨hr,hc,?_⟩
  dsimp only
  obtain ⟨hp,hs,_⟩:=complete_parameter_prefix (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 8 (by omega)
  have hstate:=consistent_initial_prefix p profile initial q k v alpha pre e consistent complete thread hrow hcol 13 (by omega)
  change runState (initial:=initial) p profile thread (e.execution.oracle thread) 35=initialPrefix p thread start 13 at hstate
  have initFrame:=initial_prefix_frame p thread start 13 (by omega)
  have coordinates:=coordinate_prefix_frame p thread start 8 (by omega)
  have initPC : (initialPrefix p thread start 13).pc=35 := by
    rw [initFrame.1]
    simp only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance]
    rw [coordinates.1,hp]
  have initStatus : (initialPrefix p thread start 13).status=.running := by
    rw [initFrame.2.1]
    simpa only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance] using coordinates.2.1.trans hs
  rw [hstate]
  refine ⟨initPC,initStatus,?_⟩
  have indices:=initial_loop_registers p thread start hrow hcol hkey
  constructor
  · exact (initial_keeps_parameter_registers p thread start 5 hrow hcol hkey).trans
      (consistent_parameter_registers p profile initial q k v alpha pre e consistent complete thread 5)
  · exact (initial_keeps_parameter_registers p thread start 6 hrow hcol hkey).trans
      (consistent_parameter_registers p profile initial q k v alpha pre e consistent complete thread 6)
  · exact indices.1
  · simpa only [q_row_pointer_closed p thread pre.rowNoWrap] using indices.2.1
  · simpa [elementAddress,Params.pointer] using indices.2.2.1
  · simpa only [elementAddress,Params.pointer,Nat.zero_mul,Nat.zero_add,
      column_bytes_closed p thread pre.colNoWrap] using indices.2.2.2.1
  · simpa only [dimension_stride_closed] using indices.2.2.2.2.1
  · exact indices.2.2.2.2.2.1.trans (congrArg (fun pointer=>some (Scalar.bits 64 pointer))
      (expected_output_closed p thread pre.rowNoWrap pre.colNoWrap))
  · exact (initial_keeps_parameter_registers p thread start 7 hrow hcol hkey).trans
      (consistent_parameter_registers p profile initial q k v alpha pre e consistent complete thread 7)

/-- The entire actual active-thread prefix, from launch through all N keys,
reaches the final division with the correct real softmax ratio. -/
theorem consistent_active_to_division (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) (finish : MachineState)
      (maximum : ℝ),
      runState (initial:=initial) p profile thread (e.execution.oracle thread) (loopTime p p.n.toNat+2)=finish ∧
      finish.pc=71 ∧ finish.status=.running ∧
      finish.registers 25=some (.real .f32
        (FlashAttention.normalizer (scoresFor p q k alpha ⟨row p thread,hr⟩) p.n.toNat maximum)) ∧
      finish.registers 26=some (.real .f32
        (FlashAttention.numerator (scoresFor p q k alpha ⟨row p thread,hr⟩)
          (valuesFor p v ⟨col p thread,hc⟩) p.n.toNat maximum)) ∧
      finish.registers 21=some (.bits 64
        (elementAddress p .o (row p thread*p.d.toNat+col p thread))) := by
  obtain ⟨hr,hc,startPC,startRunning,startRegisters⟩:=
    consistent_initial_loop_entry p profile initial q k v alpha pre e consistent complete thread hrow hcol
  have hkey:=active_keys_nonzero p initial q k v alpha pre thread hrow hcol
  have hne : p.n≠0:=by simpa [keyZero,integerCompare] using hkey
  have positive : 0<p.n.toNat := by
    by_contra hn
    have hz : p.n=0:=by apply BitVec.eq_of_toNat_eq;change p.n.toNat=0;omega
    exact hne hz
  obtain ⟨finish,runFinish,finishPC,finishRunning,invariant,output⟩:=
    consistent_outer_to_division p profile initial q k v alpha pre e consistent complete w constraints
      thread _ ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ rfl startPC startRunning startRegisters positive
  obtain ⟨maximum,hm,hl,ho⟩:=invariant
  exact ⟨hr,hc,finish,maximum,runFinish,finishPC,finishRunning,hl,ho,output⟩

#print axioms dimension_stride_closed
#print axioms q_row_pointer_closed
#print axioms consistent_initial_loop_entry
#print axioms consistent_active_to_division
end FlashAttention.Outer
