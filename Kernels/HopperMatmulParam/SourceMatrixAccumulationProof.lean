import Kernels.HopperMatmulParam.LoggedLoopProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

noncomputable def matrixSlice (p : Params) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (row : Fin 64) (column : Fin 8) (slice : Nat) : ℝ := by
  classical
  exact if bound : slice < p.slices.toNat then
    realFinSum 16 (fun k=>a row (tileReductionIndex p slice bound k)*
      b (tileReductionIndex p slice bound k) column) else 0

noncomputable def matrixPrefix (p : Params) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (row : Fin 64) (column : Fin 8) : Nat → ℝ
  | 0=>0
  | count+1=>matrixSlice p a b row column count+matrixPrefix p a b row column count

noncomputable def threadMatrixPrefix (p : Params) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (thread : ThreadCoord (geometry p)) (count : Nat) (element : Fin 4) : ℝ :=
  matrixPrefix p a b
    (wgmma64C multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) element).row
    (wgmma64C multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) element).column count

theorem IterationSnapshot.original_matrix_accumulators
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (thread : ThreadCoord (geometry p)) (source : SourceThreadInventory p profile initial e thread)
    (index : Nat) (counter : BitVec 32) (entry : MachineState)
    (snapshot : IterationSnapshot p initial profile thread (e.execution.oracle thread) index counter
      p.slices (producerFlag p thread) entry)
    (pc : entry.pc=24) (running : entry.status=.running)
    (member : (counter,snapshot.ctaClock)∈source.log) (before : counter.toNat < p.slices.toNat)
    (registers : ∀ element,entry.registers (30+element.val)=
      some (.real .f32 (threadMatrixPrefix p a b thread counter.toNat element))) :
    ∀ element,snapshot.final.registers (30+element.val)=
      some (.real .f32 (threadMatrixPrefix p a b thread (counter.toNat+1) element)) := by
  obtain ⟨operation,found⟩:=compute_actual_issue_graph p profile initial e w admitted complete
    thread index counter entry snapshot.computed snapshot.computeRun pc running
  obtain ⟨group,matched,launched⟩:=constraints.wgmma.groups.complete operation _ _ _ found
  have relation:=snapshot.wgmma_cta_clock
  have issueClock : (descriptorPrefix counter snapshot.computed.waited 5).instruction=snapshot.ctaClock-3 := by omega
  have updated:=compute_original_matrix_dot_update p profile initial a b pre e w constraints admitted
    complete producerSnapshot copies thread source counter snapshot.ctaClock member before entry
      snapshot.computed issueClock operation group found matched
        (threadMatrixPrefix p a b thread counter.toNat) registers
  intro element
  have issued : snapshot.computed.issued.registers (30+element.val)=
      some (.real .f32 (snapshot.computed.data.result element)) := by
    rw [snapshot.computed.valid.nextState,←multiply_destination element]
    exact snapshot.computed.data.result_register (descriptorPrefix counter snapshot.computed.waited 5)
      (geometry p) thread snapshot.computed.valid.distinct element
  have frame := (snapshot.final_accumulators element).trans issued.symm
  rw [frame]
  simpa only [threadMatrixPrefix,matrixPrefix,matrixSlice,dite_eq_left before] using updated element

theorem LoggedLoopTrace.original_matrix_accumulators
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (thread : ThreadCoord (geometry p)) (source : SourceThreadInventory p profile initial e thread)
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState} {log : List SourceIteration}
    (trace : LoggedLoopTrace p initial profile thread (e.execution.oracle thread) p.slices
      (producerFlag p thread) index counter entry count final log) :
    entry.pc=24 → entry.status=.running → counter.toNat < p.slices.toNat → log⊆source.log →
    (∀ element,entry.registers (30+element.val)=
      some (.real .f32 (threadMatrixPrefix p a b thread counter.toNat element))) →
    ∀ element,final.registers (30+element.val)=
      some (.real .f32 (threadMatrixPrefix p a b thread p.slices.toNat element)) := by
  induction trace with
  | @finish index counter entry snapshot exit=>
    intro pc running before included registers
    have member:=included (by simp : (counter,snapshot.ctaClock)∈[(counter,snapshot.ctaClock)])
    have updated:=snapshot.original_matrix_accumulators p profile initial a b pre e w constraints
      admitted complete producerSnapshot copies thread source index counter entry pc running member before registers
    have finalCount:=loop_finishes_nat counter p.slices before exit
    simpa only [finalCount] using updated
  | @advance index counter entry snapshot again count final log tail ih=>
    intro pc running before included registers
    have member:=included (List.mem_cons_self)
    have updated:=snapshot.original_matrix_accumulators p profile initial a b pre e w constraints
      admitted complete producerSnapshot copies thread source index counter entry pc running member before registers
    have frame:=loop_backedge_frame counter p.slices snapshot.refilled snapshot.refillPC
    have nextPC : snapshot.final.pc=24 := by
      simpa only [IterationSnapshot.final,again,ite_true] using frame.1
    have nextRunning : snapshot.final.status=.running:=frame.2.1.trans snapshot.refillRunning
    apply ih nextPC nextRunning ((loop_flag_nat counter p.slices).mp again)
      (fun _ member=>included (List.mem_cons_of_mem _ member))
    simpa only [next_counter_nat counter p.slices before] using updated

theorem RawExecutionSnapshot.original_matrix_accumulators
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (thread : ThreadCoord (geometry p)) (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (source : SourceThreadInventory p profile initial e thread) :
    ∀ element,snapshot.loopFinal.registers (30+element.val)=
      some (.real .f32 (threadMatrixPrefix p a b thread p.slices.toNat element)) := by
  have logged:=snapshot.logged_source p profile initial a b pre e w complete thread source
  apply logged.original_matrix_accumulators p profile initial a b pre e w constraints admitted complete
    producerSnapshot copies thread source snapshot.entry.readyPC snapshot.entry.readyRunning
  · have positive:=pre.atLeastTwoSlices
    change 0 < p.slices.toNat
    omega
  · exact List.Subset.refl _
  · intro element
    change snapshot.entry.ready.registers (30+element.val)=some (.real .f32 0)
    exact snapshot.entry.readyAccumulator element

#print axioms IterationSnapshot.original_matrix_accumulators
#print axioms LoggedLoopTrace.original_matrix_accumulators
#print axioms RawExecutionSnapshot.original_matrix_accumulators
end HopperMatmulParam
