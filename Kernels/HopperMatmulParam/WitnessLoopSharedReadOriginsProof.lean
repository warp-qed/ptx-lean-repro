import Kernels.HopperMatmulParam.WitnessSharedReadOriginsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section
variable {g : ExecutionGraph SymbolicByte}
theorem refill_shared_read_origins
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32) (producer : Bool)
    (state final : MachineState) (data : RefillData p initial thread O counter p.slices producer state final)
    (facts : RefillDataAccessFacts p initial thread O counter producer state final)
    (mapRegisters : ∀ role : Fin 2,state.registers (20+role.val)=
      some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (property : StateSharedReadOrigins p initial g state) :
    StateSharedReadOrigins p initial g final := by
  let dispatched := refillDispatch counter p.slices producer state
  have dispatchReads : StateSharedReadOrigins p initial g dispatched := by
    apply shared_read_origins_of_events_equal p initial state _ _ property
    cases flag : refillFlag counter p.slices <;> cases producer <;>
      simp [dispatched,refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
        refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]
  by_cases active : (refillFlag counter p.slices && producer)=true
  · obtain ⟨bound,first,second,firstEq,da,db,fa,fb⟩ := facts active
    have dispatchMaps (role : Fin 2) : dispatched.registers (20+role.val)=
        some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))) := by
      have small := role.isLt
      exact (refill_dispatch_register_frame counter p.slices producer state (20+role.val)
        (show (20+role.val:Nat)≠2 by omega) (show (20+role.val:Nat)≠9 by omega)
        (show (20+role.val:Nat)≠10 by omega)).trans (mapRegisters role)
    have firstRegisters : first.registers=dispatched.registers := by
      rw [firstEq]
      exact (expect_frame p thread (stageIndex counter) dispatched).2.2.1
    have firstMap : first.memoryPointer (geometry p) thread (refillTmaSpec 0).tensorMap=
        .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*(0:Fin 2).val)) := by
      have register := (congrFun firstRegisters 20).trans (dispatchMaps 0)
      simp [refillTmaSpec,MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,
        register,bind,pure,Except.bind,Except.pure]
    have secondMap : second.memoryPointer (geometry p) thread (refillTmaSpec 1).tensorMap=
        .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*(1:Fin 2).val)) := by
      have register := (congrFun da.registers 21).trans
        ((congrFun firstRegisters 21).trans (dispatchMaps 1))
      simp [refillTmaSpec,MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,
        register,bind,pure,Except.bind,Except.pure]
    have firstReads : StateSharedReadOrigins p initial g first := by
      rw [firstEq]
      exact expect_shared_read_origins p initial thread (stageIndex counter) dispatched dispatchReads
    have secondReads := transfer_shared_read_origins p initial a b pre thread first second
      (refillTmaSpec 0) ⟨counter.toNat+2,bound⟩ (stageIndex counter) 0 fa firstMap firstReads
    exact transfer_shared_read_origins p initial a b pre thread second final
      (refillTmaSpec 1) ⟨counter.toNat+2,bound⟩ (stageIndex counter) 1 fb secondMap secondReads
  · rcases data with ⟨enabled,first,second,firstEq,da,db⟩ | ⟨disabled,unchanged⟩
    · exact False.elim (active enabled)
    · rw [unchanged]
      exact dispatchReads


end

theorem iteration_shared_read_origins
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (index : Nat) (counter : BitVec 32)
    (producer : Bool) (entry : MachineState)
    (snapshot : IterationSnapshot p initial profile thread (e.execution.oracle thread) index counter p.slices producer entry)
    (pc : entry.pc=24) (running : entry.status=.running)
    (facts : RefillDataAccessFacts p initial thread (e.execution.oracle thread) counter producer snapshot.computed.final snapshot.refilled)
    (maps : ∀ role : Fin 2,entry.registers (20+role.val)=
      some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (property : StateSharedReadOrigins p initial (w.graph e) entry) :
    StateSharedReadOrigins p initial (w.graph e) snapshot.final := by
  obtain ⟨id,here⟩ := compute_actual_issue_graph p profile initial e w admitted complete thread
    index counter entry snapshot.computed snapshot.computeRun pc running
  have computed := compute_shared_read_origins snapshot.computed id here property
  have computedMaps := fun role=>(snapshot.computed.map_register role).trans (maps role)
  have refilled := refill_shared_read_origins p initial a b pre thread (e.execution.oracle thread)
    counter producer snapshot.computed.final snapshot.refilled snapshot.refillData facts computedMaps computed
  apply shared_read_origins_of_events_equal p initial snapshot.refilled _ _ refilled
  cases flag : loopFlag counter p.slices <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem copy_annotated_loop_shared_read_origins
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (answers : LoopAnswers) (producer : Bool)
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : CopyAnnotatedLoopTrace p initial profile thread (e.execution.oracle thread)
      answers p.slices producer index counter entry count final) :
    entry.pc=24 → entry.status=.running →
    StateSharedReadOrigins p initial (w.graph e) entry →
      StateSharedReadOrigins p initial (w.graph e) final := by
  induction trace with
  | finish snapshot maps single aValues bValues result copies exit =>
    intro pc running property
    exact iteration_shared_read_origins p profile initial a b pre e w admitted complete thread
      _ _ producer _ snapshot pc running copies maps property
  | @advance index counter entry snapshot maps single aValues bValues result copies again count final tail ih =>
    intro pc running property
    have frame := loop_backedge_frame counter p.slices snapshot.refilled snapshot.refillPC
    have nextPC : snapshot.final.pc=24 := by
      simpa only [IterationSnapshot.final,again,↓reduceIte] using frame.1
    have nextRunning : snapshot.final.status=.running := frame.2.1.trans snapshot.refillRunning
    exact ih nextPC nextRunning (iteration_shared_read_origins p profile initial a b pre e w admitted complete
      thread _ _ producer _ snapshot pc running copies maps property)

#print axioms copy_annotated_loop_shared_read_origins
end HopperMatmulParam.Witness
