import Kernels.HopperMatmulParam.WitnessInitialOrSharedProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem refill_initial_or_shared
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32) (producer : Bool)
    (state final : MachineState) (data : RefillData p initial thread O counter p.slices producer state final)
    (facts : RefillDataAccessFacts p initial thread O counter producer state final)
    (mapRegisters : ∀ role : Fin 2,state.registers (20+role.val)=
      some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (property : StateInitialOrSharedReads p initial state) :
    StateInitialOrSharedReads p initial final := by
  let dispatched := refillDispatch counter p.slices producer state
  have dispatchReads : StateInitialOrSharedReads p initial dispatched := by
    apply initial_or_shared_of_events_equal p initial state _ _ property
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
    have firstReads : StateInitialOrSharedReads p initial first := by
      rw [firstEq]
      exact expect_initial_or_shared p initial thread (stageIndex counter) dispatched dispatchReads
    have secondReads := transfer_initial_or_shared p initial a b pre thread first second
      (refillTmaSpec 0) ⟨counter.toNat+2,bound⟩ (stageIndex counter) 0 fa firstMap firstReads
    exact transfer_initial_or_shared p initial a b pre thread second final
      (refillTmaSpec 1) ⟨counter.toNat+2,bound⟩ (stageIndex counter) 1 fb secondMap secondReads
  · rcases data with ⟨enabled,first,second,firstEq,da,db⟩ | ⟨disabled,unchanged⟩
    · exact False.elim (active enabled)
    · rw [unchanged]
      exact dispatchReads

theorem iteration_initial_or_shared
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (index : Nat) (counter : BitVec 32)
    (producer : Bool) (entry : MachineState)
    (snapshot : IterationSnapshot p initial profile thread O index counter p.slices producer entry)
    (facts : RefillDataAccessFacts p initial thread O counter producer snapshot.computed.final snapshot.refilled)
    (maps : ∀ role : Fin 2,entry.registers (20+role.val)=
      some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (property : StateInitialOrSharedReads p initial entry) :
    StateInitialOrSharedReads p initial snapshot.final := by
  have computed := compute_initial_or_shared snapshot.computed property
  have computedMaps := fun role=>(snapshot.computed.map_register role).trans (maps role)
  have refilled := refill_initial_or_shared p initial a b pre thread O counter producer
    snapshot.computed.final snapshot.refilled snapshot.refillData facts computedMaps computed
  apply initial_or_shared_of_events_equal p initial snapshot.refilled _ _ refilled
  cases flag : loopFlag counter p.slices <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem copy_annotated_loop_initial_or_shared
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (answers : LoopAnswers) (producer : Bool)
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : CopyAnnotatedLoopTrace p initial profile thread O answers p.slices producer index counter entry count final) :
    StateInitialOrSharedReads p initial entry → StateInitialOrSharedReads p initial final := by
  induction trace with
  | finish snapshot maps single aValues bValues result copies exit =>
    intro property
    exact iteration_initial_or_shared p profile initial a b pre thread O _ _ producer _ snapshot copies maps property
  | advance snapshot maps single aValues bValues result copies again tail ih =>
    intro property
    exact ih (iteration_initial_or_shared p profile initial a b pre thread O _ _ producer _ snapshot copies maps property)

#print axioms refill_initial_or_shared
#print axioms copy_annotated_loop_initial_or_shared
end HopperMatmulParam.Witness
