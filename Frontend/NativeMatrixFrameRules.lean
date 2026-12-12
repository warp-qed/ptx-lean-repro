import Frontend.NativeExecutionFrameRules
import Common.Proof.Execution.Collectives.LdMatrixDataRules

namespace PTX.Model.Source

/-- Transport each ACTUAL successful scalar source access. Oracle answers,
selection,format and payload are retained rather than replaced by expected
matrix elements. Needed for Ampere's allocation-extension run proof. -/
theorem NativeMemoryExtends.ldMatrixDataAccess {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (state : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (oracle : Oracle)
    (spec : LdMatrixInstruction) (values : Fin spec.count.registers → Fin 2 → ℝ)
    (index : Fin (2*spec.count.registers)) (access : MemoryAccess SymbolicByte)
    (success : MachineState.ldMatrixDataAccess state geometry thread before oracle spec values index=.ok access) :
    MachineState.ldMatrixDataAccess state geometry thread after oracle spec values index=.ok access := by
  obtain ⟨baseValue,base,answer,pointer,made,owner⟩ :=
    MachineState.ldMatrixDataAccess_provenance state geometry thread before oracle spec values index access success
  have enlarged := extension.memoryAccess (geometry.threadId thread) spec.space _ _ _ access made
  simp only [MachineState.ldMatrixDataAccess,answer,pointer,bind,Except.bind,enlarged,owner,
    bne_self_eq_false,Bool.false_eq_true,ite_false,pure,Except.pure]

/-- All original target checks,source accesses,read order,register values
and the ENTIRE next state survive. No modern-target assumption drops the
sm_75 all-lane address obligation. The converse is not asserted. -/
theorem NativeMemoryExtends.evalLdMatrix {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (state next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (oracle : Oracle)
    (spec : LdMatrixInstruction)
    (success : state.evalLdMatrix geometry thread before oracle spec=.ok next) :
    state.evalLdMatrix geometry thread after oracle spec=.ok next := by
  obtain ⟨data,valid⟩ := MachineState.evalLdMatrix_data_provenance state next geometry thread before oracle spec success
  have checked : MachineState.checkLdMatrixAllLaneAddress state geometry thread after spec=.ok () := by
    by_cases allLanes : spec.checkAllLaneAddresses=true
    · obtain ⟨raw,address,pointer,resolved,owner,allocated⟩ :=
        MachineState.evalLdMatrix_all_lane_address_provenance state next geometry thread before oracle spec allLanes success
      obtain ⟨physical,mapped⟩ := Option.isSome_iff_exists.mp allocated
      have enlarged := extension.layout address physical mapped
      simp [MachineState.checkLdMatrixAllLaneAddress,allLanes,pointer,extension.addressing,
        resolved,owner,enlarged,bind,Except.bind,pure,Except.pure]
    · simp [MachineState.checkLdMatrixAllLaneAddress,allLanes,pure,Except.pure]
  apply MachineState.evalLdMatrix_of_data state next geometry thread after oracle spec data
  refine ⟨valid.format,valid.space,valid.destinations,valid.rawPointer,?_,valid.providedRow,
    valid.queryOrder,valid.values,?_,valid.nextState,checked⟩
  · simpa only [extension.addressing] using valid.addressResolved
  · intro index
    exact extension.ldMatrixDataAccess state geometry thread oracle spec data.values index (data.accesses index)
      (valid.accesses index)

#print axioms NativeMemoryExtends.ldMatrixDataAccess
#print axioms NativeMemoryExtends.evalLdMatrix
end PTX.Model.Source
