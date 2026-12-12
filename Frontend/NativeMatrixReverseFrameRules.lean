import Frontend.NativeMatrixFrameRules
import Frontend.NativeReverseAccessFrameRules

namespace PTX.Model.Source

/-- Preserve an actual successful enlarged scalar source check backwards
once the common matching protocol has supplied original-footprint coverage. -/
theorem NativeMemoryExtends.ldMatrixDataAccess_reverse {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (state : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (oracle : Oracle)
    (spec : LdMatrixInstruction) (values : Fin spec.count.registers → Fin 2 → ℝ)
    (index : Fin (2*spec.count.registers)) (access : MemoryAccess SymbolicByte)
    (success : MachineState.ldMatrixDataAccess state geometry thread after oracle spec values index=.ok access)
    (allocated : ∀ i,(before.layout (access.footprint.byteAt i)).isSome=true) :
    MachineState.ldMatrixDataAccess state geometry thread before oracle spec values index=.ok access := by
  obtain ⟨baseValue,base,answer,pointer,made,owner⟩ :=
    MachineState.ldMatrixDataAccess_provenance state geometry thread after oracle spec values index access success
  have original := extension.memoryAccess_reverse (geometry.threadId thread) spec.space _ _ _ access made allocated
  simp only [MachineState.ldMatrixDataAccess,answer,pointer,bind,Except.bind,original,owner,
    bne_self_eq_false,Bool.false_eq_true,ite_false,pure,Except.pure]

/-- Keep the SAME actual operand/answer/access record and ENTIRE next state.
Header allocation and scalar footprints remain explicit proof obligations;
no sm_75 obligation or arbitrary newly allocated Oracle address is omitted. -/
theorem NativeMemoryExtends.evalLdMatrix_reverse_of_data {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (state next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (oracle : Oracle)
    (spec : LdMatrixInstruction) (data : MachineState.LdMatrixData spec)
    (valid : data.Valid state next geometry thread after oracle)
    (header : MachineState.checkLdMatrixAllLaneAddress state geometry thread before spec=.ok ())
    (allocated : ∀ index byte,(before.layout ((data.accesses index).footprint.byteAt byte)).isSome=true) :
    state.evalLdMatrix geometry thread before oracle spec=.ok next := by
  apply MachineState.evalLdMatrix_of_data state next geometry thread before oracle spec data
  refine ⟨valid.format,valid.space,valid.destinations,valid.rawPointer,?_,valid.providedRow,
    valid.queryOrder,valid.values,?_,valid.nextState,header⟩
  · simpa only [extension.addressing] using valid.addressResolved
  · intro index
    exact extension.ldMatrixDataAccess_reverse state geometry thread oracle spec data.values index
      (data.accesses index) (valid.accesses index) (allocated index)

#print axioms NativeMemoryExtends.ldMatrixDataAccess_reverse
#print axioms NativeMemoryExtends.evalLdMatrix_reverse_of_data
end PTX.Model.Source
