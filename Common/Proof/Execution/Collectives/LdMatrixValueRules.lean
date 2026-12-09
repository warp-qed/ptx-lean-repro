import Common.Proof.Execution.Collectives.LdMatrixDataRules

namespace PTX.Model.MachineState
set_option maxRecDepth 8192

/-- Recover the exact real-byte encoding emitted by the successful common
ldmatrix constructor. This is independent of any matrix specification. -/
theorem LdMatrixData.component_payload
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : LdMatrixInstruction)
    (d : LdMatrixData spec) (valid : d.Valid s next geometry thread environment oracle)
    (matrix : Fin spec.count.registers) (half : Fin 2) :
    let access:=d.accesses (ldMatrixComponentIndex spec.count matrix half)
    ∃ size : access.footprint.size=spec.format.bytes,
      ∀ i : Fin access.footprint.size,access.payload i=realBytes spec.format (d.values matrix half) (i.cast size) := by
  dsimp only
  let component:=ldMatrixComponentIndex spec.count matrix half
  have matrixEq : (⟨component.val/2,by have bound:=component.isLt;omega⟩ : Fin spec.count.registers)=matrix:=by
    apply Fin.ext
    dsimp only [component,ldMatrixComponentIndex]
    have halfBound:=half.isLt
    omega
  have halfEq : (⟨component.val%2,by omega⟩ : Fin 2)=half:=by
    apply Fin.ext
    dsimp only [component,ldMatrixComponentIndex]
    have halfBound:=half.isLt
    omega
  obtain ⟨_,_,_,_,constructed,_⟩:=ldMatrixDataAccess_provenance s geometry thread environment oracle
    spec d.values component (d.accesses component) (valid.accesses component)
  obtain ⟨_,_,_,_,size,payload,_⟩:=makeMemoryAccess_sound _ _ _ _ _ _ _ constructed
  rw [matrixEq,halfEq] at payload
  exact ⟨size,fun i=>MemoryAccess.payload_apply_of_heq (d.accesses component) _ size payload i⟩

#print axioms LdMatrixData.component_payload
end PTX.Model.MachineState
