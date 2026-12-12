import Kernels.AmpereTiledMatmul.NativeMatrixCoverageFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Every byte of every actual data access, with its actual component order,
is covered by the original shared allocation. The graph lookup is for the
same LdMatrixData record, not a reconstructed collective execution. -/
theorem actual_matrix_data_original_coverage (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (divisible : 16∣p.k.toNat) (warps : p.warps≤32)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (s next : MachineState)
    (spec : LdMatrixInstruction) (data : MachineState.LdMatrixData spec)
    (valid : data.Valid s next (geometry p) thread larger (e.execution.oracle thread))
    (format : spec.format=.f16) (isB : Bool) (pc : s.pc=(if isB then 83 else 82)) (id : Nat)
    (found : (w.graph e).ldMatrix? id=some
      (⟨(geometry p).threadId thread,s.instruction,0,0⟩,data.record s)) :
    ∀ index byte,((memory p).layout ((data.accesses index).footprint.byteAt byte)).isSome=true := by
  intro index
  let matrix : Fin spec.count.registers:=⟨index.val/2,by omega⟩
  let half : Fin 2:=⟨index.val%2,by omega⟩
  have sameIndex : ldMatrixComponentIndex spec.count matrix half=index := by
    apply Fin.ext
    dsimp only [ldMatrixComponentIndex,matrix,half]
    omega
  obtain ⟨_,_,_,_,made,_⟩:=MachineState.ldMatrixDataAccess_provenance s (geometry p) thread larger
    (e.execution.oracle thread) spec data.values index (data.accesses index) (valid.accesses index)
  obtain ⟨_,_,_,_,size,_⟩:=MachineState.makeMemoryAccess_sound larger ((geometry p).threadId thread)
    spec.space _ _ _ (data.accesses index) made
  have halfSize : (data.accesses index).footprint.size=2:=by
    simpa only [format,FloatFormat.bytes] using size
  exact graph_matrix_component_original_coverage p profile initial larger extension divisible warps
    e complete w constraints id ⟨(geometry p).threadId thread,s.instruction,0,0⟩ (data.record s)
    found thread rfl isB pc matrix half (data.accesses index) halfSize (by
      change (⟨(data.accesses index).footprint.space,(data.accesses index).footprint.base⟩ : ByteAddress)=
        ⟨(data.accesses (ldMatrixComponentIndex spec.count matrix half)).footprint.space,
          (data.accesses (ldMatrixComponentIndex spec.count matrix half)).footprint.base⟩
      rw [sameIndex])

#print axioms actual_matrix_data_original_coverage
end AmpereTiledMatmul.NativeFrame
