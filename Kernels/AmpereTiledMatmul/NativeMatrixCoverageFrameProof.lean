import Kernels.AmpereTiledMatmul.NativeMatrixSupplierFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The unified collective protocol forces each real half-element read back
into the original shared allocation, even if the enlarged environment also
allocates formerly invalid Oracle addresses. No expected Oracle is assumed. -/
theorem graph_matrix_component_original_coverage (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (divisible : 16∣p.k.toNat) (warps : p.warps≤32)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : (w.graph e).ldMatrix? id=some (point,record))
    (reader : ThreadCoord (geometry p)) (actualPoint : point.thread=(geometry p).threadId reader)
    (isB : Bool) (pc : record.pc=(if isB then 83 else 82))
    (matrix : Fin record.count.registers) (half : Fin 2)
    (access : MemoryAccess SymbolicByte) (size : access.footprint.size=2)
    (source : (⟨access.footprint.space,access.footprint.base⟩ : ByteAddress)=
      record.source (ldMatrixComponentIndex record.count matrix half)) :
    ∀ byte,((memory p).layout (access.footprint.byteAt byte)).isSome=true := by
  let selection:=ldMatrixSelection record.count record.transpose point.thread.lane matrix half
  obtain ⟨supplier,sameCTA,_,lane,selected⟩:=matrix_source_from_actual_supplier p profile initial larger
    extension divisible e complete w constraints id point record found isB pc matrix half
  have provided : isB=true → ((geometry p).threadId supplier).lane.val<16 := by
    intro isTrue
    obtain ⟨actualReader,_,metadata⟩:=graph_actual_matrix_row p profile initial larger extension divisible
      e complete w id point record found
    have countAndTranspose : record.count=.two ∧ record.transpose=false := by
      rcases metadata with rowA | rowB
      · have bad : (82:Nat)=83:=rowA.1.symm.trans (by simpa only [isTrue,reduceIte] using pc)
        omega
      · exact ⟨rowB.2.1,rowB.2.2.1⟩
    have matrixBound : matrix.val<2:=by simpa only [countAndTranspose.1,LdMatrixCount.registers] using matrix.isLt
    have laneBound:=point.thread.lane.isLt
    rw [lane]
    dsimp only [ldMatrixSelection]
    rw [countAndTranspose.2]
    simp only [Bool.false_eq_true,reduceIte]
    omega
  exact matrix_source_original_coverage p reader supplier warps
    (sameCTA.trans (congrArg ThreadId.cta actualPoint)) isB provided selection.column access size
    (source.trans selected)

#print axioms graph_matrix_component_original_coverage
end AmpereTiledMatmul.NativeFrame
