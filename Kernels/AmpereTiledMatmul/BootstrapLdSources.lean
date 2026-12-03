import Kernels.AmpereTiledMatmul.BootstrapLdGroups
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem select_a_component (lane : Fin 32) (matrix : Fin 4) (half : Fin 2) :
    selectA lane (ldMatrixComponentIndex .four matrix half)=
      ldMatrixSelection .four false lane matrix half := by
  fin_cases matrix <;> fin_cases half <;> rfl

theorem select_b_component (lane : Fin 32) (matrix : Fin 2) (half : Fin 2) :
    selectB lane (ldMatrixComponentIndex .two matrix half)=
      ldMatrixSelection .two false lane matrix half := by
  fin_cases matrix <;> fin_cases half <;> rfl

theorem actual_ld_a_source (lane : Fin 32)
    (matrix : Fin (recordA lane).count.registers) (half : Fin 2) :
    some ((recordA lane).source (ldMatrixComponentIndex (recordA lane).count matrix half))=
      ldMatrixExpectedAddress (recordA lane).count (recordA lane).transpose
        ((geometry params).threadId (thread 1 lane)).lane matrix half
        (fun peer=>(recordA peer).address) := by
  rw [(active_thread_metadata lane).2.2]
  change Fin 4 at matrix
  change some ⟨.shared ((geometry params).threadId (thread 1 lane)).cta,
      matrixPointerA lane (ldMatrixComponentIndex .four matrix half)⟩=
    ldMatrixExpectedAddress .four false lane matrix half
      (fun peer=>some ⟨.shared ((geometry params).threadId (thread 1 peer)).cta,rowA peer⟩)
  simp only [ldMatrixExpectedAddress,matrixPointerA,select_a_component,Option.map_some]
  rfl

theorem actual_ld_b_source (lane : Fin 32)
    (matrix : Fin (recordB lane).count.registers) (half : Fin 2) :
    some ((recordB lane).source (ldMatrixComponentIndex (recordB lane).count matrix half))=
      ldMatrixExpectedAddress (recordB lane).count (recordB lane).transpose
        ((geometry params).threadId (thread 1 lane)).lane matrix half
        (fun peer=>(recordB peer).address) := by
  rw [(active_thread_metadata lane).2.2]
  change Fin 2 at matrix
  change some ⟨.shared ((geometry params).threadId (thread 1 lane)).cta,
      matrixPointerB lane (ldMatrixComponentIndex .two matrix half)⟩=
    ldMatrixExpectedAddress .two false lane matrix half
      (fun peer=>some ⟨.shared ((geometry params).threadId (thread 1 peer)).cta,rowB peer⟩)
  simp only [ldMatrixExpectedAddress,matrixPointerB,select_b_component,Option.map_some]
  rfl

#print axioms select_a_component
#print axioms select_b_component
#print axioms actual_ld_a_source
#print axioms actual_ld_b_source
end AmpereTiledMatmul.ParameterDependencyForward
