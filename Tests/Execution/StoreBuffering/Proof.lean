import Frontend.Launch
import Tests.Execution.StoreBuffering.ConsistencyProof

namespace PTX.Model.Tests.StoreBufferingExecution
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def sourceHeader : Source.PTXModuleHeader :=
  (Source.decodeModuleHeader PTX.Tests.StoreBufferingSource.module.directives).toOption.get (by decide)

def sourceGlobals : List Source.StorageDecl :=
  (Source.decodeModuleGlobals PTX.Tests.StoreBufferingSource.module.globals).toOption.get (by decide)

def sourceABI : Source.SourceEntryABI :=
  (Source.decodeSourceEntryABI sourceHeader sourceGlobals
    PTX.Tests.StoreBufferingSource.sourceFunction0 []).toOption.get (by decide)

noncomputable def checkedSource : Source.CheckedSourceEntry :=
  ⟨PTX.Tests.StoreBufferingSource.sourceFunction0.name,sourceHeader,sourceABI,program,by rfl⟩

theorem module_decoded :
    Source.decodeSingleEntryModule PTX.Tests.StoreBufferingSource.module [] {}=.ok checkedSource := by
  apply Source.decodeSingleEntryModule_of_checks
    (entry:=PTX.Tests.StoreBufferingSource.sourceFunction0) (globals:=sourceGlobals)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change Source.decodeFlatEntryBody PTX.Tests.StoreBufferingSource.sourceFunction0 []=.ok program
    exact source_decodes
  · rfl
  · rfl

theorem source_launch_decoded :
    Source.decodeSourceLaunch PTX.Tests.StoreBufferingSource.module [] {}
      geometry { signedDivisionRounding:=.towardZero } memory (fun _=>.bits 0)=.ok kernel := by
  apply Source.decodeSourceLaunch_of_checks (source:=checkedSource)
  · exact module_decoded
  · simp [geometry,LaunchGeometry.structuralValidity]
  · constructor
    · intro required found;cases found;rfl
    · intro maximum found;cases found
  · rfl
  · rfl
  · rfl
  · rfl

theorem source_complete_consistent_store_buffering_allowed :
    ∃ launched : KernelLaunch,
      Source.decodeSourceLaunch PTX.Tests.StoreBufferingSource.module [] {}
        geometry { signedDivisionRounding:=.towardZero } memory (fun _=>.bits 0)=.ok launched ∧
      ∃ e : ObservedExecution launched,
        Consistent e ∧ e.execution.Complete ∧
        ∀ t : ThreadCoord launched.geometry,(e.execution.finalState t).registers 3=some (.bits 32 0) := by
  refine ⟨kernel,source_launch_decoded,observed,
    complete_consistent_store_buffering_allowed.1,complete,?_⟩
  intro t
  obtain ⟨i,rfl⟩:=coord_surjective t
  exact both_reads_zero i

#print axioms source_complete_consistent_store_buffering_allowed
end PTX.Model.Tests.StoreBufferingExecution
