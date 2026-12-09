import Frontend.Module
import Tests.Frontend.OrdinaryDirectionalFenceSource
import Common.PTX.MemoryModel.Relations.Ordering

namespace PTX.Model.Tests.OrdinaryDirectionalFence
open Source
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev sourceEntry:=PTX.Model.Tests.OrdinaryDirectionalFenceSource.sourceFunction0

/-- Negative feature checks mutate only headers;the canonical8.6/sm90 case
is byte-for-byte the registered parser export of the actual PTX file. -/
def sourceModule (version target : String) : PTX.Syntax.Module :=
  {PTX.Model.Tests.OrdinaryDirectionalFenceSource.module with
    directives:=[[".version",version],[".target",target],[".address_size","64"]]}

theorem canonical_module_is_actual_parser_export :
    sourceModule "8.6" "sm_90"=PTX.Model.Tests.OrdinaryDirectionalFenceSource.module := rfl

def program : List Instruction :=
  [⟨none,.fence .release .gpu⟩,⟨none,.fence .acquire .gpu⟩,⟨none,.scalar .exit⟩]

noncomputable def acceptedProgram (version target : String) : M (List Instruction) := do
  let checked←decodeSingleEntryModule (sourceModule version target) []
  pure checked.program

theorem hopper_source_decodes_same_program :
    acceptedProgram "8.6" "sm_90"=.ok program := by rfl

theorem old_ptx_version_rejected : (acceptedProgram "8.5" "sm_90").isOk=false := by rfl

theorem ampere_source_rejected : (acceptedProgram "9.4" "sm_80").isOk=false := by rfl

theorem architecture_specific_target_not_required :
    acceptedProgram "9.4" "sm_90"=.ok program := by rfl

theorem new_program_admitted : checkFoundationProgram program=.ok () := rfl

theorem single_direction_scopes_preserved :
    decodeFenceOpcode "fence.acquire.cta" []=.ok (.fence .acquire .cta) ∧
    decodeFenceOpcode "fence.release.cluster" []=.ok (.fence .release .cluster) ∧
    decodeFenceOpcode "fence.acquire.gpu" []=.ok (.fence .acquire .gpu) ∧
    decodeFenceOpcode "fence.release.sys" []=.ok (.fence .release .sys) := ⟨rfl,rfl,rfl,rfl⟩

theorem operands_and_restrictions_not_erased :
    (decodeFenceOpcode "fence.acquire.gpu" [.literal "0"]).isOk=false ∧
    (decodeFenceOpcode "fence.acquire.sync_restrict::shared::cluster.cluster" []).isOk=false ∧
    (decodeFenceOpcode "fence.mbarrier_init.release.cluster" []).isOk=false ∧
    (decodeFenceOpcode "fence.release.warp" []).isOk=false := ⟨rfl,rfl,rfl,rfl⟩

def header (version : PTXVersion) (sm : Nat) : PTXModuleHeader :=
  ⟨version,⟨"feature-test",sm,.baseline,⟨0,0⟩⟩,.b64,none⟩

theorem original_fences_keep_ampere_capability :
    validateSourceInstructionFeatures (header ⟨7,0⟩ 80) "fence.acq_rel.gpu" []=.ok () ∧
    validateSourceInstructionFeatures (header ⟨7,0⟩ 80) "fence.sc.gpu" []=.ok () :=
  ⟨rfl,rfl⟩

theorem tensormap_release_keeps_own_version_gate :
    validateSourceInstructionFeatures (header ⟨8,3⟩ 90)
      "fence.proxy.tensormap::generic.release.gpu" []=.ok () := rfl

def geometry : LaunchGeometry:=⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩

def thread : ThreadCoord geometry:=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
   ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩

def environment : MemoryEnvironment:=
  {addressing:=⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,layout:=fun _=>none}

def events : List (Event SymbolicByte) :=
  [⟨.program ⟨geometry.threadId thread,0,0,0⟩,.threadStart⟩,
   ⟨.program ⟨geometry.threadId thread,1,0,0⟩,.fence .release .gpu⟩,
   ⟨.program ⟨geometry.threadId thread,2,0,0⟩,.fence .acquire .gpu⟩,
   ⟨.program ⟨geometry.threadId thread,3,0,0⟩,.threadExit⟩]

noncomputable def executed (oracle : Oracle) : MachineState :=
  MachineState.run program geometry thread {signedDivisionRounding:=.towardZero} environment oracle 3

/-- The checked source body runs in the existing common interpreter,emitting
the exact directional events and consuming no Oracle answer. -/
theorem actual_common_run (oracle : Oracle) :
    (executed oracle).status=.exited ∧ (executed oracle).query=0 ∧
      (executed oracle).events=events := ⟨rfl,rfl,rfl⟩

def graph : ExecutionGraph SymbolicByte :=
  ⟨events,fun _=>none,fun _=>.bits 0,fun _ _ _=>False,fun _ _ _=>False,fun _ _=>False,none⟩

theorem source_release_acquire_directions :
    (events[1]).hasRelease=true ∧ (events[1]).hasAcquire=false ∧
    (events[2]).hasAcquire=true ∧ (events[2]).hasRelease=false := ⟨rfl,rfl,rfl,rfl⟩

/-- A fence pair alone is not a read/write communication and is not made
SC by admitting its source forms. Real release/acquire communication remains
governed by the original patterns and Observation. -/
theorem standalone_fences_do_not_synchronize (x y : Nat) :
    ¬graph.acquireReleaseSW x y := by
  rintro ⟨write,read,release,acquire,_,_⟩
  have noStrong (id : Nat) : ¬graph.strongWrite id := by
    rintro ⟨event,found,memory,access,scope,actual,_,_⟩
    have member : event∈events:=List.mem_of_getElem? found
    simp only [events,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with same | same | same | same
    all_goals subst event;cases actual
  rcases release with ⟨_,strong,_⟩ | ⟨_,strong,_⟩
  · exact noStrong write strong
  · exact noStrong write strong

theorem standalone_fences_not_sc (id : Nat) : ¬graph.isSC id := by
  rintro ⟨event,found,scope,kind⟩
  have member : event∈events:=List.mem_of_getElem? found
  simp only [events,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with same | same | same | same
  all_goals subst event;cases kind

#print axioms hopper_source_decodes_same_program
#print axioms actual_common_run
#print axioms standalone_fences_do_not_synchronize
end PTX.Model.Tests.OrdinaryDirectionalFence
