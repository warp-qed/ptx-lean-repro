import Common.PTX.Composition.TensorMapSourceProtocol
import Common.Proof.Execution.Collectives.TmaExecutionRules
namespace PTX.Model.MachineState
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem source_error_bind {α β : Type} (fault : MachineFault) (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault:=rfl
private theorem source_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault:=rfl
private theorem source_bind_success {α β : Type} (a : Except MachineFault α)
    (f : α → Except MachineFault β) (b : β) (success : (a >>= f)=.ok b) :
    ∃ value,a=.ok value ∧ f value=.ok b:=by
  cases a with
  | error fault=>cases success
  | ok value=>exact ⟨value,rfl,success⟩

theorem readTensorMapInput_source (environment : MemoryEnvironment) (issuer : ThreadId)
    (oracle : Oracle) (query : Nat) (raw : BitVec 64) (map : TensorMap2D) (nextQuery : Nat)
    (success : readTensorMapInput environment issuer oracle query .generic raw=.ok (map,nextQuery)) :
    TensorMapInputSource environment issuer oracle query raw map nextQuery := by
  unfold readTensorMapInput at success
  cases selected : environment.addressing.entryParameterAddress issuer .generic raw with
  | error reason=>simp [selected,Except.mapError,bind,Except.bind] at success
  | ok address=>
    cases address with
    | none=>
      simp only [selected,Except.mapError,bind,Except.bind] at success
      cases read : readTensorMap2D oracle query with
      | error fault=>simp [read] at success
      | ok actual=>
        simp [read,pure,Except.pure] at success
        obtain ⟨rfl,rfl⟩:=success
        exact Or.inr ⟨selected,read,rfl⟩
    | some address=>
      simp only [selected,Except.mapError,bind,Except.bind] at success
      cases input : EntryParameters.readTensorMap environment.entryParameters address with
      | none=>simp [input] at success
      | some pair=>
        rcases pair with ⟨actual,payload⟩
        simp [input,pure,Except.pure] at success
        obtain ⟨rfl,rfl⟩:=success
        exact Or.inl ⟨address,payload,selected,input,rfl⟩

theorem tensorMapRead_source_provenance (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (spec : Tma2DInstruction)
    (map : TensorMap2D) (event : Event SymbolicByte)
    (success : s.tensorMapRead geometry thread environment spec map=.ok event) :
    ∃ raw access,s.memoryPointer geometry thread spec.tensorMap=.ok raw ∧
      makeMemoryAccess environment (geometry.threadId thread) .generic raw
        ⟨128,by decide,fun i=>.tensorMapFragment map i⟩ 64=.ok access ∧
      TensorMapSourceSpace access.footprint.space ∧
      event=⟨.asynchronous (geometry.threadId thread) s.instruction 1 0,
        .memory ⟨.gpuThread (geometry.threadId thread),.load,⟨.weak,none,.tensormap⟩,some access,none⟩⟩ := by
  unfold tensorMapRead at success
  repeat' first
    | contradiction
    | simp only [source_error_bind,source_throw] at success
    | obtain ⟨value,selected,success⟩:=source_bind_success _ _ _ success
    | split at success
  all_goals
    cases success
    refine ⟨?raw,?access,?pointer,?made,?space,?shape⟩
    case pointer=>assumption
    case made=>assumption
    case shape=>rfl
    case space=>simp_all [TensorMapSourceSpace]

/-- All successful calls,arbitrary state/input/Oracle. This is an inversion
of existing guarded execution, not evidence about one preferred candidate. -/
theorem evalTma2D_source_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction)
    (success : s.evalTma2D geometry thread environment oracle spec=.ok next) :
    s.TmaSourceProvenance next geometry thread environment oracle spec := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,
    ⟨raw,pointer,input⟩,read,data,events,queries⟩:=
      evalTma2D_event_provenance s next geometry thread environment oracle spec success
  obtain ⟨descriptorRaw,access,descriptorPointer,made,space,shape⟩:=
    tensorMapRead_source_provenance s geometry thread environment spec map descriptor read
  have equal : descriptorRaw=raw:=Except.ok.inj (descriptorPointer.symm.trans pointer)
  subst descriptorRaw
  exact ⟨raw,map,firstDataQuery,access,descriptor,barrier,effects,query,x,y,destination,
    pointer,readTensorMapInput_source environment (geometry.threadId thread) oracle s.query raw map firstDataQuery input,
    made,space,read,shape,data,events,queries⟩

#print axioms readTensorMapInput_source
#print axioms evalTma2D_source_provenance
end PTX.Model.MachineState
