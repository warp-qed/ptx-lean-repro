
import Common.PTX.Tma2D
namespace PTX.Model.MachineState
private theorem except_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f) = .error fault := rfl
private theorem except_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α) = .error fault := rfl
private theorem except_bind_success {α β : Type} (x : Except MachineFault α)
    (f : α → Except MachineFault β) (b : β) (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error fault => cases h
  | ok a => exact ⟨a,rfl,h⟩
/-- Invert an actual successful interpreter run. No expected output heap,
completion result or event inventory is assumed. -/
theorem evalTma2D_event_provenance
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction)
    (h : s.evalTma2D geometry thread environment oracle spec = .ok next) :
    ∃ map barrier descriptor effects query x y destination,
      readTensorMap2D oracle s.query = .ok map ∧
      s.tensorMapRead geometry thread environment spec map = .ok descriptor ∧
      s.tma2DElements geometry thread environment oracle spec map x y destination =
        .ok (query,effects) ∧
      next.events = s.events ++ tma2DEvents (geometry.threadId thread)
        s.instruction barrier map descriptor effects ∧ next.query = query := by
  classical
  unfold evalTma2D at h
  repeat' first
    | contradiction
    | simp only [except_error_bind,except_throw] at h
    | obtain ⟨value,hvalue,h⟩ := except_bind_success _ _ _ h
    | split at h
  all_goals
    cases h
    refine ⟨?map,?barrier,?descriptor,?effects,?query,?x,?y,?destination,
      ?mapRead,?descriptorRead,?elementEffects,?events,?queries⟩
    case mapRead => assumption
    case descriptorRead => assumption
    case elementEffects => assumption
    case events => rfl
    case queries => rfl

theorem tensorMapRead_event_provenance
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : Tma2DInstruction) (map : TensorMap2D) (event : Event SymbolicByte)
    (h : s.tensorMapRead geometry thread environment spec map = .ok event) :
    ∃ raw access,
      s.memoryPointer geometry thread spec.tensorMap = .ok raw ∧
      makeMemoryAccess environment (geometry.threadId thread) .generic raw
        ⟨128,by decide,fun i => .tensorMapFragment map i⟩ 64 = .ok access ∧
      event = ⟨.asynchronous (geometry.threadId thread) s.instruction 1 0,
        .memory ⟨.gpuThread (geometry.threadId thread),.load,
          ⟨.weak,none,.tensormap⟩,some access,none⟩⟩ := by
  classical
  unfold tensorMapRead at h
  repeat' first
    | contradiction
    | simp only [except_error_bind,except_throw] at h
    | obtain ⟨value,hvalue,h⟩ := except_bind_success _ _ _ h
    | split at h
  all_goals
    cases h
    refine ⟨?raw,?access,?pointer,?memory,?shape⟩
    case pointer => assumption
    case memory => assumption
    case shape => rfl

theorem evalTma2D_last_event_is_own_complete_tx
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction)
    (h : s.evalTma2D geometry thread environment oracle spec = .ok next) :
    ∃ map barrier,
      readTensorMap2D oracle s.query = .ok map ∧
      next.events.getLast? = some
        ⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*map.elements+1),
          .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩ := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,hm,_,_,he,_⟩ :=
    evalTma2D_event_provenance s next geometry thread environment oracle spec h
  refine ⟨map,barrier,hm,?_⟩
  rw [he]
  simp only [tma2DEvents,← List.append_assoc]
  exact List.getLast?_concat

end PTX.Model.MachineState
