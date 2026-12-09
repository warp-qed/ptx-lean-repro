
import Common.PTX.Semantics.Tma2D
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
    ∃ map barrier descriptor effects query x y destination firstDataQuery,
      (∃ descriptorAddress,
        s.memoryPointer geometry thread spec.tensorMap=.ok descriptorAddress ∧
        readTensorMapInput environment (geometry.threadId thread) oracle s.query .generic descriptorAddress=
          .ok (map,firstDataQuery)) ∧
      s.tensorMapRead geometry thread environment spec map = .ok descriptor ∧
      s.tma2DElements geometry thread environment oracle spec map x y destination firstDataQuery =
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
    refine ⟨?map,?barrier,?descriptor,?effects,?query,?x,?y,?destination,?firstDataQuery,
      ?mapRead,?descriptorRead,?elementEffects,?events,?queries⟩
    case mapRead =>
      refine ⟨?descriptorAddress,?pointer,?input⟩
      case pointer => assumption
      case input => assumption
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
      (∃ descriptorAddress firstDataQuery,
        s.memoryPointer geometry thread spec.tensorMap=.ok descriptorAddress ∧
        readTensorMapInput environment (geometry.threadId thread) oracle s.query .generic descriptorAddress=
          .ok (map,firstDataQuery)) ∧
      next.events.getLast? = some
        ⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*map.elements+1),
          .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩ := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,hm,_,_,he,_⟩ :=
    evalTma2D_event_provenance s next geometry thread environment oracle spec h
  obtain ⟨descriptorAddress,pointer,input⟩:=hm
  refine ⟨map,barrier,⟨descriptorAddress,firstDataQuery,pointer,input⟩,?_⟩
  rw [he]
  simp only [tma2DEvents,← List.append_assoc]
  exact List.getLast?_concat

end PTX.Model.MachineState

namespace PTX.Model.MachineState
private theorem validity_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f) = .error fault := rfl
private theorem validity_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α) = .error fault := rfl
private theorem validity_bind_success {α β : Type} (x : Except MachineFault α)
    (f : α → Except MachineFault β) (b : β) (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error fault => cases h
  | ok a => exact ⟨a,rfl,h⟩

private theorem validity_bind_ok {α β : Type} (x : Except MachineFault α)
    (f : α → Except MachineFault β) (a : α) (b : β)
    (ha : x = .ok a) (hb : f a = .ok b) : (x >>= f) = .ok b := by
  rw [ha]
  exact hb

theorem evalTma2D_checked_inputs
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction)
    (h : s.evalTma2D geometry thread environment oracle spec = .ok next) :
    ∃ map x y firstDataQuery,
      (∃ descriptorAddress,
        s.memoryPointer geometry thread spec.tensorMap=.ok descriptorAddress ∧
        readTensorMapInput environment (geometry.threadId thread) oracle s.query .generic descriptorAddress=
          .ok (map,firstDataQuery)) ∧
      map.element.transportSupported = true ∧ map.valid ∧
      (s.operand geometry thread spec.x >>= bits 32) = .ok x ∧
      (s.operand geometry thread spec.y >>= bits 32) = .ok y ∧
      x.toInt % (16 / map.element.bytes) = 0 := by
  classical
  unfold evalTma2D at h
  repeat' first
    | contradiction
    | simp only [validity_error_bind,validity_throw] at h
    | obtain ⟨value,hvalue,h⟩ := validity_bind_success _ _ _ h
    | split at h
  all_goals
    cases h
    refine ⟨?map,?x,?y,?firstDataQuery,?mapRead,?transport,?valid,?xRead,?yRead,?align⟩
    case mapRead =>
      refine ⟨?descriptorAddress,?pointer,?input⟩
      case pointer => assumption
      case input => assumption
    case transport =>
      apply Bool.eq_true_of_not_eq_false
      intro hf
      simp [hf] at *
    case valid =>
      by_contra hf
      simp [hf] at *
    case xRead =>
      apply validity_bind_ok
      · assumption
      · assumption
    case yRead =>
      apply validity_bind_ok
      · assumption
      · assumption
    case align =>
      by_contra hf
      simp [hf] at *

#print axioms evalTma2D_checked_inputs

end PTX.Model.MachineState



namespace PTX.Model.MachineState

theorem evalTma2D_control_frame
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction)
    (h : s.evalTma2D geometry thread environment oracle spec = .ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧
      next.registers=s.registers ∧ next.status=s.status := by
  classical
  unfold evalTma2D at h
  repeat' first
    | contradiction
    | simp only [validity_error_bind,validity_throw] at h
    | obtain ⟨value,hvalue,h⟩ := validity_bind_success _ _ _ h
    | split at h
  all_goals cases h; exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms evalTma2D_control_frame
end PTX.Model.MachineState

namespace PTX.Model.MachineState
private theorem dataProvenance_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem dataProvenance_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl
private theorem dataProvenance_bind_success {α β : Type} (x : Except MachineFault α)
    (f : α → Except MachineFault β) (b : β) (h : (x >>= f)=.ok b) :
    ∃ a,x=.ok a ∧ f a=.ok b := by
  cases x with
  | error fault => cases h
  | ok a => exact ⟨a,rfl,h⟩
private theorem dataProvenance_bind_ok {α β : Type} (x : Except MachineFault α)
    (f : α → Except MachineFault β) (a : α) (b : β)
    (ha : x=.ok a) (hb : f a=.ok b) : (x >>= f)=.ok b := by
  rw [ha]
  exact hb

theorem evalTma2D_inputs_and_data_provenance
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction)
    (h : s.evalTma2D geometry thread environment oracle spec=.ok next) :
    ∃ (map : TensorMap2D) (x y : BitVec 32) (destination : BitVec 64)
      (barrier : ByteAddress) (descriptor : Event SymbolicByte)
      (effects : List (Event SymbolicByte)) (query firstDataQuery : Nat),
      (∃ descriptorAddress,
        s.memoryPointer geometry thread spec.tensorMap=.ok descriptorAddress ∧
        readTensorMapInput environment (geometry.threadId thread) oracle s.query .generic descriptorAddress=
          .ok (map,firstDataQuery)) ∧
      (s.operand geometry thread spec.x >>= bits 32)=.ok x ∧
      (s.operand geometry thread spec.y >>= bits 32)=.ok y ∧
      s.memoryPointer geometry thread spec.destination=.ok destination ∧
      s.mbarrierAddress geometry thread environment
        ⟨spec.barrierSpace,spec.barrier,.release,.cluster,
          .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩=.ok barrier ∧
      s.tensorMapRead geometry thread environment spec map=.ok descriptor ∧
      s.tma2DElements geometry thread environment oracle spec map x.toInt y.toInt destination firstDataQuery=
        .ok (query,effects) ∧
      next.events=s.events++tma2DEvents (geometry.threadId thread) s.instruction barrier map descriptor effects ∧
      next.query=query := by
  classical
  unfold evalTma2D at h
  repeat' first
    | contradiction
    | simp only [dataProvenance_error_bind,dataProvenance_throw] at h
    | obtain ⟨value,hvalue,h⟩ := dataProvenance_bind_success _ _ _ h
    | split at h
  all_goals
    cases h
    refine ⟨?map,?x,?y,?destination,?barrier,?descriptor,?effects,?query,?firstDataQuery,
      ?mapRead,?xRead,?yRead,?destinationRead,?barrierRead,?descriptorRead,
      ?elementEffects,?events,?queries⟩
    case mapRead =>
      refine ⟨?descriptorAddress,?pointer,?input⟩
      case pointer => assumption
      case input => assumption
    case xRead =>
      apply dataProvenance_bind_ok
      · assumption
      · assumption
    case yRead =>
      apply dataProvenance_bind_ok
      · assumption
      · assumption
    case destinationRead => assumption
    case barrierRead => assumption
    case descriptorRead => assumption
    case elementEffects => assumption
    case events => rfl
    case queries => rfl

#print axioms evalTma2D_inputs_and_data_provenance
end PTX.Model.MachineState
