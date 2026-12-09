import Mathlib.Tactic.FailIfNoProgress
import Common.Proof.Execution.Memory.VectorMemoryRules
import Common.Proof.Values.FiniteRules
import Common.Proof.Execution.Memory.MemoryAccessRules
import Common.Proof.Correspondence.ConflictSpecification

namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private theorem component_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩
private theorem component_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem component_pure_bind {α β : Type} (value : α)
    (action : α → Except MachineFault β) :
    ((pure value : Except MachineFault α) >>= action)=action value := rfl
private theorem component_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

/-- Each scalar footprint is translated from its own raw component pointer.
This is an interpreter-success property, independent of candidate consistency. -/
def VectorComponentAccess (environment : MemoryEnvironment) (issuer : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (bytes : Nat)
    (access : MemoryAccess SymbolicByte) : Prop :=
  ∃ address,environment.addressing.resolve issuer space raw=some address ∧
    access.footprint.space=address.space ∧ access.footprint.base=address.offset ∧
    access.footprint.size=bytes

/-- Every admitted ordinary-vector component is at most 64 bits, as
required by PTX9.4 §8.2.4. Whole-vector alignment is checked separately. -/
theorem ordinary_vector_component_max_bytes (type : ScalarType) (bytes : Nat)
    (enabled : ordinaryVectorComponentType type=true)
    (width : type.memoryBytes=some bytes) : bytes≤8 := by
  cases type with
  | pred=>simp [ordinaryVectorComponentType] at enabled
  | raw w | unsigned w | signed w=>
    cases w <;> simp_all [ordinaryVectorComponentType,ScalarType.memoryBytes,
      IntegerWidth.bytes,IntegerWidth.bits] <;> omega
  | float f=>
    cases f <;> simp_all [ordinaryVectorComponentType,ScalarType.memoryBytes,FloatFormat.bytes] <;> omega

theorem evalVectorLoad_component_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorLoad) (h : s.evalVectorLoad geometry thread environment oracle spec=.ok next) :
    ∃ (raw : BitVec 64) (bytes : Nat) (order : EventOrder spec.count.lanes)
      (accesses : Fin spec.count.lanes → MemoryAccess SymbolicByte),
      s.memoryPointer geometry thread spec.address=.ok raw ∧
      spec.type.memoryBytes=some bytes ∧
      (0<bytes ∧ bytes≤8) ∧
      readEventOrder oracle s.query spec.count.lanes=.ok order ∧
      next.events=s.events++(List.finRange spec.count.lanes).map (fun i=>
        ⟨.program ⟨geometry.threadId thread,s.instruction,i.val,(order.rank i).val⟩,
          .memory ⟨.gpuThread (geometry.threadId thread),.load,spec.attributes,
            some (accesses i),none⟩⟩) ∧
      ∀ i,VectorComponentAccess environment (geometry.threadId thread) spec.space
        (raw+BitVec.ofNat 64 (bytes*i.val)) bytes (accesses i) ∧
        (accesses i).footprint.allocated environment.layout ∧
        (⟨.gpuThread (geometry.threadId thread),.load,spec.attributes,some (accesses i),none⟩ :
          MemoryOperation SymbolicByte).wellFormed := by
  classical
  unfold evalVectorLoad at h
  simp only [component_error_bind,component_throw] at h
  split at h
  · cases h
  · rename_i supported
    split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨raw,hraw,h⟩:=component_bind_success _ _ _ h
        cases width : spec.type.memoryBytes with
        | none=>simp [width,bind,Except.bind,component_throw] at h
        | some bytes=>
          simp only [width,pure,Except.pure,bind,Except.bind] at h
          split at h
          · rename_i positive
            obtain ⟨order,ho,h⟩:=component_bind_success _ _ _ h
            obtain ⟨values,hvalues,h⟩:=component_bind_success _ _ _ h
            obtain ⟨payload,hpayload,h⟩:=component_bind_success _ _ _ h
            split at h
            · rename_i sizes
              obtain ⟨whole,checked,h⟩:=component_bind_success _ _ _ h
              repeat' first
                | contradiction
                | fail_if_no_progress simp only [component_error_bind,component_throw] at h
                | obtain ⟨accesses,ha,h⟩:=component_bind_success _ _ _ h
                | split at h
              all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
              all_goals subst next
              all_goals simp only [advance,vector_writeMemoryRegisters_events]
              all_goals refine ⟨raw,bytes,order,accesses,hraw,rfl,
                ⟨positive,ordinary_vector_component_max_bytes spec.type bytes (by simpa using supported) width⟩,
                ho,rfl,?_⟩
              all_goals
                intro i
                have component:=traverseFin_success spec.count.lanes _ accesses ha i
                obtain ⟨access,made,component⟩:=component_bind_success _ _ _ component
                repeat' first
                  | contradiction
                  | fail_if_no_progress simp only [component_error_bind,component_throw] at component
                  | split at component
                all_goals simp only [pure,Except.pure,Except.ok.injEq] at component
                all_goals subst access
                all_goals
                  obtain ⟨address,resolved,storage,base,size,rest⟩:=
                    makeMemoryAccess_sound environment (geometry.threadId thread) spec.space
                      (raw+BitVec.ofNat 64 (bytes*i.val)) (payload i) _ (accesses i) made
                  refine ⟨⟨address,resolved,storage,base,size.trans (sizes i)⟩,?_,?_⟩
                  · exact makeMemoryAccess_allocated environment (geometry.threadId thread)
                      spec.space (raw+BitVec.ofNat 64 (bytes*i.val)) (payload i)
                      (payload i).size (accesses i) made
                  · by_contra missing; contradiction
            · cases h
          · cases h
/-- Actual successful stores retain the same scalar decomposition as loads;
read-only, entry-parameter and memory-operation checks are not bypassed. -/
theorem evalVectorStore_component_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorStore) (h : s.evalVectorStore geometry thread environment oracle spec=.ok next) :
    ∃ (raw : BitVec 64) (bytes : Nat) (order : EventOrder spec.count.lanes)
      (accesses : Fin spec.count.lanes → MemoryAccess SymbolicByte),
      s.memoryPointer geometry thread spec.address=.ok raw ∧
      spec.type.memoryBytes=some bytes ∧
      (0<bytes ∧ bytes≤8) ∧
      readEventOrder oracle s.query spec.count.lanes=.ok order ∧
      next.events=s.events++(List.finRange spec.count.lanes).map (fun i=>
        ⟨.program ⟨geometry.threadId thread,s.instruction,i.val,(order.rank i).val⟩,
          .memory ⟨.gpuThread (geometry.threadId thread),.store,spec.attributes,
            none,some (accesses i)⟩⟩) ∧
      ∀ i,VectorComponentAccess environment (geometry.threadId thread) spec.space
        (raw+BitVec.ofNat 64 (bytes*i.val)) bytes (accesses i) ∧
        (accesses i).footprint.allocated environment.layout ∧
        (⟨.gpuThread (geometry.threadId thread),.store,spec.attributes,none,some (accesses i)⟩ :
          MemoryOperation SymbolicByte).wellFormed := by
  classical
  unfold evalVectorStore at h
  cases supported : ordinaryVectorComponentType spec.type with
  | false=>simp [supported,component_error_bind,component_throw] at h
  | true=>
    simp only [supported,Bool.not_true,Bool.false_eq_true,ite_false] at h
    by_cases badProxy : (spec.attributes.proxy != .generic)=true
    · simp only [badProxy,ite_true,component_error_bind,component_throw] at h
      cases h
    · simp only [badProxy,ite_false] at h
      by_cases readOnly : spec.space=.constant ∨ spec.space=.param
      · simp only [readOnly,ite_true,component_error_bind,component_throw] at h
        cases h
      · simp only [readOnly,ite_false] at h
        obtain ⟨raw,hraw,h⟩:=component_bind_success _ _ _ h
        cases width : spec.type.memoryBytes with
        | none=>simp [width,bind,Except.bind,component_throw] at h
        | some bytes=>
          simp (config := { maxSteps := 1000000 }) only [width,component_pure_bind] at h
          by_cases positive : 0<bytes
          · rw [dite_eq_left positive] at h
            obtain ⟨order,ho,h⟩:=component_bind_success _ _ _ h
            obtain ⟨values,hvalues,h⟩:=component_bind_success _ _ _ h
            obtain ⟨payload,hpayload,h⟩:=component_bind_success _ _ _ h
            by_cases sizes : ∀ i,(payload i).size=bytes
            · rw [dite_eq_left sizes] at h
              obtain ⟨whole,checked,h⟩:=component_bind_success _ _ _ h
              repeat' first
                | contradiction
                | fail_if_no_progress simp only [component_error_bind,component_throw] at h
                | obtain ⟨accesses,ha,h⟩:=component_bind_success _ _ _ h
                | split at h
              all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
              all_goals subst next
              all_goals simp only [advance]
              all_goals refine ⟨raw,bytes,order,accesses,hraw,rfl,
                ⟨positive,ordinary_vector_component_max_bytes spec.type bytes (by simpa using supported) width⟩,
                ho,rfl,?_⟩
              all_goals
                intro i
                have component:=traverseFin_success spec.count.lanes _ accesses ha i
                obtain ⟨access,made,component⟩:=component_bind_success _ _ _ component
                repeat' first
                  | contradiction
                  | fail_if_no_progress simp only [component_error_bind,component_throw] at component
                  | obtain ⟨checkedValue,checkedOK,component⟩:=component_bind_success _ _ _ component
                  | split at component
                all_goals simp only [pure,Except.pure,Except.ok.injEq] at component
                all_goals subst access
                all_goals
                  obtain ⟨address,resolved,storage,base,size,rest⟩:=
                    makeMemoryAccess_sound environment (geometry.threadId thread) spec.space
                      (raw+BitVec.ofNat 64 (bytes*i.val)) (payload i) _ (accesses i) made
                  refine ⟨⟨address,resolved,storage,base,size.trans (sizes i)⟩,?_,?_⟩
                  · exact makeMemoryAccess_allocated environment (geometry.threadId thread)
                      spec.space (raw+BitVec.ofNat 64 (bytes*i.val)) (payload i)
                      (payload i).size (accesses i) made
                  · by_contra missing; contradiction
            · rw [dite_eq_right sizes] at h
              cases h
          · rw [dite_eq_right positive] at h
            cases h

#print axioms ordinary_vector_component_max_bytes
#print axioms evalVectorLoad_component_provenance
#print axioms evalVectorStore_component_provenance
end PTX.Model.MachineState
