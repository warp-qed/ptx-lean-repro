import Common.Proof.Values.Integer16FrameRules
import Common.PTX.Base.ParameterInputRules
import Common.PTX.Semantics.Memory
import Common.PTX.Events.Event
import Common.Proof.Execution.Memory.MemoryAccessRules

namespace PTX.Model.MachineState
attribute [local irreducible] checkEntryParameterWrite
private theorem memoryData_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) : (Except.error fault >>= f)=.error fault := rfl
private theorem memoryData_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl
private theorem memoryData_bind_success {α β : Type} (x : Except MachineFault α)
    (f : α → Except MachineFault β) (b : β) (h : (x >>= f)=.ok b) :
    ∃ a,x=.ok a ∧ f a=.ok b := by
  cases x with
  | error fault => cases h
  | ok a => exact ⟨a,rfl,h⟩

theorem typed_oracle_value_sound (oracle : Oracle) (query : Nat)
    (type : ScalarType) (value : Scalar)
    (h : (readOracle oracle query >>= requireType type).mapError (fun _ => MachineFault.oracleType)=.ok value) :
    oracle query=.scalar value ∧ type.accepts value := by
  cases ho : oracle query <;> simp only [readOracle,ho,bind,Except.bind,Except.mapError] at h
  all_goals try cases h
  rename_i result
  by_cases ht : type.accepts result <;>
    simp [requireType,ht] at h
  cases h
  exact ⟨rfl,ht⟩

theorem typed_operand_value_sound (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (operand : Operand) (type : ScalarType) (value : Scalar)
    (h : (s.operand geometry thread operand >>= requireType type)=.ok value) :
    s.operand geometry thread operand=.ok value ∧ type.accepts value := by
  cases ho : s.operand geometry thread operand with
  | error fault => simp [ho,bind,Except.bind] at h
  | ok result =>
    by_cases ht : type.accepts result <;> simp [ho,requireType,ht,bind,Except.bind] at h
    cases h
    exact ⟨rfl,ht⟩

/-- Register transfers retain the exact source scalar, including canonical
floating zero bit patterns. This is separate from strict typed Oracle reads. -/
theorem transfer_operand_value_sound (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (operand : Operand) (type : ScalarType) (value : Scalar)
    (h : (s.operand geometry thread operand >>= requireTransferType type)=.ok value) :
    s.operand geometry thread operand=.ok value ∧ type.acceptsRegister value := by
  cases ho : s.operand geometry thread operand with
  | error fault => simp [ho,bind,Except.bind] at h
  | ok result =>
    by_cases ht : type.acceptsRegister result <;>
      simp [ho,requireTransferType,ht,bind,Except.bind] at h
    cases h
    exact ⟨rfl,ht⟩

#print axioms transfer_operand_value_sound

#print axioms typed_oracle_value_sound
#print axioms typed_operand_value_sound

/-- Ordinary raw loads retain exact symbolic register values; numeric
loads keep the original strict typing, including their Oracle provenance. -/
theorem load_oracle_value_sound (oracle : Oracle) (query : Nat)
    (type : ScalarType) (value : Scalar)
    (success : (readOracle oracle query >>= requireLoadType type).mapError
      (fun _=>MachineFault.oracleType)=.ok value) :
    oracle query=.scalar value ∧ type.acceptsMemoryRead value := by
  cases type with
  | raw width =>
    cases answer : oracle query <;>
      simp only [readOracle,answer,requireLoadType,bind,Except.bind,Except.mapError] at success
    all_goals try cases success
    rename_i actual
    by_cases typed : (ScalarType.raw width).acceptsRegister actual <;>
      simp [requireTransferType,typed] at success
    cases success
    exact ⟨rfl,typed⟩
  | _ => exact typed_oracle_value_sound oracle query _ value success

/-- The value source is direct launch input for ld.param, and an actual
oracle answer only for ordinary memory. Neither mode falls back to the other. -/
theorem readLoadValue_typed (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (type : ScalarType) (value : Scalar)
    (read : readLoadValue environment thread oracle query space raw type=.ok value) :
    type.acceptsMemoryRead value := by
  by_cases param : space=.param
  · subst space
    cases resolved : environment.addressing.resolve thread .param raw with
    | none=>simp [readLoadValue,resolved,memoryData_throw,memoryData_error_bind] at read
    | some address=>
      cases kind : address.space with
      | kernelParam device grid=>
        cases actual : EntryParameters.readValue environment.entryParameters address type with
        | none=>simp [readLoadValue,resolved,kind,actual] at read
        | some pair=>
          rcases pair with ⟨result,payload⟩
          simp only [readLoadValue,↓reduceIte,resolved,pure,Except.pure,bind,Except.bind,kind,actual,Except.ok.injEq] at read
          subst result
          exact (EntryParameters.readValue_sound _ _ _ _ _ actual).1
      | _=>simp [readLoadValue,resolved,kind] at read
  · cases resolved : environment.addressing.entryParameterAddress thread space raw with
    | error reason=>simp [readLoadValue,param,resolved,Except.mapError,bind,Except.bind] at read
    | ok source=>
      cases source with
      | none=>
        have ordinary : (readOracle oracle query >>= requireLoadType type).mapError
            (fun _=>MachineFault.oracleType)=.ok value := by
          simpa [readLoadValue,param,resolved,Except.mapError,bind,Except.bind] using read
        exact (load_oracle_value_sound oracle query type value ordinary).2
      | some address=>
        cases actual : EntryParameters.readValue environment.entryParameters address type with
        | none=>simp [readLoadValue,param,resolved,actual,Except.mapError,bind,Except.bind] at read
        | some pair=>
          rcases pair with ⟨result,payload⟩
          have same : result=value:=by
            simpa [readLoadValue,param,resolved,actual,Except.mapError,bind,Except.bind,pure,Except.pure] using read
          subst result
          exact (EntryParameters.readValue_sound _ _ _ _ _ actual).1

theorem evalLoad_data_provenance
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (load : ScalarLoad)
    (h : s.evalLoad geometry thread environment oracle load=.ok next) :
    ∃ raw value encoded access,
      s.memoryPointer geometry thread load.address=.ok raw ∧
      readLoadValue environment (geometry.threadId thread) oracle s.query load.space raw load.type=.ok value ∧ load.type.acceptsMemoryRead value ∧
      encodeMemoryValue load.type value=some encoded ∧ encoded.size ≤ 8 ∧
      load.attributes.proxy=.generic ∧
      makeMemoryAccess environment (geometry.threadId thread) load.space raw encoded=.ok access ∧
      ordinaryMemorySemanticsIn load.attributes.semantics access.footprint.space=true ∧
      (MemoryOperation.mk (.gpuThread (geometry.threadId thread)) .load load.attributes (some access) none).wellFormed ∧
      next=({(s.emitMemory geometry thread
        ⟨.gpuThread (geometry.threadId thread),.load,load.attributes,some access,none⟩).advance with
          query := loadNextQuery s geometry thread environment load}).writeMemoryValue load.type load.dst value := by
  classical
  unfold evalLoad at h
  obtain ⟨raw,hraw,h⟩ := memoryData_bind_success _ _ _ h
  obtain ⟨value,hvalue,h⟩ := memoryData_bind_success _ _ _ h
  have htype := readLoadValue_typed environment (geometry.threadId thread) oracle s.query load.space raw load.type value hvalue
  have horacle := hvalue
  cases hencode : encodeMemoryValue load.type value with
  | none => simp [hencode,memoryData_throw,bind,Except.bind] at h
  | some encoded =>
    simp only [hencode,pure,Except.pure,bind,Except.bind] at h
    split at h
    · cases h
    · rename_i hwide
      split at h
      · cases h
      · rename_i hproxy
        obtain ⟨access,haccess,h⟩ := memoryData_bind_success _ _ _ h
        split at h
        · cases h
        · rename_i hsem
          split at h
          · rename_i hwellformed
            cases h
            refine ⟨raw,value,encoded,access,hraw,horacle,htype,hencode,by omega,?_,haccess,?_,hwellformed,rfl⟩
            · simpa using hproxy
            · simpa using hsem
          · cases h

#print axioms evalLoad_data_provenance


theorem evalStore_data_provenance
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (store : ScalarStore)
    (h : s.evalStore geometry thread environment store=.ok next) :
    ∃ raw value encoded access,
      s.memoryPointer geometry thread store.address=.ok raw ∧
      s.operand geometry thread store.value=.ok value ∧ store.type.acceptsRegister value ∧
      encodeMemoryValue store.type value=some encoded ∧ encoded.size ≤ 8 ∧
      store.attributes.proxy=.generic ∧ store.space ≠ .constant ∧ store.space ≠ .param ∧
      makeMemoryAccess environment (geometry.threadId thread) store.space raw encoded=.ok access ∧
      ordinaryStoreWritable access.footprint.space=true ∧
      ordinaryMemorySemanticsIn store.attributes.semantics access.footprint.space=true ∧
      (MemoryOperation.mk (.gpuThread (geometry.threadId thread)) .store store.attributes none (some access)).wellFormed ∧
      next=(s.emitMemory geometry thread
        ⟨.gpuThread (geometry.threadId thread),.store,store.attributes,none,some access⟩).advance := by
  classical
  unfold evalStore at h
  obtain ⟨raw,hraw,h⟩ := memoryData_bind_success _ _ _ h
  obtain ⟨operandValue,hoperand,h⟩ := memoryData_bind_success _ _ _ h
  obtain ⟨value,hvalue,h⟩ := memoryData_bind_success _ _ _ h
  have htyped : (s.operand geometry thread store.value >>= requireTransferType store.type)=.ok value := by
    simp only [hoperand,bind,Except.bind]
    exact hvalue
  obtain ⟨hactual,htype⟩ := transfer_operand_value_sound s geometry thread store.value store.type value htyped
  cases hencode : encodeMemoryValue store.type value with
  | none => simp [hencode,memoryData_throw,bind,Except.bind] at h
  | some encoded =>
    simp only [hencode,pure,Except.pure,bind,Except.bind] at h
    by_cases hwide : encoded.size>8
    · rw [ite_eq_left hwide] at h
      cases h
    · rw [ite_eq_right hwide] at h
      by_cases hproxy : (store.attributes.proxy != .generic)=true
      · rw [ite_eq_left hproxy] at h
        cases h
      · rw [ite_eq_right hproxy] at h
        by_cases hspace : store.space=.constant ∨ store.space=.param
        · rw [ite_eq_left hspace] at h
          cases h
        · rw [ite_eq_right hspace] at h
          obtain ⟨access,haccess,h⟩ := memoryData_bind_success _ _ _ h
          by_cases hwritable : (!ordinaryStoreWritable access.footprint.space)=true
          · rw [ite_eq_left hwritable] at h
            cases h
          · rw [ite_eq_right hwritable] at h
            obtain ⟨checked,hparameters,h⟩:=memoryData_bind_success _ _ _ h
            cases checked
            by_cases hsem : (!ordinaryMemorySemanticsIn store.attributes.semantics access.footprint.space)=true
            · rw [ite_eq_left hsem] at h
              cases h
            · rw [ite_eq_right hsem] at h
              by_cases hwellformed : (MemoryOperation.mk (.gpuThread (geometry.threadId thread))
                  .store store.attributes none (some access)).wellFormed
              · rw [ite_eq_left hwellformed] at h
                cases h
                refine ⟨raw,value,encoded,access,hraw,hactual,htype,hencode,by omega,?_,
                  (not_or.mp hspace).1,(not_or.mp hspace).2,haccess,?_,?_,hwellformed,rfl⟩
                · simpa using hproxy
                · simpa using hwritable
                · simpa using hsem
              · rw [ite_eq_right hwellformed] at h
                cases h

theorem evalLoad_state_frame
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (load : ScalarLoad)
    (h : s.evalLoad geometry thread environment oracle load=.ok next) :
    ∃ value,(∃ raw,s.memoryPointer geometry thread load.address=.ok raw ∧
      readLoadValue environment (geometry.threadId thread) oracle s.query load.space raw load.type=.ok value) ∧ next.pc=s.pc+1 ∧
      next.instruction=s.instruction+1 ∧ next.query=loadNextQuery s geometry thread environment load ∧ next.status=s.status ∧
      next.registers load.dst=some value ∧
      ∀ reg,reg ≠ load.dst → next.registers reg=s.registers reg := by
  obtain ⟨raw,value,_,_,hraw,ho,_,_,_,_,_,_,_,hn⟩ :=
    evalLoad_data_provenance s next geometry thread environment oracle load h
  subst next
  refine ⟨value,⟨raw,hraw,ho⟩,by simp [advance,emitMemory],by simp [advance,emitMemory],by simp,by simp [advance,emitMemory],?_,?_⟩
  · simp [writeMemoryValue_registers,write,put]
  · intro reg hreg
    simp [writeMemoryValue_registers,write,put,hreg,advance,emitMemory]

theorem evalLoad_parameter_query_unchanged (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle) (load : ScalarLoad)
    (parameter : load.space=.param) (success : s.evalLoad geometry thread environment oracle load=.ok next) :
    next.query=s.query := by
  obtain ⟨value,source,pc,clock,query,rest⟩:=evalLoad_state_frame s next geometry thread environment oracle load success
  simpa [loadNextQuery,parameter] using query

#print axioms evalLoad_parameter_query_unchanged

theorem evalStore_state_frame
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (store : ScalarStore)
    (h : s.evalStore geometry thread environment store=.ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧ next.query=s.query ∧
      next.status=s.status ∧ next.registers=s.registers := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn⟩ :=
    evalStore_data_provenance s next geometry thread environment store h
  subst next
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms evalStore_data_provenance
#print axioms evalLoad_state_frame
#print axioms evalStore_state_frame

end PTX.Model.MachineState


namespace PTX.Model.ExecutionGraph
open MachineState

theorem evalLoad_data_event_in_context
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (load : ScalarLoad)
    (before after : List (Event SymbolicByte))
    (heval : s.evalLoad geometry thread environment oracle load=.ok next)
    (hevents : g.events=before++next.events++after) :
    ∃ raw value encoded access,
      s.memoryPointer geometry thread load.address=.ok raw ∧
      readLoadValue environment (geometry.threadId thread) oracle s.query load.space raw load.type=.ok value ∧ encodeMemoryValue load.type value=some encoded ∧
      makeMemoryAccess environment (geometry.threadId thread) load.space raw encoded=.ok access ∧
      access.footprint.size=encoded.size ∧
      (∀ i : Fin access.footprint.size,∃ j : Fin encoded.size,
        j.val=i.val ∧ access.payload i=encoded.bytes j) ∧
      g.memory? (before.length+s.events.length)=some
        ⟨.gpuThread (geometry.threadId thread),.load,load.attributes,some access,none⟩ := by
  obtain ⟨raw,value,encoded,access,hraw,ho,_,hencode,_,_,haccess,_,_,hn⟩ :=
    evalLoad_data_provenance s next geometry thread environment oracle load heval
  obtain ⟨_,_,_,_,hsize,hpayload,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) load.space raw encoded encoded.size access haccess
  have he : next.events=s.events++[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
      .memory ⟨.gpuThread (geometry.threadId thread),.load,load.attributes,some access,none⟩⟩] := by
    rw [hn]
    simp only [writeMemoryValue_events]
    rfl
  have hc : g.events=(before++s.events)++[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
      .memory ⟨.gpuThread (geometry.threadId thread),.load,load.attributes,some access,none⟩⟩]++after := by
    simpa only [he,List.append_assoc] using hevents
  refine ⟨raw,value,encoded,access,hraw,ho,hencode,haccess,hsize,?_,?_⟩
  · intro i
    exact ⟨i.cast hsize,rfl,MemoryAccess.payload_apply_of_heq access encoded.bytes hsize hpayload i⟩
  · have hid : before.length+s.events.length=(before++s.events).length := by simp
    rw [hid]
    simp [memory?,event?,hc,List.append_assoc,Event.memory?]

theorem evalStore_data_event_in_context
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (store : ScalarStore)
    (before after : List (Event SymbolicByte))
    (heval : s.evalStore geometry thread environment store=.ok next)
    (hevents : g.events=before++next.events++after) :
    ∃ raw value encoded access,
      s.memoryPointer geometry thread store.address=.ok raw ∧
      s.operand geometry thread store.value=.ok value ∧ encodeMemoryValue store.type value=some encoded ∧
      makeMemoryAccess environment (geometry.threadId thread) store.space raw encoded=.ok access ∧
      access.footprint.size=encoded.size ∧
      (∀ i : Fin access.footprint.size,∃ j : Fin encoded.size,
        j.val=i.val ∧ access.payload i=encoded.bytes j) ∧
      g.memory? (before.length+s.events.length)=some
        ⟨.gpuThread (geometry.threadId thread),.store,store.attributes,none,some access⟩ := by
  obtain ⟨raw,value,encoded,access,hraw,hvalue,_,hencode,_,_,_,_,haccess,_,_,_,hn⟩ :=
    evalStore_data_provenance s next geometry thread environment store heval
  obtain ⟨_,_,_,_,hsize,hpayload,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) store.space raw encoded encoded.size access haccess
  have he : next.events=s.events++[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
      .memory ⟨.gpuThread (geometry.threadId thread),.store,store.attributes,none,some access⟩⟩] := by
    rw [hn]
    rfl
  have hc : g.events=(before++s.events)++[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
      .memory ⟨.gpuThread (geometry.threadId thread),.store,store.attributes,none,some access⟩⟩]++after := by
    simpa only [he,List.append_assoc] using hevents
  refine ⟨raw,value,encoded,access,hraw,hvalue,hencode,haccess,hsize,?_,?_⟩
  · intro i
    exact ⟨i.cast hsize,rfl,MemoryAccess.payload_apply_of_heq access encoded.bytes hsize hpayload i⟩
  · have hid : before.length+s.events.length=(before++s.events).length := by simp
    rw [hid]
    simp [memory?,event?,hc,List.append_assoc,Event.memory?]

#print axioms evalLoad_data_event_in_context
#print axioms evalStore_data_event_in_context
end PTX.Model.ExecutionGraph
