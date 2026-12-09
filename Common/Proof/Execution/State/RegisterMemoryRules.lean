import Common.PTX.Execution.RegisterMemory
import Common.Proof.Execution.Memory.MemoryDataRules
import Common.Proof.Execution.Memory.VectorMemoryRules
namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
private theorem register_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩
private theorem register_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

private theorem register_ok_bind {α β : Type} (value : α)
    (action : α → Except MachineFault β) :
    (Except.ok value >>= action)=action value := rfl
private theorem register_error_bind {α β : Type} (fault : MachineFault)
    (action : α → Except MachineFault β) :
    (Except.error fault >>= action)=.error fault := rfl

theorem evalRegisterLoad_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : RegisterScalarLoad)
    (success : s.evalRegisterLoad geometry thread environment oracle spec=.ok next) :
    ∃ loaded memoryValue written,
      s.evalLoad geometry thread environment oracle spec.load=.ok loaded ∧
      loaded.registers spec.load.dst=some memoryValue ∧
      loadRegisterValue spec.load.type spec.registerWidth memoryValue=.ok written ∧
      next=loaded.writeDeclaredMemoryValue spec.load.type spec.registerWidth spec.load.dst written := by
  unfold evalRegisterLoad at success
  obtain ⟨loaded,hload,success⟩:=register_bind_success _ _ _ success
  cases hreg : loaded.registers spec.load.dst with
  | none=>
    simp only [hreg,register_throw,pure,Except.pure,register_ok_bind,register_error_bind] at success
    cases success
  | some memoryValue=>
    simp only [hreg,pure,Except.pure,register_ok_bind] at success
    obtain ⟨written,hwritten,success⟩:=register_bind_success _ _ _ success
    change Except.ok (loaded.writeDeclaredMemoryValue spec.load.type spec.registerWidth spec.load.dst written)=.ok next at success
    exact ⟨loaded,memoryValue,written,hload,hreg,hwritten,(Except.ok.inj success).symm⟩

theorem evalRegisterStore_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : RegisterScalarStore)
    (success : s.evalRegisterStore geometry thread environment spec=.ok next) :
    ∃ source written,
      s.operand geometry thread spec.store.value=.ok source ∧
      storeMemoryValue spec.store.type spec.registerWidth source=.ok written ∧
      s.evalStore geometry thread environment {spec.store with value:=.immediate written}=.ok next := by
  unfold evalRegisterStore at success
  obtain ⟨source,hsource,success⟩:=register_bind_success _ _ _ success
  obtain ⟨written,hwritten,success⟩:=register_bind_success _ _ _ success
  exact ⟨source,written,hsource,hwritten,success⟩

theorem evalRegisterVectorLoad_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : RegisterVectorLoad)
    (success : s.evalRegisterVectorLoad geometry thread environment oracle spec=.ok next) :
    ∃ loaded written,
      s.evalVectorLoad geometry thread environment oracle spec.load=.ok loaded ∧
      traverseFin spec.load.count.lanes (fun i=>do
        let value←match loaded.registers (spec.load.destination i) with
          | some value=>pure value
          | none=>throw (.missingRegister (spec.load.destination i))
        loadRegisterValue spec.load.type (spec.registerWidth i) value)=.ok written ∧
      next=loaded.writeDeclaredMemoryRegisters spec.load.type spec.load.count.lanes spec.registerWidth spec.load.destination written := by
  unfold evalRegisterVectorLoad at success
  obtain ⟨loaded,hload,success⟩:=register_bind_success _ _ _ success
  obtain ⟨written,hwritten,success⟩:=register_bind_success _ _ _ success
  change Except.ok (loaded.writeDeclaredMemoryRegisters spec.load.type spec.load.count.lanes spec.registerWidth spec.load.destination written)=.ok next at success
  exact ⟨loaded,written,hload,hwritten,(Except.ok.inj success).symm⟩

theorem evalRegisterVectorStore_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : RegisterVectorStore)
    (success : s.evalRegisterVectorStore geometry thread environment oracle spec=.ok next) :
    ∃ values,
      traverseFin spec.store.count.lanes (fun i=>do
        let source←s.operand geometry thread (spec.store.source i)
        storeMemoryValue spec.store.type (spec.registerWidth i) source)=.ok values ∧
      s.evalVectorStore geometry thread environment oracle
        {spec.store with source:=fun i=>.immediate (values i)}=.ok next := by
  unfold evalRegisterVectorStore at success
  obtain ⟨values,hvalues,success⟩:=register_bind_success _ _ _ success
  exact ⟨values,hvalues,success⟩

theorem declared_write_frame (s : MachineState) (type : ScalarType)
    (width : Nat) (dst : Register) (value : Scalar) :
    (s.writeDeclaredMemoryValue type width dst value).pc=s.pc ∧
    (s.writeDeclaredMemoryValue type width dst value).instruction=s.instruction ∧
    (s.writeDeclaredMemoryValue type width dst value).status=s.status ∧
    (s.writeDeclaredMemoryValue type width dst value).events=s.events := by
  unfold writeDeclaredMemoryValue
  split <;> simp [writeMemoryValue_frame,write]

theorem declared_vector_write_frame (s : MachineState) (type : ScalarType) (n : Nat)
    (width : Fin n → Nat) (dst : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeDeclaredMemoryRegisters type n width dst values).pc=s.pc ∧
    (s.writeDeclaredMemoryRegisters type n width dst values).instruction=s.instruction ∧
    (s.writeDeclaredMemoryRegisters type n width dst values).status=s.status ∧
    (s.writeDeclaredMemoryRegisters type n width dst values).events=s.events := by
  unfold writeDeclaredMemoryRegisters
  generalize List.finRange n=indices
  induction indices generalizing s with
  | nil=>exact ⟨rfl,rfl,rfl,rfl⟩
  | cons i rest ih=>
    have frame:=declared_write_frame s type (width i) (dst i) (values i)
    have tail:=ih (s.writeDeclaredMemoryValue type (width i) (dst i) (values i))
    exact ⟨tail.1.trans frame.1,tail.2.1.trans frame.2.1,
      tail.2.2.1.trans frame.2.2.1,tail.2.2.2.trans frame.2.2.2⟩

/-- Reuse the SAME underlying ordinary memory execution. Register-width
conversion changes no PC increment, dynamic instruction, status or event tail. -/
theorem evalRegisterMemory_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : RegisterMemoryOpcode)
    (success : s.evalRegisterMemory geometry thread environment oracle spec=.ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧
      next.status=s.status ∧ ∃ tail,next.events=s.events++tail := by
  cases spec with
  | load spec=>
    obtain ⟨loaded,memoryValue,written,hload,_,_,rfl⟩:=
      evalRegisterLoad_provenance s next geometry thread environment oracle spec success
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hloaded⟩:=
      evalLoad_data_provenance s loaded geometry thread environment oracle spec.load hload
    have frame:=declared_write_frame loaded spec.load.type spec.registerWidth spec.load.dst written
    subst loaded
    refine ⟨?_,?_,?_,?_⟩
    · simpa [advance,emitMemory] using frame.1
    · simpa [advance,emitMemory] using frame.2.1
    · simpa [advance,emitMemory] using frame.2.2.1
    · exact ⟨_,by simpa [advance,emitMemory] using frame.2.2.2⟩
  | store spec=>
    obtain ⟨source,written,_,_,hstore⟩:=
      evalRegisterStore_provenance s next geometry thread environment spec success
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hnext⟩:=
      evalStore_data_provenance s next geometry thread environment
        {spec.store with value:=.immediate written} hstore
    subst next
    exact ⟨rfl,rfl,rfl,⟨_,rfl⟩⟩
  | vectorLoad spec=>
    obtain ⟨loaded,written,hload,_,rfl⟩:=
      evalRegisterVectorLoad_provenance s next geometry thread environment oracle spec success
    have frame:=evalVectorLoad_frame s loaded geometry thread environment oracle spec.load hload
    have converted:=declared_vector_write_frame loaded spec.load.type spec.load.count.lanes spec.registerWidth spec.load.destination written
    refine ⟨converted.1.trans frame.1,converted.2.1.trans frame.2.1,
      converted.2.2.1.trans frame.2.2.1,?_⟩
    obtain ⟨tail,events⟩:=frame.2.2.2
    exact ⟨tail,converted.2.2.2.trans events⟩
  | vectorStore spec=>
    obtain ⟨values,_,hstore⟩:=
      evalRegisterVectorStore_provenance s next geometry thread environment oracle spec success
    exact evalVectorStore_frame s next geometry thread environment oracle
      {spec.store with source:=fun i=>.immediate (values i)} hstore

#print axioms evalRegisterLoad_provenance
#print axioms evalRegisterStore_provenance
#print axioms evalRegisterVectorLoad_provenance
#print axioms evalRegisterVectorStore_provenance
#print axioms evalRegisterMemory_frame
end PTX.Model.MachineState
