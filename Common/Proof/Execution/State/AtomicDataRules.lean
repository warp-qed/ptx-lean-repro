import Common.PTX.Semantics.Atomic
import Common.Proof.Execution.Memory.MemoryDataRules

namespace PTX.Model.MachineState
attribute [local irreducible] checkEntryParameterWrite
private theorem atomicData_bind_success {α β : Type} (x : Except MachineFault α)
    (f : α → Except MachineFault β) (b : β) (h : (x >>= f)=.ok b) :
    ∃ a,x=.ok a ∧ f a=.ok b := by
  cases x with
  | error fault=>cases h
  | ok a=>exact ⟨a,rfl,h⟩
private theorem atomicData_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl
private theorem atomicData_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) : (Except.error fault >>= f)=.error fault := rfl

structure AtomicData where
  raw : BitVec 64
  old : Scalar
  argument : Scalar
  replacement : Option Scalar
  newValue : Scalar
  oldBytes : EncodedScalar
  newBytes : EncodedScalar
  read : MemoryAccess SymbolicByte
  write : MemoryAccess SymbolicByte

def AtomicData.operation (d : AtomicData) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : ScalarAtomic) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread (geometry.threadId thread),.atomic,spec.attributes,some d.read,some d.write⟩

def AtomicData.next (d : AtomicData) (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : ScalarAtomic) : MachineState :=
  let result:=(s.emitMemory geometry thread (d.operation geometry thread spec)).advance
  let result:={result with query:=s.query+1}
  match spec.dst with | some dst=>result.write dst d.old | none=>result

def AtomicData.valid (d : AtomicData) (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle) (spec : ScalarAtomic) : Prop :=
  s.memoryPointer geometry thread spec.address=.ok d.raw ∧
  oracle s.query=.scalar d.old ∧ spec.type.accepts d.old ∧
  s.operand geometry thread spec.argument=.ok d.argument ∧ spec.type.accepts d.argument ∧
  spec.replacement.mapM (s.operand geometry thread)=.ok d.replacement ∧
  atomicNewValue spec d.old d.argument d.replacement=.ok d.newValue ∧
  encodeMemoryValue spec.type d.old=some d.oldBytes ∧
  encodeMemoryValue spec.type d.newValue=some d.newBytes ∧
  makeMemoryAccess environment (geometry.threadId thread) spec.space d.raw d.oldBytes=.ok d.read ∧
  makeMemoryAccess environment (geometry.threadId thread) spec.space d.raw d.newBytes=.ok d.write ∧
  ((∃ device,d.read.footprint.space=.global device) ∨ (∃ owner,d.read.footprint.space=.shared owner)) ∧
  checkEntryParameterWrite environment (geometry.threadId thread) d.write.footprint=.ok () ∧
  spec.attributes.proxy=.generic ∧ (d.operation geometry thread spec).wellFormed ∧
  next=d.next s geometry thread spec

theorem evalAtomic_data_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle) (spec : ScalarAtomic)
    (h : s.evalAtomic geometry thread environment oracle spec=.ok next) :
    ∃ d : AtomicData,d.valid s next geometry thread environment oracle spec := by
  classical
  unfold evalAtomic at h
  obtain ⟨raw,hraw,h⟩:=atomicData_bind_success _ _ _ h
  obtain ⟨old,horacle,h⟩:=atomicData_bind_success _ _ _ h
  obtain ⟨operand,hoperand,h⟩:=atomicData_bind_success _ _ _ h
  obtain ⟨argument,hargument,h⟩:=atomicData_bind_success _ _ _ h
  have horacleTyped:=typed_oracle_value_sound oracle s.query spec.type old horacle
  have hargTyped : (s.operand geometry thread spec.argument >>= requireType spec.type)=.ok argument := by
    simp only [hoperand,bind,Except.bind]
    exact hargument
  have harg:=typed_operand_value_sound s geometry thread spec.argument spec.type argument hargTyped
  obtain ⟨replacement,hreplacement,h⟩:=atomicData_bind_success _ _ _ h
  obtain ⟨newValue,hnew,h⟩:=atomicData_bind_success _ _ _ h
  cases hold : encodeMemoryValue spec.type old with
  | none=>simp [hold,atomicData_throw,atomicData_error_bind] at h
  | some oldBytes=>
    simp only [hold,pure,Except.pure,bind,Except.bind] at h
    cases hnewBytes : encodeMemoryValue spec.type newValue with
    | none=>simp [hnewBytes,atomicData_throw,atomicData_error_bind] at h
    | some newBytes=>
      simp only [hnewBytes,pure,Except.pure,bind,Except.bind] at h
      obtain ⟨read,hread,h⟩:=atomicData_bind_success _ _ _ h
      obtain ⟨write,hwrite,h⟩:=atomicData_bind_success _ _ _ h
      obtain ⟨checked,hparameters,h⟩:=atomicData_bind_success _ _ _ h
      cases checked
      cases hspace : read.footprint.space
      all_goals simp only [hspace,atomicData_throw,atomicData_error_bind,pure,Except.pure,bind,Except.bind] at h
      all_goals try { solve | cases h }
      all_goals have hvalidSpace : (∃ device,read.footprint.space=.global device) ∨ (∃ owner,read.footprint.space=.shared owner) := by first | exact Or.inl ⟨_,hspace⟩ | exact Or.inr ⟨_,hspace⟩
      all_goals split at h
      all_goals try { solve | cases h }
      all_goals rename_i hproxy
      all_goals split at h
      all_goals try { solve | cases h }
      all_goals rename_i hwellformed
      all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
      all_goals refine ⟨⟨raw,old,argument,replacement,newValue,oldBytes,newBytes,read,write⟩,
        hraw,horacleTyped.1,horacleTyped.2,harg.1,harg.2,hreplacement,hnew,hold,hnewBytes,
        hread,hwrite,hvalidSpace,hparameters,?_,hwellformed,?_⟩
      all_goals first
        | simpa using hproxy
        | exact h.symm


theorem evalAtomic_of_data (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle) (spec : ScalarAtomic)
    (d : AtomicData) (valid : d.valid s next geometry thread environment oracle spec) :
    s.evalAtomic geometry thread environment oracle spec=.ok next := by
  classical
  obtain ⟨hraw,ho,htold,harg,htarg,hreplacement,hnew,hold,hnewBytes,hread,hwrite,hspace,hparameters,hproxy,hwf,hnext⟩:=valid
  rw [hnext]
  have hwell : (MemoryOperation.mk (.gpuThread (geometry.threadId thread)) .atomic spec.attributes
      (some d.read) (some d.write)).wellFormed := hwf
  rcases hspace with ⟨device,hspace⟩ | ⟨owner,hspace⟩
  all_goals simp [evalAtomic,hraw,readOracle,ho,requireType,htold,htarg,harg,hreplacement,hnew,hold,hnewBytes,
    hread,hwrite,hspace,hparameters,hproxy,hwell,AtomicData.next,AtomicData.operation,Except.mapError,
    pure,bind,Except.bind,Except.pure]
  all_goals cases spec.dst <;> rfl


theorem makeMemoryAccess_same_interval (environment : MemoryEnvironment) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (first last : EncodedScalar) (alignment : Nat)
    (read write : MemoryAccess SymbolicByte) (hsize : first.size=last.size)
    (hr : makeMemoryAccess environment thread space raw first alignment=.ok read)
    (hw : makeMemoryAccess environment thread space raw last alignment=.ok write) :
    read.footprint.completelyOverlap write.footprint := by
  obtain ⟨ra,hrresolve,hrs,hrb,hrsize,_⟩:=makeMemoryAccess_sound environment thread space raw first alignment read hr
  obtain ⟨wa,hwresolve,hws,hwb,hwsize,_⟩:=makeMemoryAccess_sound environment thread space raw last alignment write hw
  have heq:=Option.some.inj (hrresolve.symm.trans hwresolve)
  subst wa
  exact ⟨hrs.trans hws.symm,hrb.trans hwb.symm,hrsize.trans (hsize.trans hwsize.symm)⟩

#print axioms evalAtomic_data_provenance
#print axioms evalAtomic_of_data
#print axioms makeMemoryAccess_same_interval
end PTX.Model.MachineState
