import Frontend.Module
import Common.PTX.Base.ParameterInputRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Common.Proof.Values.CodecSizeRules
import Common.Proof.Execution.Memory.MemoryAccessRules
import Common.Proof.Execution.Trace.RunRules
import Tests.Execution.RawFloatMemory.Source
namespace PTX.Model.Tests.RawFloatMemory
open MachineState
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
/-- A transport view copies a symbolic value; no numeric interpretation is chosen. -/
theorem matching_raw_transfer (width : IntegerWidth) (format : FloatFormat)
    (same : width.bytes=format.bytes) (value : ℝ) :
    requireTransferType (.raw width) (.real format value)=.ok (.real format value) ∧
    requireLoadType (.raw width) (.real format value)=.ok (.real format value) ∧
    encodeMemoryValue (.raw width) (.real format value)=
      some ⟨format.bytes,format.bytes_positive,realBytes format value⟩ := by
  simp [requireTransferType,requireLoadType,ScalarType.acceptsRegister,
    encodeMemoryValue,encodeRawScalar,same]

theorem numeric_oracle_typing_unchanged (format : FloatFormat) (value : Scalar) :
    requireLoadType (.float format) value=requireType (.float format) value := rfl

theorem raw_register_adapters (width : IntegerWidth) (format : FloatFormat)
    (same : width.bytes=format.bytes) (value : ℝ) :
    loadRegisterValue (.raw width) width.bits (.real format value)=.ok (.real format value) ∧
    storeMemoryValue (.raw width) width.bits (.real format value)=.ok (.real format value) := by
  simp [loadRegisterValue,storeMemoryValue,integerMemoryWidth,requireLoadType,
    requireTransferType,ScalarType.acceptsRegister,same]

theorem source_is_admitted :
    (Source.decodeSingleEntryModule PTX.Tests.RawFloatMemorySource.module []).isOk=true := rfl

/-- A complete immutable host image reconstructs a nonzero opaque f32/f64
word, including its format tag; no query or expected output is supplied. -/
theorem fixed_raw_payload32 (value : ℝ) (nonzero : value≠0) :
    EntryParameters.decodePayload (.raw .w32)
      ⟨4,by decide,realBytes .f32 value⟩=some (.real .f32 value) := by
  simp [EntryParameters.decodePayload,EntryParameters.decodeCandidate,
    EntryParameters.decodeBits,EntryParameters.byteBits,EntryParameters.decodeRawReal,
    realBytes,nonzero,IntegerWidth.bytes,IntegerWidth.bits,FloatFormat.bytes,
    ScalarType.acceptsMemoryRead,ScalarType.acceptsRegister,encodeMemoryValue,encodeRawScalar]

theorem fixed_raw_payload64 (value : ℝ) (nonzero : value≠0) :
    EntryParameters.decodePayload (.raw .w64)
      ⟨8,by decide,realBytes .f64 value⟩=some (.real .f64 value) := by
  simp [EntryParameters.decodePayload,EntryParameters.decodeCandidate,
    EntryParameters.decodeBits,EntryParameters.byteBits,EntryParameters.decodeRawReal,
    realBytes,nonzero,IntegerWidth.bytes,IntegerWidth.bits,FloatFormat.bytes,
    ScalarType.acceptsMemoryRead,ScalarType.acceptsRegister,encodeMemoryValue,encodeRawScalar]

/-- This is the actual scalar store evaluator, not a substitute interpreter. -/
theorem actual_raw_store (width : IntegerWidth) (format : FloatFormat)
    (same : width.bytes=format.bytes) (value : ℝ)
    (state : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (source : Register) (address : MemoryOperand)
    (raw : BitVec 64) (access : MemoryAccess SymbolicByte)
    (pointer : state.memoryPointer geometry thread address=.ok raw)
    (present : state.registers source=some (.real format value))
    (allocated : makeMemoryAccess environment (geometry.threadId thread) .global raw
      ⟨format.bytes,format.bytes_positive,realBytes format value⟩=.ok access)
    (writable : ordinaryStoreWritable access.footprint.space=true)
    (parameters : checkEntryParameterWrite environment (geometry.threadId thread) access.footprint=.ok ())
    (legal : (MemoryOperation.mk (.gpuThread (geometry.threadId thread)) .store
      ⟨.weak,none,.generic⟩ none (some access)).wellFormed) :
    state.evalStore geometry thread environment
      ⟨.raw width,.global,⟨.weak,none,.generic⟩,.register source,address⟩=
      .ok ((state.emitMemory geometry thread
        ⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance) := by
  have narrow : ¬format.bytes>8 := by cases format <;> decide
  simp [evalStore,pointer,operand,present,requireTransferType,ScalarType.acceptsRegister,
    encodeMemoryValue,encodeRawScalar,same,narrow,allocated,writable,parameters,
    ordinaryMemorySemanticsIn,legal,bind,pure,Except.bind,Except.pure]

/-- An ordinary raw read consumes the actual Oracle scalar and emits matching
bytes. Consistency still decides whether those bytes can read from a write. -/
theorem actual_raw_load (width : IntegerWidth) (format : FloatFormat)
    (same : width.bytes=format.bytes) (value : ℝ)
    (state : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (destination : Register) (address : MemoryOperand) (raw : BitVec 64)
    (access : MemoryAccess SymbolicByte)
    (pointer : state.memoryPointer geometry thread address=.ok raw)
    (ordinary : environment.addressing.entryParameterAddress (geometry.threadId thread) .global raw=.ok none)
    (answer : oracle state.query=.scalar (.real format value))
    (allocated : makeMemoryAccess environment (geometry.threadId thread) .global raw
      ⟨format.bytes,format.bytes_positive,realBytes format value⟩=.ok access)
    (legal : (MemoryOperation.mk (.gpuThread (geometry.threadId thread)) .load
      ⟨.weak,none,.generic⟩ (some access) none).wellFormed) :
    state.evalLoad geometry thread environment oracle
      ⟨.raw width,.global,⟨.weak,none,.generic⟩,destination,address⟩=
      .ok (({(state.emitMemory geometry thread
        ⟨.gpuThread (geometry.threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩).advance
        with query:=state.query+1}).writeMemoryValue (.raw width) destination (.real format value)) := by
  have narrow : ¬format.bytes>8 := by cases format <;> decide
  simp [evalLoad,pointer,readLoadValue,ordinary,readOracle,answer,requireLoadType,
    requireTransferType,ScalarType.acceptsRegister,encodeMemoryValue,encodeRawScalar,same,
    narrow,allocated,ordinaryMemorySemanticsIn,legal,loadNextQuery,inputNextQuery,
    bind,pure,Except.bind,Except.pure,Except.mapError]

#print axioms fixed_raw_payload32
#print axioms fixed_raw_payload64
#print axioms actual_raw_store
#print axioms actual_raw_load
#print axioms matching_raw_transfer
#print axioms numeric_oracle_typing_unchanged
#print axioms raw_register_adapters
#print axioms source_is_admitted

private noncomputable def one32 : ℝ :=
  (((Source.hexadecimalRealLiteral .f32 "0f3f800000").toOption.getD 0 : ℚ):ℝ)
private noncomputable def one64 : ℝ :=
  (((Source.hexadecimalRealLiteral .f64 "0d3ff0000000000000").toOption.getD 0 : ℚ):ℝ)
private noncomputable def literalValue (format : FloatFormat) : ℝ :=
  if format=.f64 then one64 else one32
def environment : MemoryEnvironment :=
  { addressing:=⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩
    layout:=fun address=>match address.space with
      | .global _=>some ⟨0,address.offset.toNat⟩
      | _=>none }
noncomputable def program : List Instruction :=
  [⟨none,.scalar (.move (.unsigned .w64) 0 (.immediate (.bits 64 4096)))⟩,
   ⟨none,.scalar (.move (.float .f32) 1 (.immediate (.real .f32 one32)))⟩,
   ⟨none,.store ⟨.raw .w32,.global,⟨.weak,none,.generic⟩,.register 1,⟨.register 0,0⟩⟩⟩,
   ⟨none,.load ⟨.raw .w32,.global,⟨.weak,none,.generic⟩,2,⟨.register 0,0⟩⟩⟩,
   ⟨none,.store ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 2,⟨.register 0,4⟩⟩⟩,
   ⟨none,.scalar (.move (.float .f64) 3 (.immediate (.real .f64 one64)))⟩,
   ⟨none,.store ⟨.raw .w64,.global,⟨.weak,none,.generic⟩,.register 3,⟨.register 0,8⟩⟩⟩,
   ⟨none,.load ⟨.raw .w64,.global,⟨.weak,none,.generic⟩,4,⟨.register 0,8⟩⟩⟩,
   ⟨none,.store ⟨.float .f64,.global,⟨.weak,none,.generic⟩,.register 4,⟨.register 0,16⟩⟩⟩,
   ⟨none,.scalar .exit⟩]

theorem source_program_checked :
    (Source.decodeSingleEntryModule PTX.Tests.RawFloatMemorySource.module []).map
      Source.CheckedSourceEntry.program=.ok program := rfl

private noncomputable def access (thread : ThreadId) (format : FloatFormat)
    (base : BitVec 64) (bound : base.toNat+format.bytes≤2^64) : MemoryAccess SymbolicByte :=
  ⟨⟨.global thread.cta.cluster.device,base,format.bytes,format.bytes_positive,bound⟩,realBytes format (literalValue format)⟩

private theorem access_valid (thread : ThreadId) (format : FloatFormat)
    (base : BitVec 64) (bound : base.toNat+format.bytes≤2^64)
    (aligned : base.toNat%format.bytes=0) :
    makeMemoryAccess environment thread .global base
      ⟨format.bytes,format.bytes_positive,realBytes format (literalValue format)⟩=
      .ok (access thread format base bound) := by
  refine makeMemoryAccess_of_valid environment thread .global base
    ⟨format.bytes,format.bytes_positive,realBytes format (literalValue format)⟩ format.bytes
    ⟨.global thread.cta.cluster.device,base⟩ ?_ format.bytes_positive aligned aligned bound ?_ ?_ rfl
  · simp [environment,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,AddressWidth.truncate,AddressWidth.bits]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt base.isLt]
  · intro index
    simp [environment,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,AddressWidth.truncate,AddressWidth.bits,Footprint.byteAt]
    apply BitVec.eq_of_toNat_eq
    simp
  · intro index
    rfl

private noncomputable def oracle : Oracle := fun query=>
  .scalar (if query=0 then .real .f32 one32 else .real .f64 one64)

private def storeResult (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (payload : MemoryAccess SymbolicByte) : MachineState :=
  (state.emitMemory geometry thread
    ⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.generic⟩,none,some payload⟩).advance
private def loadResult (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (payload : MemoryAccess SymbolicByte)
    (type : ScalarType) (destination : Register) (value : Scalar) : MachineState :=
  ({(state.emitMemory geometry thread
    ⟨.gpuThread (geometry.threadId thread),.load,⟨.weak,none,.generic⟩,some payload,none⟩).advance
    with query:=state.query+1}).writeMemoryValue type destination value
private noncomputable def prefix2 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) := MachineState.run program geometry thread profile environment oracle 2
private noncomputable def prefix3 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) := storeResult (prefix2 geometry thread profile) geometry thread
      (access (geometry.threadId thread) .f32 4096 (by decide))
private noncomputable def prefix4 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) := loadResult (prefix3 geometry thread profile) geometry thread
      (access (geometry.threadId thread) .f32 4096 (by decide)) (.raw .w32) 2 (.real .f32 one32)
private noncomputable def prefix5 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) := storeResult (prefix4 geometry thread profile) geometry thread
      (access (geometry.threadId thread) .f32 4100 (by decide))
private noncomputable def prefix6 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) := (prefix5 geometry thread profile).advance.writeMemoryValue
      (.float .f64) 3 (.real .f64 one64)
private noncomputable def prefix7 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) := storeResult (prefix6 geometry thread profile) geometry thread
      (access (geometry.threadId thread) .f64 4104 (by decide))
private noncomputable def prefix8 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) := loadResult (prefix7 geometry thread profile) geometry thread
      (access (geometry.threadId thread) .f64 4104 (by decide)) (.raw .w64) 4 (.real .f64 one64)
private noncomputable def prefix9 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) := storeResult (prefix8 geometry thread profile) geometry thread
      (access (geometry.threadId thread) .f64 4112 (by decide))
private noncomputable def finalState (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) : MachineState :=
  let state:=prefix9 geometry thread profile
  { state.advance with
    status:=.exited
    events:=state.events++[⟨.program ⟨geometry.threadId thread,state.instruction,0,0⟩,.threadExit⟩]}

private theorem actual_typed_store (format : FloatFormat) (value : ℝ)
    (state : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (source : Register) (address : MemoryOperand) (raw : BitVec 64)
    (payload : MemoryAccess SymbolicByte)
    (pointer : state.memoryPointer geometry thread address=.ok raw)
    (present : state.registers source=some (.real format value))
    (allocated : makeMemoryAccess environment (geometry.threadId thread) .global raw
      ⟨format.bytes,format.bytes_positive,realBytes format value⟩=.ok payload)
    (writable : ordinaryStoreWritable payload.footprint.space=true)
    (parameters : checkEntryParameterWrite environment (geometry.threadId thread) payload.footprint=.ok ())
    (legal : (MemoryOperation.mk (.gpuThread (geometry.threadId thread)) .store
      ⟨.weak,none,.generic⟩ none (some payload)).wellFormed) :
    state.evalStore geometry thread environment
      ⟨.float format,.global,⟨.weak,none,.generic⟩,.register source,address⟩=
      .ok (storeResult state geometry thread payload) := by
  have narrow : ¬format.bytes>8 := by cases format <;> decide
  simp [evalStore,pointer,operand,present,requireTransferType,ScalarType.acceptsRegister,
    ScalarType.accepts,encodeMemoryValue,narrow,allocated,writable,parameters,
    ordinaryMemorySemanticsIn,legal,storeResult,bind,pure,Except.bind,Except.pure]

private theorem source_run_exact (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) :
    MachineState.run program geometry thread profile environment oracle 10=
      finalState geometry thread profile := by
  have step3 : MachineState.run program geometry thread profile environment oracle 3=
      prefix3 geometry thread profile := by
    apply run_step_of_eval program geometry thread profile environment oracle 2
      (prefix2 geometry thread profile) _ _ rfl (by rfl) (by rfl)
    apply actual_raw_store .w32 .f32 rfl one32 _ geometry thread environment 1 ⟨.register 0,0⟩
      4096 _ (by rfl) (by rfl)
    · exact access_valid _ .f32 4096 (by decide) (by decide)
    · rfl
    · rfl
    · simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
  have step4 : MachineState.run program geometry thread profile environment oracle 4=
      prefix4 geometry thread profile := by
    apply run_step_of_eval program geometry thread profile environment oracle 3
      (prefix3 geometry thread profile) _ _ step3 (by rfl) (by rfl)
    apply actual_raw_load .w32 .f32 rfl one32 _ geometry thread environment oracle 2
      ⟨.register 0,0⟩ 4096 _ (by rfl) (by rfl) (by rfl)
    · exact access_valid _ .f32 4096 (by decide) (by decide)
    · simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
  have step5 : MachineState.run program geometry thread profile environment oracle 5=
      prefix5 geometry thread profile := by
    apply run_step_of_eval program geometry thread profile environment oracle 4
      (prefix4 geometry thread profile) _ _ step4 (by rfl) (by rfl)
    apply actual_typed_store .f32 one32 _ geometry thread 2 ⟨.register 0,4⟩ 4100 _
      (by rfl) (by rfl)
    · exact access_valid _ .f32 4100 (by decide) (by decide)
    · rfl
    · rfl
    · simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
  have step6 : MachineState.run program geometry thread profile environment oracle 6=
      prefix6 geometry thread profile := by
    apply run_step_of_eval program geometry thread profile environment oracle 5
      (prefix5 geometry thread profile) _ _ step5 (by rfl) (by rfl)
    rfl
  have step7 : MachineState.run program geometry thread profile environment oracle 7=
      prefix7 geometry thread profile := by
    apply run_step_of_eval program geometry thread profile environment oracle 6
      (prefix6 geometry thread profile) _ _ step6 (by rfl) (by rfl)
    apply actual_raw_store .w64 .f64 rfl one64 _ geometry thread environment 3 ⟨.register 0,8⟩
      4104 _ (by rfl) (by rfl)
    · exact access_valid _ .f64 4104 (by decide) (by decide)
    · rfl
    · rfl
    · simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
  have step8 : MachineState.run program geometry thread profile environment oracle 8=
      prefix8 geometry thread profile := by
    apply run_step_of_eval program geometry thread profile environment oracle 7
      (prefix7 geometry thread profile) _ _ step7 (by rfl) (by rfl)
    apply actual_raw_load .w64 .f64 rfl one64 _ geometry thread environment oracle 4
      ⟨.register 0,8⟩ 4104 _ (by rfl) (by rfl) (by rfl)
    · exact access_valid _ .f64 4104 (by decide) (by decide)
    · simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
  have step9 : MachineState.run program geometry thread profile environment oracle 9=
      prefix9 geometry thread profile := by
    apply run_step_of_eval program geometry thread profile environment oracle 8
      (prefix8 geometry thread profile) _ _ step8 (by rfl) (by rfl)
    apply actual_typed_store .f64 one64 _ geometry thread 4 ⟨.register 0,16⟩ 4112 _
      (by rfl) (by rfl)
    · exact access_valid _ .f64 4112 (by decide) (by decide)
    · rfl
    · rfl
    · simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
  apply run_step_of_eval program geometry thread profile environment oracle 9
    (prefix9 geometry thread profile) _ _ step9 (by rfl) (by rfl)
  rfl

theorem actual_source_exit_and_payloads (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) :
    let state:=MachineState.run program geometry thread profile environment oracle 10
    state.status=.exited ∧ state.query=2 ∧
      state.registers 2=some (.real .f32 one32) ∧ state.registers 4=some (.real .f64 one64) := by
  rw [source_run_exact]
  exact ⟨rfl,rfl,rfl,rfl⟩
#print axioms source_program_checked
#print axioms actual_source_exit_and_payloads


theorem source_literals_are_one : one32=1 ∧ one64=1 := by
  have first : Source.hexadecimalRealLiteral .f32 "0f3f800000"=.ok (1:ℚ) := by
    change Source.finiteBinaryLiteral 8 23 127 1065353216=.ok (1:ℚ)
    norm_num [Source.finiteBinaryLiteral,pure,Except.pure,bind,Except.bind]
  have second : Source.hexadecimalRealLiteral .f64 "0d3ff0000000000000"=.ok (1:ℚ) := by
    change Source.finiteBinaryLiteral 11 52 1023 4607182418800017408=.ok (1:ℚ)
    norm_num [Source.finiteBinaryLiteral,pure,Except.pure,bind,Except.bind]
  simp [one32,one64,first,second,Except.toOption]
#print axioms source_literals_are_one


noncomputable def sourceResult (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) : Source.M MachineState := do
  let entry←Source.decodeSingleEntryModule PTX.Tests.RawFloatMemorySource.module []
  pure (MachineState.run entry.program geometry thread profile environment oracle 10)

theorem sourceResult_eq_run (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) : sourceResult geometry thread profile=
    .ok (MachineState.run program geometry thread profile environment oracle 10) := by
  have checked:=source_program_checked
  cases decoded : Source.decodeSingleEntryModule PTX.Tests.RawFloatMemorySource.module [] with
  | error reason=>simp [decoded,Except.map] at checked
  | ok entry=>
    have same : entry.program=program := by simpa [decoded,Except.map] using checked
    simp [sourceResult,decoded,same,bind,pure,Except.bind,Except.pure]

/-- The actual admitted source exits after both raw/typed round trips. This
local Oracle fixture is not a replacement for a global consistency proof. -/
theorem actual_checked_source_outputs (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) :
    (sourceResult geometry thread profile).map (fun state=>
      (state.status,state.query,[state.registers 2,state.registers 4]))=
      .ok (.exited,2,[some (.real .f32 1),some (.real .f64 1)]) := by
  rw [sourceResult_eq_run,source_run_exact]
  change Except.ok (MachineStatus.exited,2,[some (Scalar.real .f32 one32),some (Scalar.real .f64 one64)])=_
  rw [source_literals_are_one.1,source_literals_are_one.2]

#print axioms sourceResult_eq_run
#print axioms actual_checked_source_outputs

end PTX.Model.Tests.RawFloatMemory
