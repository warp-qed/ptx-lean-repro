import Frontend.Module
import Tests.Execution.TypedBitTransfer.Source
import Common.Proof.Execution.Memory.MemoryAccessRules
import Common.Proof.Execution.Trace.RunRules

namespace PTX.Model.Tests.TypedBitTransfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
open MachineState

theorem float_word_move_copies_bits (format : FloatFormat)
    (bits : BitVec (8*format.bytes)) :
    requireMoveType (.float format) (.bits (8*format.bytes) bits)=
      .ok (.bits (8*format.bytes) bits) := by
  simp [requireMoveType,moveTypeAccepts,ScalarType.acceptsRegister]

theorem typed_store_transfer_preserves_bits (format : FloatFormat)
    (bits : BitVec (8*format.bytes)) :
    requireTransferType (.float format) (.bits (8*format.bytes) bits)=
      .ok (.bits (8*format.bytes) bits) := by
  simp [requireTransferType,ScalarType.acceptsRegister]

theorem transfer_encoding_is_exact_bytes (format : FloatFormat)
    (bits : BitVec (8*format.bytes)) :
    encodeMemoryValue (.float format) (.bits (8*format.bytes) bits)=
      some ⟨format.bytes,format.bytes_positive,integerBytes format.bytes bits⟩ := by
  simp [encodeMemoryValue]

theorem zero_bytes_are_canonical (format : FloatFormat) :
    integerBytes format.bytes (0 : BitVec (8*format.bytes))=realBytes format 0 := by
  funext index
  simp [integerBytes,bitBytes,realBytes_zero]

theorem zero_transfer_has_canonical_bytes (format : FloatFormat) :
    encodeMemoryValue (.float format) (.bits (8*format.bytes) 0)=
      some ⟨format.bytes,format.bytes_positive,realBytes format 0⟩ := by
  rw [transfer_encoding_is_exact_bytes,zero_bytes_are_canonical]

theorem wrong_width_rejected (format : FloatFormat) (width : Nat) (bits : BitVec width)
    (different : width≠8*format.bytes) :
    requireMoveType (.float format) (.bits width bits)=.error .operandType ∧
    requireTransferType (.float format) (.bits width bits)=.error .operandType ∧
    encodeMemoryValue (.float format) (.bits width bits)=none := by
  simp [requireMoveType,moveTypeAccepts,requireTransferType,
    ScalarType.acceptsRegister,encodeMemoryValue,different]

theorem actual_scalar_copy (format : FloatFormat) (bits : BitVec (8*format.bytes))
    (state : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) (source destination : Register)
    (present : state.registers source=some (.bits (8*format.bytes) bits)) :
    state.evalScalar geometry thread profile oracle
      (.move (.float format) destination (.register source))=
      .ok (state.advance.writeMemoryValue (.float format) destination
        (.bits (8*format.bytes) bits)) := by
  simp [evalScalar,readMoveOperand,operand,present,requireMoveType,moveTypeAccepts,
    ScalarType.acceptsRegister,writeInputValue,integer16Type,bind,pure,Except.bind,Except.pure]

def bitStore (format : FloatFormat) (source : Register) (address : MemoryOperand) : ScalarStore :=
  ⟨.float format,.global,⟨.weak,none,.generic⟩,.register source,address⟩

theorem actual_bits_store (format : FloatFormat) (bits : BitVec (8*format.bytes))
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (source : Register) (address : MemoryOperand)
    (raw : BitVec 64) (access : MemoryAccess SymbolicByte)
    (pointer : s.memoryPointer geometry thread address=.ok raw)
    (present : s.registers source=some (.bits (8*format.bytes) bits))
    (allocated : makeMemoryAccess environment (geometry.threadId thread) .global raw
      ⟨format.bytes,format.bytes_positive,integerBytes format.bytes bits⟩=.ok access)
    (writable : ordinaryStoreWritable access.footprint.space=true)
    (parameters : checkEntryParameterWrite environment (geometry.threadId thread) access.footprint=.ok ())
    (ordinary : ordinaryMemorySemanticsIn .weak access.footprint.space=true)
    (legal : (MemoryOperation.mk (.gpuThread (geometry.threadId thread)) .store
      ⟨.weak,none,.generic⟩ none (some access)).wellFormed) :
    s.evalStore geometry thread environment (bitStore format source address)=
      .ok ((s.emitMemory geometry thread
        ⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance) := by
  have narrow : ¬format.bytes>8 := by cases format <;> decide
  simp [evalStore,bitStore,pointer,operand,present,requireTransferType,
    ScalarType.acceptsRegister,encodeMemoryValue,narrow,allocated,writable,
    parameters,ordinary,legal,bind,pure,Except.bind,Except.pure]

#print axioms float_word_move_copies_bits
#print axioms typed_store_transfer_preserves_bits
#print axioms transfer_encoding_is_exact_bytes
#print axioms zero_bytes_are_canonical
#print axioms zero_transfer_has_canonical_bytes
#print axioms wrong_width_rejected
#print axioms actual_scalar_copy
#print axioms actual_bits_store

def environment : MemoryEnvironment :=
  { addressing:=⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩
    layout:=fun address=>match address.space with
      | .global _=>some ⟨0,address.offset.toNat⟩
      | _=>none }

def program : List Instruction :=
  [⟨none,.scalar (.move (.unsigned .w64) 0 (.immediate (.bits 64 4096)))⟩,
   ⟨none,.scalar (.move (.raw .w32) 1 (.immediate (.bits 32 1)))⟩,
   ⟨none,.scalar (.move (.float .f32) 2 (.register 1))⟩,
   ⟨none,.scalar (.move (.raw .w64) 3 (.immediate (.bits 64 0)))⟩,
   ⟨none,.scalar (.move (.float .f64) 4 (.register 3))⟩,
   ⟨none,.store ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 2,⟨.register 0,0⟩⟩⟩,
   ⟨none,.store ⟨.float .f64,.global,⟨.weak,none,.generic⟩,.register 4,⟨.register 0,8⟩⟩⟩,
   ⟨none,.scalar .exit⟩]

theorem source_program_checked :
    (Source.decodeSingleEntryModule PTX.Tests.TypedBitTransferSource.module []).map
      Source.CheckedSourceEntry.program=.ok program := rfl

noncomputable def sourceResult (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle) :
    Source.M MachineState := do
  let checked ← Source.decodeSingleEntryModule PTX.Tests.TypedBitTransferSource.module []
  pure (MachineState.run checked.program geometry thread profile environment oracle 8)

theorem sourceResult_eq_run (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) :
    sourceResult geometry thread profile oracle=
      .ok (MachineState.run program geometry thread profile environment oracle 8) := by
  have checked:=source_program_checked
  cases decoded : Source.decodeSingleEntryModule PTX.Tests.TypedBitTransferSource.module [] with
  | error reason=>simp [decoded,Except.map] at checked
  | ok entry=>
      have same : entry.program=program:=by simpa [decoded,Except.map] using checked
      simp [sourceResult,decoded,same,bind,pure,Except.bind,Except.pure]

def writeByte (state : MachineState) (event byte : Nat) : Option SymbolicByte := do
  let emitted ← state.events[event]?
  let operation ← emitted.memory?
  let access ← operation.write
  if inside : byte<access.footprint.size then
    pure (access.payload ⟨byte,inside⟩)
  else none

def writeLayout (state : MachineState) : List (Option (BitVec 64 × Nat)) :=
  state.events.map fun event=>do
    let operation ← event.memory?
    let access ← operation.write
    pure (access.footprint.base,access.footprint.size)

private def access (thread : ThreadId) (size : Nat) (positive : 0<size)
    (base : BitVec 64) (bound : base.toNat+size≤2^64)
    (bytes : Fin size → SymbolicByte) : MemoryAccess SymbolicByte :=
  ⟨⟨.global thread.cta.cluster.device,base,size,positive,bound⟩,bytes⟩

private theorem access_valid (thread : ThreadId) (size : Nat) (positive : 0<size)
    (base : BitVec 64) (bound : base.toNat+size≤2^64) (aligned : base.toNat%size=0)
    (bytes : Fin size → SymbolicByte) :
    makeMemoryAccess environment thread .global base ⟨size,positive,bytes⟩=
      .ok (access thread size positive base bound bytes) := by
  refine makeMemoryAccess_of_valid environment thread .global base ⟨size,positive,bytes⟩ size
    ⟨.global thread.cta.cluster.device,base⟩ ?_ positive aligned aligned bound ?_ ?_ rfl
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

private def access32 (thread : ThreadId) : MemoryAccess SymbolicByte :=
  access thread 4 (by decide) 4096 (by decide) (integerBytes 4 (1 : BitVec 32))

private def access64 (thread : ThreadId) : MemoryAccess SymbolicByte :=
  access thread 8 (by decide) 4104 (by decide) (integerBytes 8 (0 : BitVec 64))

private noncomputable def afterMoves (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) : MachineState :=
  MachineState.run program geometry thread profile environment oracle 5

private noncomputable def afterStore32 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) : MachineState :=
  ((afterMoves geometry thread profile oracle).emitMemory geometry thread
    ⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.generic⟩,none,
      some (access32 (geometry.threadId thread))⟩).advance

private noncomputable def afterStore64 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) : MachineState :=
  ((afterStore32 geometry thread profile oracle).emitMemory geometry thread
    ⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.generic⟩,none,
      some (access64 (geometry.threadId thread))⟩).advance

private noncomputable def finalState (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) : MachineState :=
  let state:=afterStore64 geometry thread profile oracle
  { state.advance with
    status:=.exited
    events:=state.events++[⟨.program ⟨geometry.threadId thread,state.instruction,0,0⟩,.threadExit⟩] }

private theorem source_run_exact (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) :
    MachineState.run program geometry thread profile environment oracle 8=
      finalState geometry thread profile oracle := by
  have first : MachineState.run program geometry thread profile environment oracle 6=
      afterStore32 geometry thread profile oracle := by
    apply run_step_of_eval program geometry thread profile environment oracle 5
      (afterMoves geometry thread profile oracle) (afterStore32 geometry thread profile oracle)
      (.store (bitStore .f32 2 ⟨.register 0,0⟩)) rfl (by rfl) (by rfl)
    change (afterMoves geometry thread profile oracle).evalStore geometry thread environment
      (bitStore .f32 2 ⟨.register 0,0⟩)=_
    apply actual_bits_store .f32 1 _ geometry thread environment 2 ⟨.register 0,0⟩
      4096 (access32 (geometry.threadId thread)) (by rfl) (by rfl)
    · exact access_valid _ 4 (by decide) 4096 (by decide) (by decide) _
    · rfl
    · rfl
    · rfl
    · simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
  have second : MachineState.run program geometry thread profile environment oracle 7=
      afterStore64 geometry thread profile oracle := by
    apply run_step_of_eval program geometry thread profile environment oracle 6
      (afterStore32 geometry thread profile oracle) (afterStore64 geometry thread profile oracle)
      (.store (bitStore .f64 4 ⟨.register 0,8⟩)) first (by rfl) (by rfl)
    change (afterStore32 geometry thread profile oracle).evalStore geometry thread environment
      (bitStore .f64 4 ⟨.register 0,8⟩)=_
    apply actual_bits_store .f64 0 _ geometry thread environment 4 ⟨.register 0,8⟩
      4104 (access64 (geometry.threadId thread)) (by rfl) (by rfl)
    · exact access_valid _ 8 (by decide) 4104 (by decide) (by decide) _
    · rfl
    · rfl
    · rfl
    · simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
  exact run_step_of_eval program geometry thread profile environment oracle 7
    (afterStore64 geometry thread profile oracle) (finalState geometry thread profile oracle)
    (.scalar .exit) second (by rfl) (by rfl) (by rfl)

theorem source_reaches_exit (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) :
    (sourceResult geometry thread profile oracle).map MachineState.status=.ok .exited := by
  rw [sourceResult_eq_run,source_run_exact]
  rfl

theorem source_uses_no_oracle (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) :
    (sourceResult geometry thread profile oracle).map MachineState.query=.ok 0 := by
  rw [sourceResult_eq_run,source_run_exact]
  rfl

theorem source_keeps_raw_register_words (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle) :
    (sourceResult geometry thread profile oracle).map (fun state=>
      [state.registers 2,state.registers 4])=
      .ok [some (.bits 32 1),some (.bits 64 0)] := by
  rw [sourceResult_eq_run,source_run_exact]
  rfl

theorem source_store_addresses_and_sizes (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle) :
    (sourceResult geometry thread profile oracle).map writeLayout=
      .ok [none,some (4096,4),some (4104,8),none] := by
  rw [sourceResult_eq_run,source_run_exact]
  rfl

theorem source_store_first_bytes (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) :
    (sourceResult geometry thread profile oracle).map (fun state=>
      [writeByte state 1 0,writeByte state 2 0])=
      .ok [some (.bits 1),some (.bits 0)] := by
  rw [sourceResult_eq_run,source_run_exact]
  rfl

theorem source_store_last_bytes (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) :
    (sourceResult geometry thread profile oracle).map (fun state=>
      [writeByte state 1 3,writeByte state 2 7])=
      .ok [some (.bits 0),some (.bits 0)] := by
  rw [sourceResult_eq_run,source_run_exact]
  rfl

#print axioms source_reaches_exit
#print axioms source_program_checked
#print axioms sourceResult_eq_run
#print axioms access_valid
#print axioms source_run_exact
#print axioms source_uses_no_oracle
#print axioms source_keeps_raw_register_words
#print axioms source_store_addresses_and_sizes
#print axioms source_store_first_bytes
#print axioms source_store_last_bytes

private def vectorOrderOracle : Oracle := fun _=>.permutation 2 (EventOrder.identity 2)

private abbrev misalignedVector : VectorStore :=
  ⟨.v2,.float .f32,.global,⟨.weak,none,.generic⟩,
    fun i=>.immediate (.bits 32 (if i.val=0 then 1 else 0)),
    ⟨.immediate (.bits 64 4),0⟩⟩

private theorem transfer_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

/-- Exact raw words pass vector transfer validation;the original whole-vector
alignment check must still reject this scalar-aligned address. -/
theorem vector_bit_words_reach_whole_alignment_check (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) :
    (MachineState.initial geometry thread).evalVectorStore geometry thread environment
      vectorOrderOracle misalignedVector=.error (.memory "misaligned memory access") := by
  classical
  simp [evalVectorStore,misalignedVector,ordinaryVectorComponentType,
    OrdinaryVectorCount.lanes,readEventOrder,vectorOrderOracle,EventOrder.identity,
    memoryPointer,pointerBits,operand,requireTransferType,ScalarType.acceptsRegister,
    ScalarType.memoryBytes,FloatFormat.bytes,encodeMemoryValue,
    traverseFin,Fin.cases,Fin.induction,Fin.induction.go,vectorValidationPayload,
    makeMemoryAccess,environment,AddressModel.resolve,AddressModel.directTarget,
    AddressWidths.forSpace,AddressWidth.truncate,AddressWidth.bits,
    bind,pure,Except.bind,Except.pure,transfer_throw]

private abbrev alignedVector : VectorStore :=
  {misalignedVector with address:=⟨.immediate (.bits 64 4096),0⟩}

private theorem vector_whole_access (thread : ThreadId) (bytes : Fin 8 → SymbolicByte) :
    makeMemoryAccess environment thread .global 4096 ⟨8,by decide,bytes⟩ 8=
      .ok (access thread 8 (by decide) 4096 (by decide) bytes) :=
  access_valid thread 8 (by decide) 4096 (by decide) (by decide) bytes

private theorem vector_first_access (thread : ThreadId) (bytes : Fin 4 → SymbolicByte) :
    makeMemoryAccess environment thread .global 4096 ⟨4,by decide,bytes⟩ 4=
      .ok (access thread 4 (by decide) 4096 (by decide) bytes) :=
  access_valid thread 4 (by decide) 4096 (by decide) (by decide) bytes

private theorem vector_second_access (thread : ThreadId) (bytes : Fin 4 → SymbolicByte) :
    makeMemoryAccess environment thread .global 4100 ⟨4,by decide,bytes⟩ 4=
      .ok (access thread 4 (by decide) 4100 (by decide) bytes) :=
  access_valid thread 4 (by decide) 4100 (by decide) (by decide) bytes

private def vectorFinal (geometry : LaunchGeometry) (thread : ThreadCoord geometry) : MachineState :=
  let state:=MachineState.initial geometry thread
  {state.advance with
    query:=1
    events:=state.events++[
      ⟨.program ⟨geometry.threadId thread,1,0,0⟩,
        .memory ⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.generic⟩,none,
          some (access (geometry.threadId thread) 4 (by decide) 4096 (by decide)
            (integerBytes 4 (1 : BitVec 32)))⟩⟩,
      ⟨.program ⟨geometry.threadId thread,1,1,1⟩,
        .memory ⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.generic⟩,none,
          some (access (geometry.threadId thread) 4 (by decide) 4100 (by decide)
            (integerBytes 4 (0 : BitVec 32)))⟩⟩] }

theorem aligned_vector_preserves_raw_words (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) :
    (MachineState.initial geometry thread).evalVectorStore geometry thread environment
      vectorOrderOracle alignedVector=.ok (vectorFinal geometry thread) := by
  classical
  unfold alignedVector misalignedVector
  simp [evalVectorStore,alignedVector,misalignedVector,ordinaryVectorComponentType,
    OrdinaryVectorCount.lanes,readEventOrder,vectorOrderOracle,EventOrder.identity,
    memoryPointer,pointerBits,operand,requireTransferType,ScalarType.acceptsRegister,
    ScalarType.memoryBytes,FloatFormat.bytes,encodeMemoryValue,
    traverseFin,Fin.cases,Fin.induction,Fin.induction.go,vectorValidationPayload,
    vector_whole_access,vector_first_access,vector_second_access,ordinaryStoreWritable,
    ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
    checkEntryParameterWrite,AddressModel.parameterAliasOfGlobal,
    vectorFinal,access,initial,advance,EventOrder.identity,
    bind,pure,Except.bind,Except.pure,transfer_throw]
  all_goals
    erw [vector_whole_access,vector_first_access,vector_second_access]
    simp [access,ordinaryStoreWritable,ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
      checkEntryParameterWrite,environment,AddressModel.parameterAliasOfGlobal,
      AddressModel.parameterAliasWindows,
      initial,advance,bind,pure,Except.bind,Except.pure,transfer_throw]
    all_goals rfl

theorem aligned_vector_keeps_order_query (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) :
    ((MachineState.initial geometry thread).evalVectorStore geometry thread environment
      vectorOrderOracle alignedVector).map MachineState.query=.ok 1 := by
  rw [aligned_vector_preserves_raw_words]
  rfl

#print axioms vector_bit_words_reach_whole_alignment_check
#print axioms aligned_vector_preserves_raw_words
#print axioms aligned_vector_keeps_order_query
end PTX.Model.Tests.TypedBitTransfer
