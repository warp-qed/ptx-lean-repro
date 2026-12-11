import Common.PTX.Semantics.Memory
import Common.PTX.Semantics.MmaMachine

namespace PTX.Model

/-- Ordinary vector sizes are instruction-form choices, independent of any
kernel launch. Each memory component will retain a scalar footprint. -/
inductive OrdinaryVectorCount where
  | v2 | v4 | v8
  deriving DecidableEq, Repr

def OrdinaryVectorCount.lanes : OrdinaryVectorCount → Nat
  | .v2=>2 | .v4=>4 | .v8=>8

theorem OrdinaryVectorCount.positive (count : OrdinaryVectorCount) : 0 < count.lanes := by
  cases count <;> decide

structure VectorLoad where
  count : OrdinaryVectorCount
  type : ScalarType
  space : AddressSpace
  attributes : MemoryAttributes
  destination : Fin count.lanes → Register
  address : MemoryOperand

structure VectorStore where
  count : OrdinaryVectorCount
  type : ScalarType
  space : AddressSpace
  attributes : MemoryAttributes
  source : Fin count.lanes → Operand
  address : MemoryOperand

/-- This gate concerns the scalar component types, not a conversion of
symbolic floating fragments into IEEE bit patterns. -/
def ordinaryVectorComponentType : ScalarType → Bool
  | .raw .w8 | .raw .w16 | .raw .w32 | .raw .w64
  | .unsigned .w8 | .unsigned .w16 | .unsigned .w32 | .unsigned .w64
  | .signed .w8 | .signed .w16 | .signed .w32 | .signed .w64
  | .float .f32 | .float .f64=>true
  | _=>false

namespace MachineState

/-- Byte concatenation is used for whole-instruction alignment/range
validation only. The memory graph receives the scalar accesses below. -/
def vectorValidationPayload (count bytes : Nat) (positiveCount : 0 < count)
    (positiveBytes : 0 < bytes) (payload : Fin count → EncodedScalar)
    (sizes : ∀ i,(payload i).size=bytes) : EncodedScalar :=
  ⟨count*bytes,Nat.mul_pos positiveCount positiveBytes,fun byte=>
    let element : Fin count:=⟨byte.val/bytes,(Nat.div_lt_iff_lt_mul positiveBytes).mpr (by
      simpa only [Nat.mul_comm] using byte.isLt)⟩
    (payload element).bytes ⟨byte.val%bytes,by rw [sizes];exact Nat.mod_lt _ positiveBytes⟩⟩

/-- The order query chooses scalar component order, never parameter data.
Immutable entry components are decoded by readLoadValue directly. Whole
alignment/window checks reject a vector that crosses input-source boundaries. -/
noncomputable def evalVectorLoad (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorLoad) : Except MachineFault MachineState := by
  classical
  exact do
    if !ordinaryVectorComponentType spec.type then
      throw (.memory "unsupported ordinary vector component type")
    if ¬((List.finRange spec.count.lanes).map spec.destination).Nodup then
      throw (.memory "vector destination registers must be distinct")
    if spec.attributes.proxy != .generic then
      throw (.memory "ordinary vector load requires generic proxy")
    let issuer:=geometry.threadId thread
    let raw←state.memoryPointer geometry thread spec.address
    let bytes←match spec.type.memoryBytes with
      | some bytes=>pure bytes
      | none=>throw (.memory "vector component has no memory encoding")
    if positiveBytes : 0 < bytes then
      let order←readEventOrder oracle state.query spec.count.lanes
      let values←traverseFin spec.count.lanes (fun i=>
        readLoadValue environment issuer oracle (state.query+1+i.val) spec.space
          (raw+BitVec.ofNat 64 (bytes*i.val)) spec.type)
      let payload←traverseFin spec.count.lanes (fun i=>
        match encodeMemoryValue spec.type (values i) with
        | some payload=>pure payload
        | none=>throw .oracleType)
      if sizes : ∀ i,(payload i).size=bytes then
        let whole:=vectorValidationPayload spec.count.lanes bytes spec.count.positive positiveBytes payload sizes
        let checked←makeMemoryAccess environment issuer spec.space raw whole whole.size
        if spec.count==.v8 && bytes != 4 then
          throw (.memory "v8 requires 32-bit components")
        if whole.size>16 then
          match checked.footprint.space with
          | .global _=>pure ()
          | _=>throw (.memory "32-byte ordinary vectors require global storage")
        let accesses←traverseFin spec.count.lanes (fun i=>do
          let access←makeMemoryAccess environment issuer spec.space (raw+BitVec.ofNat 64 (bytes*i.val)) (payload i)
          if !ordinaryMemorySemanticsIn spec.attributes.semantics access.footprint.space then
            throw (.memory "vector load semantics are illegal for resolved space")
          let operation : MemoryOperation SymbolicByte:=
            ⟨.gpuThread issuer,.load,spec.attributes,some access,none⟩
          if ¬operation.wellFormed then throw (.memory "illegal vector load semantics/scope")
          pure access)
        let events:=(List.finRange spec.count.lanes).map (fun i=>
          (⟨.program ⟨issuer,state.instruction,i.val,(order.rank i).val⟩,
            .memory ⟨.gpuThread issuer,.load,spec.attributes,some (accesses i),none⟩⟩ : Event SymbolicByte))
        let afterScalar:=state.loadNextQuery geometry thread environment
          ⟨spec.type,spec.space,spec.attributes,0,spec.address⟩
        let next : MachineState :=
          { state with
            events := state.events ++ events
            query := state.query+1+(afterScalar-state.query)*spec.count.lanes }
        pure ((next.writeMemoryRegisters spec.type spec.count.lanes spec.destination values).advance)
      else throw (.memory "vector component size disagrees with instruction")
    else throw (.memory "vector component width must be positive")

noncomputable def evalVectorStore (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorStore) : Except MachineFault MachineState := by
  classical
  exact do
    if !ordinaryVectorComponentType spec.type then
      throw (.memory "unsupported ordinary vector component type")
    if spec.attributes.proxy != .generic then
      throw (.memory "ordinary vector store requires generic proxy")
    if spec.space=.constant ∨ spec.space=.param then
      throw (.memory "entry parameters and constant memory are read-only")
    let issuer:=geometry.threadId thread
    let raw←state.memoryPointer geometry thread spec.address
    let bytes←match spec.type.memoryBytes with
      | some bytes=>pure bytes
      | none=>throw (.memory "vector component has no memory encoding")
    if positiveBytes : 0 < bytes then
      let order←readEventOrder oracle state.query spec.count.lanes
      let values←traverseFin spec.count.lanes (fun i=>do
        requireTransferType spec.type (←state.operand geometry thread (spec.source i)))
      let payload←traverseFin spec.count.lanes (fun i=>
        match encodeMemoryValue spec.type (values i) with
        | some payload=>pure payload
        | none=>throw .operandType)
      if sizes : ∀ i,(payload i).size=bytes then
        let whole:=vectorValidationPayload spec.count.lanes bytes spec.count.positive positiveBytes payload sizes
        let checked←makeMemoryAccess environment issuer spec.space raw whole whole.size
        if spec.count==.v8 && bytes != 4 then
          throw (.memory "v8 requires 32-bit components")
        if whole.size>16 then
          match checked.footprint.space with
          | .global _=>pure ()
          | _=>throw (.memory "32-byte ordinary vectors require global storage")
        let accesses←traverseFin spec.count.lanes (fun i=>do
          let access←makeMemoryAccess environment issuer spec.space (raw+BitVec.ofNat 64 (bytes*i.val)) (payload i)
          if !ordinaryStoreWritable access.footprint.space then throw (.memory "read-only vector store destination")
          checkEntryParameterWrite environment issuer access.footprint
          if !ordinaryMemorySemanticsIn spec.attributes.semantics access.footprint.space then
            throw (.memory "vector store semantics are illegal for resolved space")
          let operation : MemoryOperation SymbolicByte:=
            ⟨.gpuThread issuer,.store,spec.attributes,none,some access⟩
          if ¬operation.wellFormed then throw (.memory "illegal vector store semantics/scope")
          pure access)
        let events:=(List.finRange spec.count.lanes).map (fun i=>
          (⟨.program ⟨issuer,state.instruction,i.val,(order.rank i).val⟩,
            .memory ⟨.gpuThread issuer,.store,spec.attributes,none,some (accesses i)⟩⟩ : Event SymbolicByte))
        pure ({state with events:=state.events++events,query:=state.query+1}.advance)
      else throw (.memory "vector component size disagrees with instruction")
    else throw (.memory "vector component width must be positive")
end MachineState
end PTX.Model
