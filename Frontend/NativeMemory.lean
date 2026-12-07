import Frontend.NativeParameters

namespace PTX.Model.Source

/-- Explicit host data-type metadata for a finite floating region within one
native input buffer. It contains locations/types only, never expected values. -/
structure NativeGlobalFloatField where
  offset : Nat
  format : FloatFormat
  count : Nat := 1
  deriving DecidableEq, Repr

/-- Bytes supplied before this launch, at an explicit global state-space
virtual address. The existing MemoryEnvironment.layout supplies physical
allocation identity; this does not assert a CUDA driver pointer mapping. -/
structure NativeGlobalBuffer where
  address : BitVec 64
  bytes : List (BitVec 8)
  fields : List NativeGlobalFloatField := []

/-- A field supplies only format/location; values are decoded from the actual
input bytes using the same finite-word decoder as native parameters. -/
noncomputable def nativeGlobalFieldWrites (bytes : List (BitVec 8))
    (field : NativeGlobalFloatField) : M (List (Nat × SymbolicByte)) := do
  unless 0<field.count ∧ field.offset+field.count*field.format.bytes≤bytes.length do
    throw "native global floating field exceeds its supplied buffer"
  let elements←(List.range field.count).mapM fun element=>
    nativeFloatParameterWrites bytes field.format (field.offset+element*field.format.bytes)
  pure elements.flatten

/-- Reuse the same finite binary-word abstraction as native entry parameters.
Unannotated bytes retain their exact bits; no global load reads this buffer
directly and no Oracle is changed by this input conversion. -/
noncomputable def nativeGlobalBufferBytes (buffer : NativeGlobalBuffer) : M (List SymbolicByte) := do
  let groups←buffer.fields.mapM (nativeGlobalFieldWrites buffer.bytes)
  let patches:=groups.flatten
  unless (patches.map Prod.fst).Nodup do
    throw "native global floating fields overlap"
  pure (buffer.bytes.mapIdx fun offset byte=>
    ((patches.find? (fun item=>item.1==offset)).map Prod.snd).getD (.bits byte))

/-- Resolve one actual normalized input byte through the existing layout. -/
def nativeGlobalByteWrite (memory : MemoryEnvironment) (device : Nat)
    (address : BitVec 64) (bytes : List SymbolicByte) (index : Fin bytes.length) :
    M (PhysicalByte × SymbolicByte) := do
  let some physical:=memory.layout ⟨.global device,address+BitVec.ofNat 64 index.val⟩
    | throw "native global input byte is not allocated"
  pure (physical,bytes[index.val])

/-- Every supplied byte must be in range and mapped. In contrast to sparse
module declarations, an advertised input buffer has no silently skipped hole.
The mapping preserves physical aliases rather than inventing allocations. -/
noncomputable def nativeGlobalBufferWrites (memory : MemoryEnvironment) (device : Nat)
    (buffer : NativeGlobalBuffer) : M (List (PhysicalByte × SymbolicByte)) := do
  unless buffer.address.toNat+buffer.bytes.length≤
      2^(memory.addressing.widths.forSpace .global).bits do
    throw "native global input exceeds its state-space address width"
  let normalized←nativeGlobalBufferBytes buffer
  let entries←traverseFin normalized.length
    (nativeGlobalByteWrite memory device buffer.address normalized)
  pure (List.ofFn entries)

/-- Conflicting descriptions of a physical byte, including distinct virtual
aliases, are rejected. One supplied physical image may still be read through
any aliases retained by the original layout. -/
noncomputable def nativeGlobalInputWrites (memory : MemoryEnvironment) (device : Nat)
    (buffers : List NativeGlobalBuffer) : M (List (PhysicalByte × SymbolicByte)) := do
  let groups←buffers.mapM (nativeGlobalBufferWrites memory device)
  let writes:=groups.flatten
  unless (writes.map Prod.fst).Nodup do
    throw "native global input buffers overlap in physical memory"
  pure writes

/-- Materialize only supplied input bytes into the launch's fixed total I.
Other bytes, including arbitrary uninitialized storage, retain the supplied
base initial map. Ordinary data operations continue to query the same Oracle
and are constrained by the same rf/co/causality/ValueAgreement predicates. -/
noncomputable def initializeNativeGlobalInputs (memory : MemoryEnvironment) (device : Nat)
    (base : InitialMemory) (buffers : List NativeGlobalBuffer) : M InitialMemory := do
  let writes←nativeGlobalInputWrites memory device buffers
  pure (fun byte=>((writes.find? (fun item=>item.1==byte)).map Prod.snd).getD (base byte))

end PTX.Model.Source
