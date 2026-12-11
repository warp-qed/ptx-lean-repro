import Common.PTX.Semantics.Memory

namespace PTX.Model

namespace MachineState

theorem evalLoad_illegal_resolved_semantics (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (load : ScalarLoad)
    (raw : BitVec 64) (value : Scalar) (encoded : EncodedScalar)
    (access : MemoryAccess SymbolicByte)
    (hraw : s.memoryPointer geometry thread load.address = .ok raw)
    (hvalue : readLoadValue environment (geometry.threadId thread) oracle s.query load.space raw load.type = .ok value)
    (hencode : encodeMemoryValue load.type value = some encoded)
    (hwide : encoded.size ≤ 8) (hproxy : load.attributes.proxy = .generic)
    (haccess : makeMemoryAccess environment (geometry.threadId thread)
      load.space raw encoded = .ok access)
    (hbad : ordinaryMemorySemanticsIn load.attributes.semantics access.footprint.space = false) :
    s.evalLoad geometry thread environment oracle load =
      .error (.memory "load semantics are illegal for resolved state space") := by
  simp [evalLoad,hraw,hvalue,hencode,Nat.not_lt.mpr hwide,hproxy,haccess,hbad,
    bind,pure,Except.bind,Except.pure,Except.mapError,throw,throwThe]
  rfl

theorem evalStore_readonly_resolved_destination (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (store : ScalarStore)
    (raw : BitVec 64) (value : Scalar) (encoded : EncodedScalar)
    (access : MemoryAccess SymbolicByte)
    (hraw : s.memoryPointer geometry thread store.address = .ok raw)
    (hvalue : s.operand geometry thread store.value = .ok value)
    (htype : requireTransferType store.type value = .ok value)
    (hencode : encodeMemoryValue store.type value = some encoded)
    (hwide : encoded.size ≤ 8) (hproxy : store.attributes.proxy = .generic)
    (hspace : store.space ≠ .constant ∧ store.space ≠ .param)
    (haccess : makeMemoryAccess environment (geometry.threadId thread)
      store.space raw encoded = .ok access)
    (hbad : ordinaryStoreWritable access.footprint.space = false) :
    s.evalStore geometry thread environment store =
      .error (.memory "resolved store destination is read-only") := by
  simp [evalStore,hraw,hvalue,htype,hencode,Nat.not_lt.mpr hwide,hproxy,hspace,haccess,hbad,
    bind,pure,Except.bind,Except.pure,throw,throwThe]
  rfl

theorem evalStore_illegal_resolved_semantics (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (store : ScalarStore)
    (raw : BitVec 64) (value : Scalar) (encoded : EncodedScalar)
    (access : MemoryAccess SymbolicByte)
    (hraw : s.memoryPointer geometry thread store.address = .ok raw)
    (hvalue : s.operand geometry thread store.value = .ok value)
    (htype : requireTransferType store.type value = .ok value)
    (hencode : encodeMemoryValue store.type value = some encoded)
    (hwide : encoded.size ≤ 8) (hproxy : store.attributes.proxy = .generic)
    (hspace : store.space ≠ .constant ∧ store.space ≠ .param)
    (haccess : makeMemoryAccess environment (geometry.threadId thread)
      store.space raw encoded = .ok access)
    (hwritable : ordinaryStoreWritable access.footprint.space = true)
    (inputWritable : checkEntryParameterWrite environment (geometry.threadId thread) access.footprint=.ok ())
    (hbad : ordinaryMemorySemanticsIn store.attributes.semantics access.footprint.space = false) :
    s.evalStore geometry thread environment store =
      .error (.memory "store semantics are illegal for resolved state space") := by
  simp [evalStore,hraw,hvalue,htype,hencode,Nat.not_lt.mpr hwide,hproxy,hspace,haccess,hwritable,inputWritable,hbad,
    bind,pure,Except.bind,Except.pure,throw,throwThe]
  rfl

end MachineState

end PTX.Model
