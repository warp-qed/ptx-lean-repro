import Common.PTX.Semantics.Tma2D
namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Forward evaluation of an in-bounds TMA element for its actual element
width. All ordinary Oracle,access,alignment and overflow checks remain explicit. -/
theorem tmaElementStep_of_in_bounds
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query : Nat)
    (reversed : List (List (Event SymbolicByte))) (element source : Nat)
    (payload : EncodedScalar) (read write : MemoryAccess SymbolicByte)
    (width : payload.size=map.element.bytes)
    (sourceHere : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth)=some source)
    (sourceBound : source+map.element.bytes≤2^64)
    (logicalBound : destination.toNat+element*map.element.bytes+map.element.bytes≤2^64)
    (answer : oracle query=.bytes payload.size payload.bytes)
    (ordinary : environment.addressing.entryParameterAddress (geometry.threadId thread) .global
      (BitVec.ofNat 64 source)=.ok none)
    (madeRead : makeMemoryAccess environment (geometry.threadId thread) .global
      (BitVec.ofNat 64 source) payload payload.size=.ok read)
    (madeWrite : makeMemoryAccess environment (geometry.threadId thread) spec.destinationSpace
      (map.sharedByte destination element) payload payload.size=.ok write) :
    s.tmaElementStep geometry thread environment oracle spec map x y destination (query,reversed) element=
      .ok (query+1,
        [⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*element+1),
          .memory ⟨.gpuThread (geometry.threadId thread),.load,⟨.weak,none,.async⟩,some read,none⟩⟩,
         ⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*element+2),
          .memory ⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩]::reversed):=by
  have bytes : readOracleBytes oracle query map.element.bytes map.element.bytes_positive=.ok payload:=by
    rcases payload with ⟨size,positive,values⟩
    change size=map.element.bytes at width
    subst size
    simp [readOracleBytes,answer]
  have inputBytes : readMemoryBytes environment (geometry.threadId thread) oracle query .global
      (BitVec.ofNat 64 source) map.element.bytes map.element.bytes_positive=.ok (payload,query+1):=by
    rw [readMemoryBytes_ordinary _ _ _ _ _ _ _ _ ordinary,bytes]
    rfl
  have noSource : ¬source+map.element.bytes>2^64:=by omega
  have noShared : ¬destination.toNat+element*map.element.bytes+map.element.bytes>2^64:=by omega
  simp only [tmaElementStep,sourceHere,noSource,noShared,↓reduceIte,inputBytes,madeRead,madeWrite,
    bind,pure,Except.bind,Except.pure,List.cons_append,List.nil_append]

/-- An out-of-bounds incoming TMA element still performs its actual shared
write of zero bytes and consumes no Oracle query. No visibility is inferred. -/
theorem tmaElementStep_of_oob
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query : Nat)
    (reversed : List (List (Event SymbolicByte))) (element : Nat) (write : MemoryAccess SymbolicByte)
    (sourceHere : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth)=none)
    (logicalBound : destination.toNat+element*map.element.bytes+map.element.bytes≤2^64)
    (madeWrite : makeMemoryAccess environment (geometry.threadId thread) spec.destinationSpace
      (map.sharedByte destination element) ⟨map.element.bytes,map.element.bytes_positive,fun _=>.bits 0⟩
      map.element.bytes=.ok write) :
    s.tmaElementStep geometry thread environment oracle spec map x y destination (query,reversed) element=
      .ok (query,
        [⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*element+2),
          .memory ⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩]::reversed):=by
  have noShared : ¬destination.toNat+element*map.element.bytes+map.element.bytes>2^64:=by omega
  simp only [tmaElementStep,sourceHere,noShared,↓reduceIte,madeWrite,
    bind,pure,Except.bind,Except.pure,List.nil_append]

#print axioms tmaElementStep_of_in_bounds
#print axioms tmaElementStep_of_oob
end PTX.Model.MachineState
