import Kernels.HopperMatmulParam.WitnessBufferAccessProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Positive half-element TMA evaluation for the actual kernel environment.
All access and overflow checks remain premises discharged by concrete layouts,
not extra model constraints or assumed completion/visibility properties. -/
theorem actual_half_tma_element (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (state : MachineState) (O : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query : Nat)
    (reversed : List (List (Event SymbolicByte))) (element source : Nat)
    (payload : EncodedScalar) (read write : MemoryAccess SymbolicByte)
    (half : map.element.bytes=2) (two : payload.size=2)
    (sourceHere : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth)=some source)
    (sourceBound : source+2≤2^64)
    (logicalBound : destination.toNat+element*2+2≤2^64)
    (answer : O query=.bytes payload.size payload.bytes)
    (ordinary : (memory p initial).addressing.entryParameterAddress ((geometry p).threadId thread) .global (BitVec.ofNat 64 source)=.ok none)
    (madeRead : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
      .global (BitVec.ofNat 64 source) payload payload.size=.ok read)
    (madeWrite : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
      spec.destinationSpace (map.sharedByte destination element) payload payload.size=.ok write) :
    state.tmaElementStep (geometry p) thread (memory p initial) O spec map x y destination
      (query,reversed) element=
      .ok (query+1,
        [⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*element+1),
          .memory ⟨.gpuThread ((geometry p).threadId thread),.load,
            ⟨.weak,none,.async⟩,some read,none⟩⟩,
         ⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*element+2),
          .memory ⟨.gpuThread ((geometry p).threadId thread),.store,
            ⟨.weak,none,.async⟩,none,some write⟩⟩]::reversed) := by
  have bytes : MachineState.readOracleBytes O query 2 (by decide)=.ok payload := by
    rcases payload with ⟨size,positive,values⟩
    change size=2 at two
    subst size
    rw [MachineState.readOracleBytes,answer]
    rfl
  have inputBytes : MachineState.readMemoryBytes (memory p initial) ((geometry p).threadId thread)
      O query .global (BitVec.ofNat 64 source) 2 (by decide)=.ok (payload,query+1):=by
    rw [MachineState.readMemoryBytes_ordinary _ _ _ _ _ _ _ _ ordinary,bytes]
    rfl
  have noSourceOverflow : ¬source+2>2^64:=by omega
  have noSharedOverflow : ¬destination.toNat+element*2+2>2^64:=by omega
  have readHere:=madeRead
  have writeHere:=madeWrite
  simp only [two] at readHere writeHere
  simp only [MachineState.tmaElementStep,sourceHere,half,two,noSourceOverflow,noSharedOverflow,
    ↓reduceIte,inputBytes,readHere,writeHere,bind,pure,Except.bind,Except.pure,List.cons_append,List.nil_append]

#print axioms actual_half_tma_element
end HopperMatmulParam.Witness
