import Kernels.HopperMatmul.DescriptorBootstrapBaseProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Actual common shared access for this diagnostic descriptor's element,
including source buffer bounds. No memory-consistency fact is assumed. -/
theorem alternative_shared_access_exists
    (thread : ThreadCoord (geometry params)) (stage role : Fin 2) (element : Fin (elementCount role))
    (payload : EncodedScalar) (four : payload.size=4) :
    ∃ write : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory params) ((geometry params).threadId thread) .sharedCTA
        ((alternativeMap role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) element.val)
        payload payload.size=.ok write:=by
  have bounds:=alternative_shared_bounds stage role element
  obtain ⟨write,made,rest⟩:=Witness.shared_access_exists params thread
    ((alternativeMap role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) element.val) payload
    (by rw [four];exact bounds.1) (by rw [four];exact bounds.2.1)
  exact ⟨write,made⟩

/-- The initial alternative copy can evaluate every real global-read/shared-
write element under original Pre. This does NOT assert that its Oracle values
satisfy memory laws,or that the complete candidate is consistent. -/
theorem alternative_initial_element_exists
    (initial : InitialMemory) (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8)
    (pre : Pre params initial a b) (thread : ThreadCoord (geometry params))
    (state : MachineState) (O : Oracle) (spec : Tma2DInstruction) (space : spec.destinationSpace=.sharedCTA)
    (role : Fin 2) (element : Fin (elementCount role)) (query : Nat)
    (reversed : List (List (Event SymbolicByte))) (payload : EncodedScalar) (four : payload.size=4)
    (answer : O query=.bytes payload.size payload.bytes) :
    ∃ read write : MemoryAccess SymbolicByte,
      state.tmaElementStep (geometry params) thread (memory params) O spec (alternativeMap role)
        0 0 (BitVec.ofNat 64 (tileOffset 0 role)) (query,reversed) element.val=
        .ok (query+1,Witness.tmaPiece params thread state element.val read write::reversed):=by
  let source:=(params.pointer (inputBuffer role)).toNat+4*element.val
  have bounds:=alternative_source_bounds role element
  have span : 4*element.val+payload.size≤params.byteLength (inputBuffer role):=by rw [four];exact bounds.1
  have aligned : ((params.pointer (inputBuffer role)).toNat+4*element.val)%payload.size=0:=by
    rw [four]
    simp [Nat.add_mod,bounds.2]
  obtain ⟨read,madeRead⟩:=Witness.buffer_access_exists params initial a b pre thread (inputBuffer role)
    (4*element.val) payload span aligned
  obtain ⟨write,madeWrite⟩:=alternative_shared_access_exists thread 0 role element payload four
  have sourceBound : source+(alternativeMap role).element.bytes≤2^64:=by
    have noWrap:=pre.noWrap (inputBuffer role)
    rw [alternative_width]
    dsimp only [source]
    omega
  have logicalBound : (BitVec.ofNat 64 (tileOffset 0 role)).toNat+
      element.val*(alternativeMap role).element.bytes+(alternativeMap role).element.bytes≤2^64:=by
    simpa only [alternative_width] using (alternative_shared_bounds 0 role element).2.2
  have writeSpec : MachineState.makeMemoryAccess (memory params) ((geometry params).threadId thread)
      spec.destinationSpace ((alternativeMap role).sharedByte (BitVec.ofNat 64 (tileOffset 0 role)) element.val)
      payload payload.size=.ok write:=by rw [space];exact madeWrite
  refine ⟨read,write,?_⟩
  simpa only [Witness.tmaPiece] using MachineState.tmaElementStep_of_in_bounds state (geometry params) thread
    (memory params) O spec (alternativeMap role) 0 0 (BitVec.ofNat 64 (tileOffset 0 role)) query reversed
    element.val source payload read write (four.trans (alternative_width role).symm)
    (alternative_initial_source role element) sourceBound logicalBound answer (by rfl) madeRead writeSpec

/-- The second source prefill is actually OOB for these descriptors. Its
zero-filled four-byte shared writes still occur and consume no element query.
This is real evaluator evidence,not an added synchronization or race claim. -/
theorem alternative_later_element_exists
    (thread : ThreadCoord (geometry params)) (state : MachineState) (O : Oracle)
    (spec : Tma2DInstruction) (space : spec.destinationSpace=.sharedCTA)
    (role : Fin 2) (element : Fin (elementCount role)) (query : Nat)
    (reversed : List (List (Event SymbolicByte))) :
    ∃ write : MemoryAccess SymbolicByte,
      state.tmaElementStep (geometry params) thread (memory params) O spec (alternativeMap role)
        16 0 (BitVec.ofNat 64 (tileOffset 1 role)) (query,reversed) element.val=
        .ok (query,
          [⟨.asynchronous ((geometry params).threadId thread) state.instruction 0 (2*element.val+2),
            .memory ⟨.gpuThread ((geometry params).threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩]::reversed):=by
  let zeros : EncodedScalar:=⟨(alternativeMap role).element.bytes,(alternativeMap role).element.bytes_positive,fun _=>.bits 0⟩
  obtain ⟨write,madeWrite⟩:=alternative_shared_access_exists thread 1 role element zeros rfl
  have logicalBound : (BitVec.ofNat 64 (tileOffset 1 role)).toNat+
      element.val*(alternativeMap role).element.bytes+(alternativeMap role).element.bytes≤2^64:=by
    simpa only [alternative_width] using (alternative_shared_bounds 1 role element).2.2
  have writeSpec : MachineState.makeMemoryAccess (memory params) ((geometry params).threadId thread)
      spec.destinationSpace ((alternativeMap role).sharedByte (BitVec.ofNat 64 (tileOffset 1 role)) element.val)
      zeros zeros.size=.ok write:=by rw [space];exact madeWrite
  exact ⟨write,MachineState.tmaElementStep_of_oob state (geometry params) thread (memory params) O spec
    (alternativeMap role) 16 0 (BitVec.ofNat 64 (tileOffset 1 role)) query reversed element.val write
    (alternative_later_oob role element) logicalBound writeSpec⟩

#print axioms alternative_shared_access_exists
#print axioms alternative_initial_element_exists
#print axioms alternative_later_element_exists
end HopperMatmul.DescriptorBootstrap
