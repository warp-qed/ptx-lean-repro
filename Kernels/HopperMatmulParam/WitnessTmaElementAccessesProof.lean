import Kernels.HopperMatmulParam.WitnessElementFoldFactsProof
import Kernels.HopperMatmulParam.WitnessTmaHalfProof
import Kernels.HopperMatmulParam.TmaElementValueBaseProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- A notation for the actual two-event result, never an added graph event. -/
theorem a_tma_element_with_accesses (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (O : Oracle)
    (spec : Tma2DInstruction) (space : spec.destinationSpace=.sharedCTA)
    (slice : Fin p.slices.toNat) (stage : Fin 2) (element : Fin 1024)
    (query : Nat) (reversed : List (List (Event SymbolicByte)))
    (payload : EncodedScalar) (two : payload.size=2)
    (answer : O query=.bytes payload.size payload.bytes) :
    ∃ (read write : MemoryAccess SymbolicByte),
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
        (BitVec.ofNat 64 (p.a.toNat+2*((element.val/16)*inner p+16*slice.val+element.val%16)))
        payload payload.size=.ok read ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) spec.destinationSpace
        ((aMap p).sharedByte (descriptorDecodeBytes (aBufferStart stage)) element.val)
        payload payload.size=.ok write ∧
      state.tmaElementStep (geometry p) thread (memory p initial) O spec (aMap p)
        (16*(slice.val:Int)) 0 (descriptorDecodeBytes (aBufferStart stage))
        (query,reversed) element.val=
        .ok (query+1,tmaPiece p thread state element.val read write::reversed) := by
  let row : Fin 64:=⟨element.val/16,by have h:=element.isLt;omega⟩
  let k : Fin 16:=⟨element.val%16,Nat.mod_lt _ (by decide)⟩
  let reduction:=tileReductionIndex p slice.val slice.isLt k
  let source:=p.a.toNat+2*(row.val*inner p+reduction.val)
  have cellBound:=matrix_cell_bound 64 (inner p) row reduction
  have noWrap:=pre.noWrap .a
  change p.a.toNat+2*(64*inner p)≤2^64 at noWrap
  have sourceBound : source+2≤2^64:=by dsimp only [source];omega
  have sourceHere : (aMap p).sourceByte (16*(slice.val:Int)) 0
      (element.val%(aMap p).boxWidth) (element.val/(aMap p).boxWidth)=some source := by
    exact a_source_element p initial a b pre slice.val slice.isLt row k
  have logicalBound :
      (descriptorDecodeBytes (aBufferStart stage)).toNat+element.val*2+2≤2^64:=by
    have elementBound:=element.isLt
    fin_cases stage <;> norm_num [a_buffer_start_bytes] <;> omega
  obtain ⟨read,madeRead⟩:=a_source_access_exists p initial a b pre thread row reduction payload two
  obtain ⟨write,madeWrite⟩:=a_shared_access_exists p initial thread stage element payload two
  have madeWriteSpec : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
      spec.destinationSpace ((aMap p).sharedByte (descriptorDecodeBytes (aBufferStart stage)) element.val)
      payload payload.size=.ok write:=by rw [space];exact madeWrite
  refine ⟨read,write,?_,madeWriteSpec,?_⟩
  · simpa [row,k,reduction,tileReductionIndex,Nat.add_assoc] using madeRead
  · exact actual_half_tma_element p initial thread state O spec (aMap p) (16*(slice.val:Int)) 0
      (descriptorDecodeBytes (aBufferStart stage)) query reversed element.val source payload read write
      rfl two sourceHere sourceBound logicalBound answer
        (buffer_input_is_ordinary p initial a b pre thread .a (by decide)
          (2*(row.val*inner p+reduction.val)) (by change 2*(row.val*inner p+reduction.val)<2*(64*inner p);omega))
        madeRead madeWriteSpec
  
#print axioms a_tma_element_with_accesses

theorem b_tma_element_with_accesses (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (O : Oracle)
    (spec : Tma2DInstruction) (space : spec.destinationSpace=.sharedCTA)
    (slice : Fin p.slices.toNat) (stage : Fin 2) (element : Fin 128)
    (query : Nat) (reversed : List (List (Event SymbolicByte)))
    (payload : EncodedScalar) (two : payload.size=2)
    (answer : O query=.bytes payload.size payload.bytes) :
    ∃ (read write : MemoryAccess SymbolicByte),
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
        (BitVec.ofNat 64 (p.b.toNat+2*((element.val/16)*inner p+16*slice.val+element.val%16)))
        payload payload.size=.ok read ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) spec.destinationSpace
        ((bMap p).sharedByte (descriptorDecodeBytes (bBufferStart stage)) element.val)
        payload payload.size=.ok write ∧
      state.tmaElementStep (geometry p) thread (memory p initial) O spec (bMap p)
        (16*(slice.val:Int)) 0 (descriptorDecodeBytes (bBufferStart stage))
        (query,reversed) element.val=
        .ok (query+1,tmaPiece p thread state element.val read write::reversed) := by
  let row : Fin 8:=⟨element.val/16,by have h:=element.isLt;omega⟩
  let k : Fin 16:=⟨element.val%16,Nat.mod_lt _ (by decide)⟩
  let reduction:=tileReductionIndex p slice.val slice.isLt k
  let source:=p.b.toNat+2*(row.val*inner p+reduction.val)
  have cellBound:=matrix_cell_bound 8 (inner p) row reduction
  have noWrap:=pre.noWrap .b
  change p.b.toNat+2*(inner p*8)≤2^64 at noWrap
  have sourceBound : source+2≤2^64:=by dsimp only [source];omega
  have sourceHere : (bMap p).sourceByte (16*(slice.val:Int)) 0
      (element.val%(bMap p).boxWidth) (element.val/(bMap p).boxWidth)=some source := by
    exact b_source_element p initial a b pre slice.val slice.isLt row k
  have logicalBound :
      (descriptorDecodeBytes (bBufferStart stage)).toNat+element.val*2+2≤2^64:=by
    have elementBound:=element.isLt
    fin_cases stage <;> norm_num [b_buffer_start_bytes] <;> omega
  obtain ⟨read,madeRead⟩:=b_source_access_exists p initial a b pre thread reduction row payload two
  obtain ⟨write,madeWrite⟩:=b_shared_access_exists p initial thread stage element payload two
  have madeWriteSpec : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
      spec.destinationSpace ((bMap p).sharedByte (descriptorDecodeBytes (bBufferStart stage)) element.val)
      payload payload.size=.ok write:=by rw [space];exact madeWrite
  refine ⟨read,write,?_,madeWriteSpec,?_⟩
  · simpa [row,k,reduction,tileReductionIndex,Nat.add_assoc] using madeRead
  · exact actual_half_tma_element p initial thread state O spec (bMap p) (16*(slice.val:Int)) 0
      (descriptorDecodeBytes (bBufferStart stage)) query reversed element.val source payload read write
      rfl two sourceHere sourceBound logicalBound answer
        (buffer_input_is_ordinary p initial a b pre thread .b (by decide)
          (2*(row.val*inner p+reduction.val)) (by change 2*(row.val*inner p+reduction.val)<2*(inner p*8);omega))
        madeRead madeWriteSpec
  
#print axioms b_tma_element_with_accesses

end HopperMatmulParam.Witness
