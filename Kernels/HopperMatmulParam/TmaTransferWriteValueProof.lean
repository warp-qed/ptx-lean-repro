import Kernels.HopperMatmulParam.TmaElementWriteValueProof
import Common.Proof.Execution.Collectives.TmaElementReachabilityRules
import Kernels.HopperMatmulParam.FixedTransferInputProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem TmaTransfer.a_element_values_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (transfer : TmaTransfer p initial thread (e.execution.oracle thread) spec state next)
    (slice : Nat) (sliceBound : slice<p.slices.toNat) (coordinate : BitVec 32)
    (knownMap : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 0))
    (knownX : (state.operand (geometry p) thread spec.x >>= MachineState.bits 32)=.ok coordinate)
    (knownY : (state.operand (geometry p) thread spec.y >>= MachineState.bits 32)=.ok 0)
    (signed : coordinate.toInt=16*(slice:Int))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    ∃ destination,
      state.memoryPointer (geometry p) thread spec.destination=.ok destination ∧
      ∀ (row : Fin 64) (k : Fin 16),
        ∃ (payload : EncodedScalar) (write : MemoryAccess SymbolicByte) (writeSize : write.footprint.size=2),
          payload.size=2 ∧
          MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) spec.destinationSpace
            ((aMap p).sharedByte destination (row.val*16+k.val)) payload payload.size=.ok write ∧
          (⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*(row.val*16+k.val)+2),
            .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩ : Event SymbolicByte)∈next.events ∧
          ∀ i : Fin write.footprint.size,write.payload i=realBytes .f16 (a row (tileReductionIndex p slice sliceBound k)) (i.cast writeSize) := by
  obtain ⟨x,y,destination,barrier,descriptor,effects,query,xRead,yRead,
    destinationRead,barrierRead,descriptorRead,elements,events,nextQuery⟩:=
    transfer.fixed_descriptor_data p initial a b pre thread (e.execution.oracle thread)
      spec state next 0 knownMap
  change state.tma2DElements (geometry p) thread (memory p initial) (e.execution.oracle thread)
    spec (aMap p) x.toInt y.toInt destination state.query=.ok (query,effects) at elements
  have xEq:=Except.ok.inj (xRead.symm.trans knownX)
  subst x
  have yEq:=Except.ok.inj (yRead.symm.trans knownY)
  subst y
  change state.tma2DElements (geometry p) thread (memory p initial) (e.execution.oracle thread)
    spec (aMap p) coordinate.toInt 0 destination state.query=.ok (query,effects) at elements
  rw [signed] at elements
  have effectsInNext : effects⊆next.events:=by
    intro event member
    rw [events]
    simp only [tma2DEvents,List.mem_append]
    exact Or.inr (Or.inl (Or.inr member))
  refine ⟨destination,destinationRead,?_⟩
  intro row k
  have elementBound : (row.val*16+k.val)<(aMap p).elements:=by
    simp only [aMap,tileMap,TensorMap2D.elements,TensorMap2D.rows]
    norm_num
    omega
  obtain ⟨q,reversed,n,piece,step,inEffects⟩:=
    MachineState.tma2DElements_has_actual_element state (geometry p) thread (memory p initial) (e.execution.oracle thread)
      spec (aMap p) (16*(slice:Int)) 0 destination query effects elements (row.val*16+k.val) elementBound
  have pieceInThread : piece⊆e.execution.threadEvents thread:=
    fun _ member=>inThread (effectsInNext (inEffects member))
  obtain ⟨payload,read,write,writeSize,oracle,two,madeRead,madeWrite,queries,pieceEq,writeValue⟩:=
    actual_tma_a_element_write_value_of_enabled_laws p profile initial a b pre e admission complete w laws
      thread state spec slice sliceBound row k destination q n reversed piece step pieceInThread
  refine ⟨payload,write,writeSize,two,madeWrite,?_,writeValue⟩
  apply effectsInNext
  apply inEffects
  rw [pieceEq]
  simp

theorem TmaTransfer.b_element_values_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (transfer : TmaTransfer p initial thread (e.execution.oracle thread) spec state next)
    (slice : Nat) (sliceBound : slice<p.slices.toNat) (coordinate : BitVec 32)
    (knownMap : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 128))
    (knownX : (state.operand (geometry p) thread spec.x >>= MachineState.bits 32)=.ok coordinate)
    (knownY : (state.operand (geometry p) thread spec.y >>= MachineState.bits 32)=.ok 0)
    (signed : coordinate.toInt=16*(slice:Int))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    ∃ destination,
      state.memoryPointer (geometry p) thread spec.destination=.ok destination ∧
      ∀ (column : Fin 8) (k : Fin 16),
        ∃ (payload : EncodedScalar) (write : MemoryAccess SymbolicByte) (writeSize : write.footprint.size=2),
          payload.size=2 ∧
          MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) spec.destinationSpace
            ((bMap p).sharedByte destination (column.val*16+k.val)) payload payload.size=.ok write ∧
          (⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*(column.val*16+k.val)+2),
            .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩ : Event SymbolicByte)∈next.events ∧
          ∀ i : Fin write.footprint.size,write.payload i=realBytes .f16 (b (tileReductionIndex p slice sliceBound k) column) (i.cast writeSize) := by
  obtain ⟨x,y,destination,barrier,descriptor,effects,query,xRead,yRead,
    destinationRead,barrierRead,descriptorRead,elements,events,nextQuery⟩:=
    transfer.fixed_descriptor_data p initial a b pre thread (e.execution.oracle thread)
      spec state next 1 knownMap
  change state.tma2DElements (geometry p) thread (memory p initial) (e.execution.oracle thread)
    spec (bMap p) x.toInt y.toInt destination state.query=.ok (query,effects) at elements
  have xEq:=Except.ok.inj (xRead.symm.trans knownX)
  subst x
  have yEq:=Except.ok.inj (yRead.symm.trans knownY)
  subst y
  change state.tma2DElements (geometry p) thread (memory p initial) (e.execution.oracle thread)
    spec (bMap p) coordinate.toInt 0 destination state.query=.ok (query,effects) at elements
  rw [signed] at elements
  have effectsInNext : effects⊆next.events:=by
    intro event member
    rw [events]
    simp only [tma2DEvents,List.mem_append]
    exact Or.inr (Or.inl (Or.inr member))
  refine ⟨destination,destinationRead,?_⟩
  intro column k
  have elementBound : (column.val*16+k.val)<(bMap p).elements:=by
    simp only [bMap,tileMap,TensorMap2D.elements,TensorMap2D.rows]
    norm_num
    omega
  obtain ⟨q,reversed,n,piece,step,inEffects⟩:=
    MachineState.tma2DElements_has_actual_element state (geometry p) thread (memory p initial) (e.execution.oracle thread)
      spec (bMap p) (16*(slice:Int)) 0 destination query effects elements (column.val*16+k.val) elementBound
  have pieceInThread : piece⊆e.execution.threadEvents thread:=
    fun _ member=>inThread (effectsInNext (inEffects member))
  obtain ⟨payload,read,write,writeSize,oracle,two,madeRead,madeWrite,queries,pieceEq,writeValue⟩:=
    actual_tma_b_element_write_value_of_enabled_laws p profile initial a b pre e admission complete w laws
      thread state spec slice sliceBound column k destination q n reversed piece step pieceInThread
  refine ⟨payload,write,writeSize,two,madeWrite,?_,writeValue⟩
  apply effectsInNext
  apply inEffects
  rw [pieceEq]
  simp

#print axioms TmaTransfer.a_element_values_of_enabled_laws
#print axioms TmaTransfer.b_element_values_of_enabled_laws
end HopperMatmulParam
