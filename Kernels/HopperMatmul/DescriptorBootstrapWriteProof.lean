import Kernels.HopperMatmul.DescriptorBootstrapExecutionProof
import Common.PTX.TmaElementReachabilityRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- A write actually emitted by the second A prefill,not a separately
invented footprint. No consistency or noncausality is assumed or concluded. -/
theorem alternative_A1_write_member
    (thread : ThreadCoord (geometry params)) (tail : Oracle) (state next : MachineState)
    (transfer : TmaTransfer params thread (alternativePrefillOracle tail) (initialTmaSpec 1 0) state next)
    (query : state.query=578) :
    ∃ access : MemoryAccess SymbolicByte,
      access.footprint.space=.shared ((geometry params).threadId thread).cta ∧
      access.footprint.base=4096 ∧ access.footprint.size=4 ∧
      (⟨.asynchronous ((geometry params).threadId thread) state.instruction 0 1026,
        .memory ⟨.gpuThread ((geometry params).threadId thread),.store,⟨.weak,none,.async⟩,none,some access⟩⟩ :
        Event SymbolicByte)∈next.events:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,nextQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,elementData,events,queries⟩:=transfer.data
  have mapAnswer : alternativePrefillOracle tail state.query=.tensorMap2D (alternativeMap 0):=by
    rw [query]
    exact alternative_prefill_map tail 1 0
  have expectedMap : MachineState.readTensorMap2D (alternativePrefillOracle tail) state.query=.ok (alternativeMap 0):=by
    simp only [MachineState.readTensorMap2D,mapAnswer]
  have mapEq : map=alternativeMap 0:=Except.ok.inj (mapRead.symm.trans expectedMap)
  subst map
  have xEq : x=(16:BitVec 32):=by
    simpa [initialTmaSpec,MachineState.operand,MachineState.bits,bind,pure,Except.bind,Except.pure] using xRead.symm
  have yEq : y=(0:BitVec 32):=by
    simpa [initialTmaSpec,MachineState.operand,MachineState.bits,bind,pure,Except.bind,Except.pure] using yRead.symm
  have expectedDestination:=(initial_tma_coordinates params thread state 1 0).2.2
  have destinationEq : destination=BitVec.ofNat 64 (tileOffset 1 0):=
    Except.ok.inj (destinationRead.symm.trans expectedDestination)
  subst x
  subst y
  subst destination
  have actualElements : state.tma2DElements (geometry params) thread (memory params) (alternativePrefillOracle tail)
      (initialTmaSpec 1 0) (alternativeMap 0) 16 0 (BitVec.ofNat 64 (tileOffset 1 0))=
      .ok (nextQuery,effects):=by simpa using elementData
  obtain ⟨q,reversed,n,piece,step,retained⟩:=MachineState.tma2DElements_has_actual_element state
    (geometry params) thread (memory params) (alternativePrefillOracle tail) (initialTmaSpec 1 0)
    (alternativeMap 0) 16 0 (BitVec.ofNat 64 (tileOffset 1 0)) nextQuery effects actualElements 512 (by decide)
  have oob : (alternativeMap 0).sourceByte 16 0 (512%(alternativeMap 0).boxWidth)
      (512/(alternativeMap 0).boxWidth)=none:=by decide
  obtain ⟨access,made,querySame,pieces⟩:=MachineState.tmaElementStep_oob_provenance state
    (geometry params) thread (memory params) (alternativePrefillOracle tail) (initialTmaSpec 1 0)
    (alternativeMap 0) 16 0 (BitVec.ofNat 64 (tileOffset 1 0)) q n 512 reversed (piece::reversed) oob step
  let event : Event SymbolicByte:=
    ⟨.asynchronous ((geometry params).threadId thread) state.instruction 0 1026,
      .memory ⟨.gpuThread ((geometry params).threadId thread),.store,⟨.weak,none,.async⟩,none,some access⟩⟩
  have pieceEq : piece=[event]:=(List.cons.inj pieces).1
  have eventInEffects : event∈effects:=retained (by rw [pieceEq];simp)
  have raw : (alternativeMap 0).sharedByte (BitVec.ofNat 64 (tileOffset 1 0)) 512=4096:=by decide
  obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,rest⟩:=MachineState.makeMemoryAccess_sound
    (memory params) ((geometry params).threadId thread) .sharedCTA
    ((alternativeMap 0).sharedByte (BitVec.ofNat 64 (tileOffset 1 0)) 512)
    ⟨(alternativeMap 0).element.bytes,(alternativeMap 0).element.bytes_positive,fun _=>.bits 0⟩
    (alternativeMap 0).element.bytes access made
  rw [raw] at resolved
  change some (⟨.shared ((geometry params).threadId thread).cta,(4096:BitVec 64)⟩ : ByteAddress)=some address at resolved
  have addressEq:=Option.some.inj resolved
  refine ⟨access,spaceEq.trans (congrArg ByteAddress.space addressEq.symm),
    baseEq.trans (congrArg ByteAddress.offset addressEq.symm),sizeEq,?_⟩
  change event∈next.events
  rw [events]
  apply List.mem_append_right
  change event∈([_,_,_]++effects)++[_]
  exact List.mem_append_left _ (List.mem_append_right _ eventInEffects)

#print axioms alternative_A1_write_member
end HopperMatmul.DescriptorBootstrap
