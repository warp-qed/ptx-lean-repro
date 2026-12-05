import Kernels.HopperMatmul.DescriptorBootstrapCompletionProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Actual element512 for any Oracle returning this map at the real query.
The map premise is evaluator evidence,not a strengthened kernel Pre. -/
theorem alternative_A1_write_member_of_map
    (thread : ThreadCoord (geometry params)) (O : Oracle) (state next : MachineState)
    (transfer : TmaTransfer params thread O (initialTmaSpec 1 0) state next)
    (knownMap : MachineState.readTensorMap2D O state.query=.ok (alternativeMap 0)) :
    ∃ access : MemoryAccess SymbolicByte,
      access.footprint.space=.shared ((geometry params).threadId thread).cta ∧
      access.footprint.base=4096 ∧ access.footprint.size=4 ∧
      (⟨.asynchronous ((geometry params).threadId thread) state.instruction 0 1026,
        .memory ⟨.gpuThread ((geometry params).threadId thread),.store,⟨.weak,none,.async⟩,none,some access⟩⟩ :
        Event SymbolicByte)∈next.events:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,nextQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,elementData,events,queries⟩:=transfer.data
  have mapEq : map=alternativeMap 0:=Except.ok.inj (mapRead.symm.trans knownMap)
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
  have actualElements : state.tma2DElements (geometry params) thread (memory params) O
      (initialTmaSpec 1 0) (alternativeMap 0) 16 0 (BitVec.ofNat 64 (tileOffset 1 0))=
      .ok (nextQuery,effects):=by simpa using elementData
  obtain ⟨q,reversed,n,piece,step,retained⟩:=MachineState.tma2DElements_has_actual_element state
    (geometry params) thread (memory params) O (initialTmaSpec 1 0)
    (alternativeMap 0) 16 0 (BitVec.ofNat 64 (tileOffset 1 0)) nextQuery effects actualElements 512 (by decide)
  have oob : (alternativeMap 0).sourceByte 16 0 (512%(alternativeMap 0).boxWidth)
      (512/(alternativeMap 0).boxWidth)=none:=by decide
  obtain ⟨access,made,querySame,pieces⟩:=MachineState.tmaElementStep_oob_provenance state
    (geometry params) thread (memory params) O (initialTmaSpec 1 0)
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


/-- Tie the actual conflicting write to this copy's own real issue in the
SAME graph. No phase or synchronization is selected here. -/
theorem A1CompletionEvidence.owned_write {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    (evidence : A1CompletionEvidence e w) :
    ∃ (id : Nat) (access : MemoryAccess SymbolicByte),
      access.footprint.space=.shared ((geometry params).threadId (coord params 0)).cta ∧
      access.footprint.base=4096 ∧ access.footprint.size=4 ∧
      (w.graph e).event? id=some
        ⟨.asynchronous ((geometry params).threadId (coord params 0)) evidence.state.instruction 0 1026,
          .memory ⟨.gpuThread ((geometry params).threadId (coord params 0)),.store,
            ⟨.weak,none,.async⟩,none,some access⟩⟩ ∧
      (w.graph e).asyncEffectOf evidence.issue id:=by
  obtain ⟨access,space,base,size,member⟩:=alternative_A1_write_member_of_map (coord params 0)
    (e.execution.oracle (coord params 0)) evidence.state evidence.next evidence.transfer evidence.mapRead
  let event : Event SymbolicByte:=
    ⟨.asynchronous ((geometry params).threadId (coord params 0)) evidence.state.instruction 0 1026,
      .memory ⟨.gpuThread ((geometry params).threadId (coord params 0)),.store,⟨.weak,none,.async⟩,none,some access⟩⟩
  change event∈evidence.next.events at member
  have raw : event∈e.execution.events:=(e.execution.event_mem _).mpr ⟨coord params 0,evidence.retained member⟩
  have observed : event∈e.events:=by
    simp only [ObservedExecution.events]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ raw))
  obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp observed
  exact ⟨id,access,space,base,size,here,_,_,_,evidence.issueHere,here,rfl⟩

/-- Reuse the existing generic identity/group exclusion for this actual
source effect. A descriptor bulk-group wait cannot complete the data copy. -/
theorem A1CompletionEvidence.owned_write_not_group_completed
    {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    (evidence : A1CompletionEvidence e w) (rules : (w.graph e).AsyncIdentityRules) :
    ∃ (id : Nat) (access : MemoryAccess SymbolicByte),
      access.footprint.space=.shared ((geometry params).threadId (coord params 0)).cta ∧
      access.footprint.base=4096 ∧ access.footprint.size=4 ∧
      (w.graph e).event? id=some
        ⟨.asynchronous ((geometry params).threadId (coord params 0)) evidence.state.instruction 0 1026,
          .memory ⟨.gpuThread ((geometry params).threadId (coord params 0)),.store,
            ⟨.weak,none,.async⟩,none,some access⟩⟩ ∧
      (w.graph e).asyncEffectOf evidence.issue id ∧
      ∀ wait,¬(w.graph e).groupCompletionOrder id wait:=by
  obtain ⟨id,access,space,base,size,here,owned⟩:=evidence.owned_write
  refine ⟨id,access,space,base,size,here,owned,?_⟩
  intro wait
  exact (w.graph e).mbarrier_effect_not_group_completed rules evidence.issue id wait _ _
    (objectAddress params (coord params 0) 1) 2240 evidence.issueHere rfl owned

#print axioms A1CompletionEvidence.owned_write_not_group_completed

#print axioms alternative_A1_write_member_of_map
#print axioms A1CompletionEvidence.owned_write
end HopperMatmul.DescriptorBootstrap
