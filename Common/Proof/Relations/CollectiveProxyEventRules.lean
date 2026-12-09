import Common.Proof.Relations.DataProxyEventRules
import Common.Proof.Execution.Collectives.CollectiveMemoryEventInvariantRules
import Common.Proof.Execution.Collectives.BulkUnifiedFrameRules

namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private theorem bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (success : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases success
  | ok result=>exact ⟨result,rfl,success⟩

theorem evalLdMatrix_no_new_proxy_fences
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : LdMatrixInstruction)
    (success : s.evalLdMatrix geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  obtain ⟨data,valid⟩:=evalLdMatrix_data_provenance s next geometry thread environment oracle spec success
  apply proxy_fence_events_of_nonproxy_append _ _
    ([data.controlEvent s geometry thread]++
      (List.finRange (2*spec.count.registers)).map (data.readEvent s geometry thread))
    (by rw [valid.nextState,data.emitted_events,List.append_assoc];rfl)
  intro event member
  simp only [List.cons_append,List.nil_append,List.mem_cons] at member
  rcases member with control | reading
  · subst event;rfl
  · obtain ⟨i,_,same⟩:=List.mem_map.mp reading
    subst event;rfl

theorem readWgmmaA_no_proxy_fences
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : WgmmaInstruction)
    (result : WgmmaAInputs)
    (success : s.readWgmmaA geometry thread environment oracle spec=.ok result) :
    ∀ event∈result.events,event.rawProxyFence?=none := by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,_,success⟩:=bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member;cases member
  | shared descriptor transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,_,success⟩:=bind_success _ _ _ success
    obtain ⟨raw,_,success⟩:=bind_success _ _ _ success
    obtain ⟨reads,_,success⟩:=bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member
    obtain ⟨i,_,same⟩:=List.mem_map.mp member
    subst event;rfl

theorem evalWgmma_no_new_proxy_fences
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : WgmmaInstruction)
    (success : s.evalWgmma geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  obtain ⟨data,valid⟩:=evalWgmma_data_provenance s next geometry thread environment oracle spec success
  apply proxy_fence_events_of_nonproxy_append _ _
    ([data.operation s geometry thread,WgmmaData.issue s geometry thread]++
      data.a.events++data.bEvents s geometry thread)
    (by rw [valid.nextState,data.emitted_events];simp only [List.append_assoc])
  intro event member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((control | issue) | aRead) | bRead
  · subst event;rfl
  · subst event;rfl
  · exact readWgmmaA_no_proxy_fences s geometry thread environment oracle spec data.a valid.aInputs event aRead
  · obtain ⟨i,_,same⟩:=List.mem_map.mp bRead
    subst event;rfl

theorem evalCpAsync_no_new_proxy_fences
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : CpAsyncInstruction)
    (success : s.evalCpAsync geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  obtain ⟨source,destination,count,read,write,query,_,_,_,_,_,frame,_⟩:=
    evalCpAsync_inputs_and_data_provenance s next geometry thread environment oracle spec success
  apply proxy_fence_events_of_nonproxy_append _ _ _ frame
  intro event member
  cases read <;>
    simp only [cpAsyncEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals repeat' first | (rcases member with member | member) | (subst event)
  all_goals rfl

theorem tma2DElements_no_proxy_fences
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (firstQuery query : Nat)
    (events : List (Event SymbolicByte))
    (success : s.tma2DElements geometry thread environment oracle spec map x y destination firstQuery=
      .ok (query,events)) :
    ∀ event∈events,event.rawProxyFence?=none := by
  intro event member
  obtain ⟨element,q,reversed,nextQuery,piece,_,step,inside⟩:=
    tma2DElements_event_provenance s geometry thread environment oracle spec map x y destination
      query events success event member
  cases source : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none=>
    obtain ⟨access,_,_,frame⟩:=tmaElementStep_oob_provenance s geometry thread environment oracle
      spec map x y destination q nextQuery element reversed (piece::reversed) source step
    have same:=(List.cons.inj frame).1
    rw [same] at inside
    rw [List.mem_singleton.mp inside]
    rfl
  | some address=>
    obtain ⟨payload,read,write,_,_,_,_,frame⟩:=tmaElementStep_inbounds_provenance
      s geometry thread environment oracle spec map x y destination q nextQuery element address
      reversed (piece::reversed) source step
    have same:=(List.cons.inj frame).1
    rw [same] at inside
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with first | last
    · subst event;rfl
    · subst event;rfl

theorem evalTma2D_no_new_proxy_fences
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (success : s.evalTma2D geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstQuery,
    _,descriptorOK,effectsOK,frame,_⟩:=
    evalTma2D_event_provenance s next geometry thread environment oracle spec success
  apply proxy_fence_events_of_nonproxy_append _ _ _ frame
  intro event member
  simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((issue | descriptorIssue | descriptorEvent) | effect) | completion
  · subst event;rfl
  · subst event;rfl
  · subst event
    obtain ⟨raw,access,_,_,shape⟩:=
      tensorMapRead_event_provenance s geometry thread environment spec map descriptor descriptorOK
    rw [shape];rfl
  · exact tma2DElements_no_proxy_fences s geometry thread environment oracle spec map x y destination
      firstQuery query effects effectsOK event effect
  · subst event;rfl

theorem evalBulkCopy_no_new_proxy_fences
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : BulkCopyInstruction)
    (success : s.evalBulkCopy geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  have fromEffects (source destination : BitVec 64) (chunks query : Nat)
      (effects : List (Event SymbolicByte))
      (copy : s.bulkCopyChunks geometry thread environment oracle spec source destination chunks=.ok (query,effects)) :
      ∀ event∈effects,event.rawProxyFence?=none := by
    intro event member
    obtain ⟨chunk,firstQuery,piece,_,pieceOK,inside⟩:=
      bulkCopyChunks_effect_provenance s geometry thread environment oracle spec
        source destination chunks query effects copy event member
    obtain ⟨payload,read,write,_,_,_,_,_,_,_,frame⟩:=
      bulkCopyChunk_data_provenance s geometry thread environment oracle spec
        source destination chunk firstQuery piece pieceOK
    rw [frame] at inside
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with first | last
    · subst event;rfl
    · subst event;rfl
  by_cases outgoing : spec.route=.ctaToGlobal
  · obtain ⟨size,source,destination,effects,query,_,copy,frame,_⟩:=
      evalBulkCopy_outgoing_event_provenance s next geometry thread environment oracle spec outgoing success
    apply proxy_fence_events_of_nonproxy_append _ _
      ([⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
        .asyncIssue ⟨⟨geometry.threadId thread,s.instruction,0⟩,.group .bulkCopy⟩⟩]++effects)
      (by simpa only [List.append_assoc] using frame)
    intro event member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with issue | effect
    · subst event;rfl
    · exact fromEffects source destination (size/16) query effects copy event effect
  · obtain ⟨size,source,destination,effects,barrier,query,_,copy,frame,_⟩:=
      evalBulkCopy_incoming_event_provenance s next geometry thread environment oracle spec outgoing success
    apply proxy_fence_events_of_nonproxy_append _ _
      ([⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
        .asyncIssue ⟨⟨geometry.threadId thread,s.instruction,0⟩,.mbarrier barrier size⟩⟩]++effects++
        [⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*(size/16)),
          .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx size) none⟩⟩])
      (by simpa only [List.append_assoc] using frame)
    intro event member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with (issue | effect) | completion
    · subst event;rfl
    · exact fromEffects source destination (size/16) query effects copy event effect
    · subst event;rfl

#print axioms evalWgmma_no_new_proxy_fences
#print axioms evalTma2D_no_new_proxy_fences
#print axioms evalCpAsync_no_new_proxy_fences
#print axioms evalBulkCopy_no_new_proxy_fences
end PTX.Model.MachineState
