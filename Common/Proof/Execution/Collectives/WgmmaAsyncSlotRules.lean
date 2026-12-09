import Common.Proof.Execution.Collectives.AsyncOriginSlotRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

private theorem slot_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (success : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value:=by
  cases input with
  | error fault=>cases success
  | ok result=>exact ⟨result,rfl,success⟩

/-- The real A reader emits either no asynchronous reads (register A) or
exactly eight distinct slots below 8 (shared A), independently of values. -/
theorem readWgmmaA_slot_frame (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs)
    (success : s.readWgmmaA geometry thread environment oracle spec=.ok result) :
    (result.events.map Event.origin).Nodup ∧
      ∀ origin∈result.events.map Event.origin,∃ slot,
        origin=.asynchronous (geometry.threadId thread) s.instruction 0 slot ∧ slot<8:=by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,readValues,success⟩:=slot_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    simp
  | shared descriptor transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,readOperand,success⟩:=slot_bind_success _ _ _ success
    obtain ⟨raw,readBits,success⟩:=slot_bind_success _ _ _ success
    obtain ⟨reads,readValues,success⟩:=slot_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    constructor
    · simp only [List.map_map,Function.comp_def,wgmmaReadEvent]
      apply (List.nodup_finRange 8).map
      intro first last equal
      exact Fin.ext (EventOrigin.asynchronous.inj equal).2.2.2
    · intro origin member
      obtain ⟨event,here,rfl⟩:=List.mem_map.mp member
      obtain ⟨index,here,rfl⟩:=List.mem_map.mp here
      exact ⟨index.val,rfl,index.isLt⟩

theorem WgmmaData.source_slot_identity {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (O : Oracle) (property : StateSourceSlotIdentity (geometry.threadId thread) s)
    (valid : data.Valid s next geometry thread environment O) : StateSourceSlotIdentity (geometry.threadId thread) next:=by
  refine ⟨data.source_identity s next geometry thread environment O property.1 valid,?_⟩
  have aFrame:=readWgmmaA_slot_frame s geometry thread environment O spec data.a valid.aInputs
  have aProjection : asyncOrigins data.a.events=data.a.events.map Event.origin:=by
    apply asyncOrigins_eq_map
    intro event member
    obtain ⟨slot,equal,bound⟩:=aFrame.2 event.origin (List.mem_map.mpr ⟨event,member,rfl⟩)
    rw [equal];rfl
  have bProjection : asyncOrigins (data.bEvents s geometry thread)=
      (List.finRange (spec.n.val+1)).map (fun i=>EventOrigin.asynchronous (geometry.threadId thread) s.instruction 0 (8+i.val)):=by
    simp only [WgmmaData.bEvents,asyncOrigins,List.filterMap_map,Function.comp_def,
      Event.asyncOrigin?,wgmmaReadEvent,List.filterMap_eq_map']
  have bUnique : ((List.finRange (spec.n.val+1)).map
      (fun i=>EventOrigin.asynchronous (geometry.threadId thread) s.instruction 0 (8+i.val))).Nodup:=by
    apply (List.nodup_finRange (spec.n.val+1)).map
    intro first last equal
    have slots:=(EventOrigin.asynchronous.inj equal).2.2.2
    exact Fin.ext (by omega)
  have freshProjection : asyncOrigins ([data.operation s geometry thread,WgmmaData.issue s geometry thread]++
      data.a.events++data.bEvents s geometry thread)=data.a.events.map Event.origin++
        (List.finRange (spec.n.val+1)).map
          (fun i=>EventOrigin.asynchronous (geometry.threadId thread) s.instruction 0 (8+i.val)):=by
    rw [asyncOrigins_append,asyncOrigins_append,aProjection,bProjection]
    simp only [asyncOrigins,List.filterMap_cons,List.filterMap_nil,
      Event.asyncOrigin?,WgmmaData.operation,WgmmaData.issue,List.nil_append]
  have freshUnique : (asyncOrigins ([data.operation s geometry thread,WgmmaData.issue s geometry thread]++
      data.a.events++data.bEvents s geometry thread)).Nodup:=by
    rw [freshProjection]
    apply List.nodup_append.mpr
    refine ⟨aFrame.1,bUnique,?_⟩
    intro first firstHere last lastHere equal
    obtain ⟨slot,origin,bound⟩:=aFrame.2 first firstHere
    obtain ⟨index,here,source⟩:=List.mem_map.mp lastHere
    have slots:=(EventOrigin.asynchronous.inj (origin.symm.trans (equal.trans source.symm))).2.2.2
    omega
  rw [valid.nextState,data.emitted_events]
  rw [List.append_assoc,List.append_assoc]
  apply asyncOrigins_nodup_append_at_state _ s _ property freshUnique
  intro origin member
  rw [freshProjection] at member
  rcases List.mem_append.mp member with aRead | bRead
  · obtain ⟨slot,equal,bound⟩:=aFrame.2 origin aRead
    exact ⟨_,0,slot,equal⟩
  · obtain ⟨index,here,equal⟩:=List.mem_map.mp bRead
    exact ⟨_,0,8+index.val,equal.symm⟩

#print axioms readWgmmaA_slot_frame
#print axioms WgmmaData.source_slot_identity
end PTX.Model.MachineState
