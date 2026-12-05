import Kernels.AmpereTiledMatmul.WitnessCompletionRankProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem effect_origin_of_issue (g : ExecutionGraph SymbolicByte) (issue effect : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord)
    (issued : g.asyncIssue? issue=some (point,record)) (effectOf : g.asyncEffectOf issue effect) :
    ∃ event issuer clock agent slot,g.event? effect=some event ∧
      event.origin=.asynchronous issuer clock agent slot ∧ record.identity=⟨issuer,clock,agent⟩ := by
  obtain ⟨peerPoint,peerRecord,event,peerIssued,actual,identity⟩:=effectOf
  have recordEq : peerRecord=record:=congrArg Prod.snd (Option.some.inj (peerIssued.symm.trans issued))
  rw [recordEq] at identity
  cases origin : event.origin with
  | program p=>simp [EventOrigin.asyncIdentity?,origin] at identity
  | observer launch address=>simp [EventOrigin.asyncIdentity?,origin] at identity
  | boundary launch=>simp [EventOrigin.asyncIdentity?,origin] at identity
  | asynchronous issuer clock agent slot=>
    have same : some (⟨issuer,clock,agent⟩ : AsyncIdentity)=some record.identity:=by
      simpa only [origin,EventOrigin.asyncIdentity?] using identity
    exact ⟨event,issuer,clock,agent,slot,actual,origin,(Option.some.inj same).symm⟩

theorem observed_async_effect_key_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (issue effect : Nat)
    (effectOf : ((observed p profile initial a b pre).toGraph rf co sc).asyncEffectOf issue effect) :
    witnessEventKey p (observed p profile initial a b pre) issue<
      witnessEventKey p (observed p profile initial a b pre) effect := by
  let e:=observed p profile initial a b pre
  let g:=e.toGraph rf co sc
  have originalEffect:=effectOf
  obtain ⟨point,record,oldEvent,issued,_,_⟩:=effectOf
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre rf co sc
  have shape:=SourceGraphForms.issue_shape g forms issue point record issued
  obtain ⟨event,issuer,clock,agent,slot,actual,origin,identity⟩:=
    effect_origin_of_issue g issue effect point record issued originalEffect
  have clockEq : clock=point.instruction:=
    congrArg AsyncIdentity.instruction (identity.symm.trans shape.2.1)
  have rankLess : 16*(point.instruction+1)+point.phase<16*(clock+1)+slot+1:=by
    rw [shape.2.2.2,clockEq]
    omega
  have pointHere:=g.async_issue_program_point issue point record issued
  rw [witness_key_program p e rf co sc issue point pointHere,
    witness_key_asynchronous p e rf co sc effect event issuer clock agent slot actual origin]
  exact key_block_strict e.events.length issue effect _ _
    (program_event_id_bound g issue point pointHere) rankLess

theorem observed_copy_read_write_key_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat)
    (ordered : ((observed p profile initial a b pre).toGraph rf co sc).copyReadWriteOrder first second) :
    witnessEventKey p (observed p profile initial a b pre) first<
      witnessEventKey p (observed p profile initial a b pre) second := by
  let e:=observed p profile initial a b pre
  let g:=e.toGraph rf co sc
  change g.copyReadWriteOrder first second at ordered
  obtain ⟨issue,point,record,readOperation,writeOperation,issued,_,readEffect,writeEffect,_,
    readHere,readSome,writeHere,writeSome⟩:=ordered
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre rf co sc
  obtain ⟨readEvent,readIssuer,readClock,readAgent,readSlot,readActual,readOrigin,readIdentity⟩:=
    effect_origin_of_issue g issue first point record issued readEffect
  obtain ⟨writeEvent,writeIssuer,writeClock,writeAgent,writeSlot,writeActual,writeOrigin,writeIdentity⟩:=
    effect_origin_of_issue g issue second point record issued writeEffect
  have readMemory : readEvent.memory?=some readOperation:=by
    simpa only [ExecutionGraph.memory?,readActual,Option.bind_some] using readHere
  have writeMemory : writeEvent.memory?=some writeOperation:=by
    simpa only [ExecutionGraph.memory?,writeActual,Option.bind_some] using writeHere
  have readShape:=SourceGraphForms.async_memory_shape g forms first readEvent readOperation
    readIssuer readClock readAgent readSlot readActual readMemory readOrigin
  have writeShape:=SourceGraphForms.async_memory_shape g forms second writeEvent writeOperation
    writeIssuer writeClock writeAgent writeSlot writeActual writeMemory writeOrigin
  have readSlotZero : readSlot=0:=by
    rcases readShape.2 with load|store
    · exact load.2.2
    · rw [store.2.1] at readSome
      cases readSome
  have writeSlotOne : writeSlot=1:=by
    rcases writeShape.2 with load|store
    · rw [load.2.1] at writeSome
      cases writeSome
    · exact store.2.2
  have clockEq : readClock=writeClock:=
    congrArg AsyncIdentity.instruction (readIdentity.symm.trans writeIdentity)
  have rankLess : 16*(readClock+1)+readSlot+1<16*(writeClock+1)+writeSlot+1:=by
    rw [clockEq,readSlotZero,writeSlotOne]
    omega
  rw [witness_key_asynchronous p e rf co sc first readEvent readIssuer readClock readAgent readSlot readActual readOrigin,
    witness_key_asynchronous p e rf co sc second writeEvent writeIssuer writeClock writeAgent writeSlot writeActual writeOrigin]
  exact key_block_strict e.events.length first second _ _ (event_id_bound g first readEvent readActual) rankLess

#print axioms observed_async_effect_key_forward
#print axioms observed_copy_read_write_key_forward
end AmpereTiledMatmul.Witness
