import Kernels.AmpereTiledMatmul.NativeWitnessProgramRankFrameProof
import Kernels.AmpereTiledMatmul.WitnessCopyDataRankProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem actual_async_effect_key_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (issue effect : Nat)
    (effectOf : ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).asyncEffectOf issue effect) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) issue<
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) effect := by
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=e.toGraph rf co sc
  have originalEffect:=effectOf
  obtain ⟨point,record,oldEvent,issued,_,_⟩:=effectOf
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre larger extension domain bytes rf co sc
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

theorem actual_copy_read_write_key_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat)
    (ordered : ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).copyReadWriteOrder first second) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) first<
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) second := by
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=e.toGraph rf co sc
  change g.copyReadWriteOrder first second at ordered
  obtain ⟨issue,point,record,readOperation,writeOperation,issued,_,readEffect,writeEffect,_,
    readHere,readSome,writeHere,writeSome⟩:=ordered
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre larger extension domain bytes rf co sc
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

#print axioms actual_async_effect_key_forward
#print axioms actual_copy_read_write_key_forward
end AmpereTiledMatmul.NativeWitness
