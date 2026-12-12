import Kernels.AmpereTiledMatmul.NativeWitnessAsyncProtocolFrameProof
import Kernels.AmpereTiledMatmul.NativeWitnessProgramRfFrameProof
import Kernels.AmpereTiledMatmul.WitnessCompletionRankProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop) (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (sc : Rel Nat)

/-- Additional observations never move a real program/API event outside the
unchanged prefix. No consistency premise is used. -/
theorem native_event_in_core (id : Nat) (event : Event SymbolicByte)
    (found : ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).event? id=some event)
    (native : ∀ launch address,event.origin≠.observer launch address) :
    id<(coreEvents p profile initial a b pre larger).length := by
  by_contra outside
  have here : (observed p profile initial a b pre larger domain bytes).events[id]?=some event:=found
  rw [observed_events_eq,List.getElem?_append_right (by omega)] at here
  have member:=List.mem_of_getElem? here
  obtain ⟨site,_,same⟩:=List.mem_map.mp member
  subst event
  exact native p.launch site.address rfl

theorem program_point_in_core (id : Nat) (point : ProgramPoint)
    (found : ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).programPoint id=some point) :
    id<(coreEvents p profile initial a b pre larger).length := by
  let g:=(observed p profile initial a b pre larger domain bytes).toGraph rf co sc
  change g.programPoint id=some point at found
  cases here : g.event? id with
  | none=>simp [ExecutionGraph.programPoint,here] at found
  | some event=>
    have pointHere : event.programPoint=some point:=by
      simpa only [ExecutionGraph.programPoint,here,Option.bind_some] using found
    exact native_event_in_core p profile initial a b pre larger domain bytes rf co sc id event here
      (by intro launch address origin;simp [Event.programPoint,origin,EventOrigin.programPoint] at pointHere)

include extension in
/-- Actual program order is unchanged and remains strictly forward after
the full observation domain changes the stride of the constructed key. -/
theorem actual_po_key_forward (first second : Nat)
    (ordered : ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).po first second) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) first<
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) second := by
  have old:=ordered
  rw [program_order_eq p profile initial a b pre larger extension domain bytes rf co sc] at old
  obtain ⟨fp,sp,fh,sh,_⟩:=ordered
  apply (program_keys_lt_iff p profile initial a b pre larger extension domain bytes first second
    (program_point_in_core p profile initial a b pre larger domain bytes rf co sc first fp fh)
    (program_point_in_core p profile initial a b pre larger domain bytes rf co sc second sp sh)).mpr
  exact Witness.observed_po_key_forward p profile initial a b pre rf co sc first second old

include extension in
/-- All four original API completion cases remain forward, including the
new Observer tail and asynchronous effects. No last-writer axiom is added. -/
theorem actual_completion_key_forward (first second : Nat)
    (ordered : ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).completionSW first second) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) first<
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) second := by
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=e.toGraph rf co sc
  have points (id : Nat) (point : ProgramPoint) (found : g.programPoint id=some point) :
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).programPoint id=some point:=by
    change ((Witness.observed p profile initial a b pre).events[id]?).bind Event.programPoint=some point
    rw [←program_point_lookup_eq p profile initial a b pre larger extension domain bytes id]
    exact found
  rcases ordered with exited|observer|started|async
  · obtain ⟨fe,se,point,boundary,ha,hb,hoa,_,hob,hkb,_⟩:=exited
    have pointHere:=program_point_of_origin g first fe point ha hoa
    rw [witness_key_program p e rf co sc first point pointHere,
      witness_key_kernel_end p e rf co sc second se boundary hb hob hkb]
    exact key_block_strict e.events.length first second _ _
      (program_event_id_bound g first point pointHere)
      (Witness.observed_program_rank_lt_end p profile initial a b pre rf co sc first point (points first point pointHere))
  · obtain ⟨fe,se,boundary,address,ha,hb,hoa,hka,hob,_⟩:=observer
    rw [witness_key_kernel_end p e rf co sc first fe boundary ha hoa hka,
      witness_key_observer p e rf co sc second se boundary address hb hob]
    exact key_block_strict e.events.length first second _ _ (event_id_bound g first fe ha) (by omega)
  · obtain ⟨fe,se,point,boundary,ha,hb,hoa,hka,hob,_,_⟩:=started
    have pointHere:=program_point_of_origin g second se point hb hob
    rw [witness_key_kernel_start p e rf co sc first fe boundary ha hoa hka,
      witness_key_program p e rf co sc second point pointHere]
    exact key_block_strict e.events.length first second _ _ (event_id_bound g first fe ha) (by omega)
  · obtain ⟨fe,se,issuer,clock,agent,slot,boundary,ha,hb,hoa,hob,hkb,_⟩:=async
    have oldHere:=(native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc first fe
      (by intro launch address;rw [hoa];intro impossible;cases impossible)).mp ha
    rw [witness_key_asynchronous p e rf co sc first fe issuer clock agent slot ha hoa,
      witness_key_kernel_end p e rf co sc second se boundary hb hob hkb]
    exact key_block_strict e.events.length first second _ _ (event_id_bound g first fe ha)
      (Witness.observed_async_rank_lt_end p profile initial a b pre rf co sc first fe issuer clock agent slot oldHere hoa)

end
#print axioms actual_po_key_forward
#print axioms actual_completion_key_forward
end AmpereTiledMatmul.NativeWitness
