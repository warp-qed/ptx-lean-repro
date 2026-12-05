import Kernels.AmpereTiledMatmul.WitnessCompletionClockProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem program_point_of_origin (g : ExecutionGraph SymbolicByte) (id : Nat)
    (event : Event SymbolicByte) (point : ProgramPoint)
    (found : g.event? id=some event) (origin : event.origin=.program point) :
    g.programPoint id=some point := by
  simp only [ExecutionGraph.programPoint,found,Option.bind_some,Event.programPoint,origin,EventOrigin.programPoint]

/-- ALL original completionSW cases, including asynchronous agents, increase
the witness key. This validates existing API edges rather than adding an
observation/last-writer axiom. -/
theorem observed_completion_key_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat)
    (ordered : ((observed p profile initial a b pre).toGraph rf co sc).completionSW first second) :
    witnessEventKey p (observed p profile initial a b pre) first<
      witnessEventKey p (observed p profile initial a b pre) second := by
  let e:=observed p profile initial a b pre
  let g:=e.toGraph rf co sc
  rcases ordered with exited|observed|started|async
  · obtain ⟨firstEvent,secondEvent,point,boundary,ha,hb,hoa,_,hob,hkb,_⟩:=exited
    change g.event? first=some firstEvent at ha
    change g.event? second=some secondEvent at hb
    have pointHere:=program_point_of_origin g first firstEvent point ha hoa
    rw [witness_key_program p e rf co sc first point pointHere,
      witness_key_kernel_end p e rf co sc second secondEvent boundary hb hob hkb]
    exact key_block_strict e.events.length first second _ _
      (program_event_id_bound g first point pointHere)
      (observed_program_rank_lt_end p profile initial a b pre rf co sc first point pointHere)
  · obtain ⟨firstEvent,secondEvent,boundary,address,ha,hb,hoa,hka,hob,_⟩:=observed
    change g.event? first=some firstEvent at ha
    change g.event? second=some secondEvent at hb
    rw [witness_key_kernel_end p e rf co sc first firstEvent boundary ha hoa hka,
      witness_key_observer p e rf co sc second secondEvent boundary address hb hob]
    exact key_block_strict e.events.length first second _ _
      (event_id_bound g first firstEvent ha) (by omega)
  · obtain ⟨firstEvent,secondEvent,point,boundary,ha,hb,hoa,hka,hob,_,_⟩:=started
    change g.event? first=some firstEvent at ha
    change g.event? second=some secondEvent at hb
    have pointHere:=program_point_of_origin g second secondEvent point hb hob
    rw [witness_key_kernel_start p e rf co sc first firstEvent boundary ha hoa hka,
      witness_key_program p e rf co sc second point pointHere]
    exact key_block_strict e.events.length first second _ _
      (event_id_bound g first firstEvent ha) (by omega)
  · obtain ⟨firstEvent,secondEvent,issuer,clock,agent,slot,boundary,ha,hb,hoa,hob,hkb,_⟩:=async
    change g.event? first=some firstEvent at ha
    change g.event? second=some secondEvent at hb
    rw [witness_key_asynchronous p e rf co sc first firstEvent issuer clock agent slot ha hoa,
      witness_key_kernel_end p e rf co sc second secondEvent boundary hb hob hkb]
    exact key_block_strict e.events.length first second _ _
      (event_id_bound g first firstEvent ha)
      (observed_async_rank_lt_end p profile initial a b pre rf co sc first firstEvent issuer clock agent slot ha hoa)

#print axioms observed_completion_key_forward
end AmpereTiledMatmul.Witness
