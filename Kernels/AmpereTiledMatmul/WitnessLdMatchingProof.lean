import Kernels.AmpereTiledMatmul.WitnessGlobalLdProjectionProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem source_ld_event_exists (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (side : Bool) :
    ∃ id,∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).ldMatrix? id=some
        (sourceLdPoint p c slice side,sourceLdRecord p c slice side) := by
  obtain ⟨idA,idB,found⟩:=actual_slice_ld_events p profile c slice
  cases side with
  | false=>exact ⟨idA,fun rf co sc=>(found rf co sc).1⟩
  | true=>exact ⟨idB,fun rf co sc=>(found rf co sc).2⟩

noncomputable def sourceLdId (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (side : Bool) : Nat:=
  Classical.choose (source_ld_event_exists p profile c slice side)

theorem source_ld_found (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (side : Bool)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).ldMatrix?
      (sourceLdId p profile c slice side)=some (sourceLdPoint p c slice side,sourceLdRecord p c slice side):=
  Classical.choose_spec (source_ld_event_exists p profile c slice side) rf co sc

theorem ld_program_point (g : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : LdMatrixRecord) (found : g.ldMatrix? id=some (point,record)) :
    g.programPoint id=some point := by
  cases eventHere : g.event? id with
  | none=>simp [ExecutionGraph.ldMatrix?,eventHere] at found
  | some event=>
    cases origin : event.origin <;> cases kind : event.kind <;>
      simp_all [ExecutionGraph.ldMatrix?,ExecutionGraph.programPoint,Event.programPoint,EventOrigin.programPoint]

/-- Particular labels read from actual source clocks, not a general dense
generation requirement on admitted executions. -/
noncomputable def sourceLdMatching {launch : KernelLaunch}
    (e : ObservedExecution launch) : LdMatrixMatching:=
  ⟨fun id=>match e.events[id]?.bind Event.programPoint with
    | some point=>2*((point.instruction-83)/15)+(point.instruction-83)%15
    | none=>0⟩

theorem source_ld_generation {launch : KernelLaunch} (e : ObservedExecution launch)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord) (slice : Nat) (side : Bool)
    (found : (e.toGraph rf co sc).ldMatrix? id=some (point,record))
    (clock : point.instruction=(if side then 84 else 83)+15*slice) :
    (sourceLdMatching e).generation id=2*slice+(if side then 1 else 0) := by
  have pointHere:=ld_program_point (e.toGraph rf co sc) id point record found
  change (e.events[id]?.bind Event.programPoint)=some point at pointHere
  simp only [sourceLdMatching,pointHere]
  rw [clock]
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

noncomputable def sourceLdGroup (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) (side : Bool) : LdMatrixGroup:=
  ⟨fun lane=>sourceLdId p profile (peerInput p c lane) slice side,
   fun lane=>sourceLdPoint p (peerInput p c lane) slice side,
   fun lane=>sourceLdRecord p (peerInput p c lane) slice side⟩

theorem source_ld_group_valid (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) (side : Bool)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    let e:=observed p profile c.initial c.a c.b c.pre
    (e.toGraph rf co sc).validLdMatrixGroup (sourceLdMatching e)
      (sourceLdId p profile c slice side) (sourceLdPoint p c slice side) (sourceLdRecord p c slice side)
      (sourceLdGroup p profile c slice side) ∧
    ∀ lane,((sourceLdGroup p profile c slice side).point lane).thread∈(geometry p).threads := by
  dsimp only
  let e:=observed p profile c.initial c.a c.b c.pre
  have own:=source_ld_found p profile c slice side rf co sc
  have ownGeneration:=source_ld_generation e rf co sc (sourceLdId p profile c slice side)
    (sourceLdPoint p c slice side) (sourceLdRecord p c slice side) slice.val side own rfl
  refine ⟨?_,?_⟩
  · intro lane
    let peer:=peerInput p c lane
    have found:=source_ld_found p profile peer slice side rf co sc
    change (e.toGraph rf co sc).ldMatrix? (sourceLdId p profile peer slice side)=
      some (sourceLdPoint p peer slice side,sourceLdRecord p peer slice side) at found
    have generation:=source_ld_generation e rf co sc (sourceLdId p profile peer slice side)
      (sourceLdPoint p peer slice side) (sourceLdRecord p peer slice side) slice.val side found rfl
    refine ⟨found,?_,?_,?_,generation.trans ownGeneration.symm,?_,?_,?_,?_⟩
    · exact warp_peer_cta p c.thread lane
    · exact warp_peer_warp p c.thread lane
    · exact warp_peer_lane p c.thread lane
    all_goals cases side <;> rfl
  · intro lane
    exact (geometry p).threadId_mem (warpPeer p c.thread lane)

#print axioms source_ld_generation
#print axioms source_ld_group_valid
end AmpereTiledMatmul.Witness
