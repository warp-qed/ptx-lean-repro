import Kernels.AmpereTiledMatmul.WitnessMmaMatchingProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def peerInput (p : Params) (c : ActiveInput p) (lane : Fin 32) : ActiveInput p:=
  {c with thread:=warpPeer p c.thread lane
          active:=(warp_peer_activity p c.thread lane c.pre.fullWarps.2).trans c.active}

/-- A bundle of an ACTUAL event located in the whole execution; the record
is not inserted into the graph by this bundle. -/
structure SourceMmaEvent (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) where
  input : MachineState
  id : Nat
  pc : input.pc=84
  clock : input.instruction=85+15*slice.val
  found : ∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
    ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).mma16816? id=some
      (⟨(geometry p).threadId c.thread,85+15*slice.val,0,0⟩,
        (sliceMmaData p c slice (partialProduct p c.initial c.a c.b c.pre c.thread c.active slice.val)).record input mmaInstruction)

theorem source_mma_event_exists (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) :
    Nonempty (SourceMmaEvent p profile c slice) := by
  obtain ⟨_,input,_,id,_,_,_,_,pc,clock,found⟩:=actual_slice_mma_event p profile c slice
  exact ⟨⟨input,id,pc,clock,found⟩⟩

noncomputable def sourceMmaEvent (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) : SourceMmaEvent p profile c slice:=
  Classical.choice (source_mma_event_exists p profile c slice)

noncomputable def sourceMmaRecord (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) : Mma16816Record:=
  (sliceMmaData p c slice (partialProduct p c.initial c.a c.b c.pre c.thread c.active slice.val)).record
    (sourceMmaEvent p profile c slice).input mmaInstruction

noncomputable def sourceMmaPoint (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) : ProgramPoint:=
  ⟨(geometry p).threadId c.thread,85+15*slice.val,0,0⟩

noncomputable def sourceMmaGroup (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) : Mma16816Group:=
  ⟨fun lane=>(sourceMmaEvent p profile (peerInput p c lane) slice).id,
    fun lane=>sourceMmaPoint p (peerInput p c lane) slice,
    fun lane=>sourceMmaRecord p profile (peerInput p c lane) slice⟩

/-- All 32 actual warp participants, same static source pc/format, and
same chosen K label. This is one forward group, not yet the universal
Mma16816Protocol or a complete Consistent certificate. -/
theorem source_mma_group_valid (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    let e:=observed p profile c.initial c.a c.b c.pre
    (e.toGraph rf co sc).validMma16816Group (sourceMmaMatching e)
      (sourceMmaEvent p profile c slice).id (sourceMmaPoint p c slice) (sourceMmaRecord p profile c slice)
      (sourceMmaGroup p profile c slice) ∧
    ∀ lane,((sourceMmaGroup p profile c slice).point lane).thread∈(geometry p).threads := by
  dsimp only
  let e:=observed p profile c.initial c.a c.b c.pre
  have own:=(sourceMmaEvent p profile c slice).found rf co sc
  have ownGeneration:=source_mma_generation e rf co sc (sourceMmaEvent p profile c slice).id
    (sourceMmaPoint p c slice) (sourceMmaRecord p profile c slice) slice.val own rfl
  refine ⟨?_,?_⟩
  · intro lane
    let peer:=peerInput p c lane
    have found:=(sourceMmaEvent p profile peer slice).found rf co sc
    change (e.toGraph rf co sc).mma16816? (sourceMmaEvent p profile peer slice).id=
      some (sourceMmaPoint p peer slice,sourceMmaRecord p profile peer slice) at found
    have generation:=source_mma_generation e rf co sc (sourceMmaEvent p profile peer slice).id
      (sourceMmaPoint p peer slice) (sourceMmaRecord p profile peer slice) slice.val found rfl
    refine ⟨found,?_,?_,?_,generation.trans ownGeneration.symm,rfl,?_⟩
    · exact warp_peer_cta p c.thread lane
    · exact warp_peer_warp p c.thread lane
    · exact warp_peer_lane p c.thread lane
    · exact (sourceMmaEvent p profile peer slice).pc.trans (sourceMmaEvent p profile c slice).pc.symm
  · intro lane
    exact (geometry p).threadId_mem (warpPeer p c.thread lane)

#print axioms source_mma_event_exists
#print axioms source_mma_group_valid
end AmpereTiledMatmul.Witness
