import Kernels.AmpereTiledMatmul.WitnessMmaGroupProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000


theorem source_group_a_fragment (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (lane : Fin 32) (element : Fin 8) :
    ((sourceMmaGroup p profile c slice).record lane).a element=
      aInputTile p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt
        (mma16816A lane element).row (mma16816A lane element).column := by
  let peer:=peerInput p c lane
  let packed : Fin 8:=⟨2*(element.val/2)+element.val%2,by omega⟩
  have packedEq : packed=element:=by
    apply Fin.ext
    dsimp only [packed]
    omega
  have tileEq:=a_input_tiles_same_tile p c.initial c.a c.b c.pre
    peer.thread c.thread peer.active c.active slice.val slice.isLt (warp_peer_tile p c.thread lane)
  have laneEq : ((geometry p).threadId peer.thread).lane=lane:=warp_peer_lane p c.thread lane
  change aInputTile p c.initial c.a c.b c.pre peer.thread peer.active slice.val slice.isLt
    (mma16816A ((geometry p).threadId peer.thread).lane packed).row
    (mma16816A ((geometry p).threadId peer.thread).lane packed).column=_
  rw [tileEq,laneEq,packedEq]

#print axioms source_group_a_fragment

theorem source_group_b_fragment (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (lane : Fin 32) (element : Fin 4) :
    ((sourceMmaGroup p profile c slice).record lane).b element=
      bInputTile p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt
        (mma16816B lane element).row (mma16816B lane element).column := by
  let peer:=peerInput p c lane
  let packed : Fin 4:=⟨2*(element.val/2)+element.val%2,by omega⟩
  have packedEq : packed=element:=by
    apply Fin.ext
    dsimp only [packed]
    omega
  have tileEq:=b_input_tiles_same_tile p c.initial c.a c.b c.pre
    peer.thread c.thread peer.active c.active slice.val slice.isLt (warp_peer_tile p c.thread lane)
  have laneEq : ((geometry p).threadId peer.thread).lane=lane:=warp_peer_lane p c.thread lane
  change bInputTile p c.initial c.a c.b c.pre peer.thread peer.active slice.val slice.isLt
    (mma16816B ((geometry p).threadId peer.thread).lane packed).row
    (mma16816B ((geometry p).threadId peer.thread).lane packed).column=_
  rw [tileEq,laneEq,packedEq]

#print axioms source_group_b_fragment
end AmpereTiledMatmul.Witness
