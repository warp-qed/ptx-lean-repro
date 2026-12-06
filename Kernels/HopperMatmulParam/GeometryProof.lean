import Kernels.HopperMatmulParam.Kernel
namespace HopperMatmulParam
open PTX.Model

def coord (p : Params) (lane : Fin 128) : ThreadCoord (geometry p) :=
  ⟨⟨⟨0,by change 0<1; decide⟩,⟨0,by change 0<1; decide⟩,⟨0,by change 0<1; decide⟩⟩,
    ⟨lane,⟨0,by change 0<1; decide⟩,⟨0,by change 0<1; decide⟩⟩⟩

theorem unit_coordinates (p : Params) (thread : ThreadCoord (geometry p)) :
    thread.block.x.val=0 ∧ thread.block.y.val=0 ∧ thread.block.z.val=0 ∧
    thread.localThread.y.val=0 ∧ thread.localThread.z.val=0 := by
  have hx : thread.block.x.val<1:=thread.block.x.isLt
  have hy : thread.block.y.val<1:=thread.block.y.isLt
  have hz : thread.block.z.val<1:=thread.block.z.isLt
  have hly : thread.localThread.y.val<1:=thread.localThread.y.isLt
  have hlz : thread.localThread.z.val<1:=thread.localThread.z.isLt
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem thread_cta (p : Params) (thread : ThreadCoord (geometry p)) :
    ((geometry p).threadId thread).cta=⟨⟨p.launch.device,p.launch.grid,0⟩,0⟩ := by
  obtain ⟨hx,hy,hz,_,_⟩:=unit_coordinates p thread
  simp [LaunchGeometry.threadId,LaunchGeometry.clusterRank,Coord3.linear,geometry,hx,hy,hz]

theorem thread_warp (p : Params) (thread : ThreadCoord (geometry p)) :
    ((geometry p).threadId thread).warp=thread.localThread.x.val/32 := by
  obtain ⟨_,_,_,hy,hz⟩:=unit_coordinates p thread
  simp [LaunchGeometry.threadId,Coord3.linear,geometry,hy,hz]

theorem thread_lane (p : Params) (thread : ThreadCoord (geometry p)) :
    ((geometry p).threadId thread).lane.val=thread.localThread.x.val%32 := by
  obtain ⟨_,_,_,hy,hz⟩:=unit_coordinates p thread
  simp [LaunchGeometry.threadId,Coord3.linear,geometry,hy,hz]

theorem warpgroup_lane (p : Params) (thread : ThreadCoord (geometry p)) :
    wgmmaThreadLane ((geometry p).threadId thread)=thread.localThread.x := by
  apply Fin.ext
  change 32*(((geometry p).threadId thread).warp%4)+
    ((geometry p).threadId thread).lane.val=thread.localThread.x.val
  rw [thread_warp,thread_lane]
  have h : thread.localThread.x.val<128:=thread.localThread.x.isLt
  omega

theorem all_same_warpgroup (p : Params)
    (first second : ThreadCoord (geometry p)) :
    sameWarpgroup ((geometry p).threadId first) ((geometry p).threadId second) := by
  constructor
  · rw [thread_cta,thread_cta]
  · rw [thread_warp,thread_warp]
    have hf : first.localThread.x.val<128:=first.localThread.x.isLt
    have hs : second.localThread.x.val<128:=second.localThread.x.isLt
    omega

theorem coord_lane (p : Params) (lane : Fin 128) :
    wgmmaThreadLane ((geometry p).threadId (coord p lane))=lane :=
  warpgroup_lane p (coord p lane)

theorem all_participants_launched (p : Params) (lane : Fin 128) :
    ((geometry p).threadId (coord p lane))∈(geometry p).threads :=
  LaunchGeometry.threadId_mem _ _

#print axioms thread_cta
#print axioms thread_warp
#print axioms thread_lane
#print axioms warpgroup_lane
#print axioms all_same_warpgroup
#print axioms coord_lane
#print axioms all_participants_launched
end HopperMatmulParam
