import Kernels.AmpereTiledMatmul.WitnessBarrierGenerationProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The ORIGINAL full-CTA exited-thread exemption is proved using the real
ret event and complete absence of this inactive thread's arrivals. It works
for every generation/resource/matching; no synchronization is invented. -/
theorem inactive_exited_before_generation (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (inactive : tileInactive p thread p.m p.n=true)
    (matching : BarrierMatching) (resource generation : Nat) :
    ((observed p profile initial a b pre).toGraph rf co sc).exitedBeforeGeneration matching
      ((geometry p).threadId thread) resource generation := by
  let e:=observed p profile initial a b pre
  change (e.toGraph rf co sc).exitedBeforeGeneration matching ((geometry p).threadId thread) resource generation
  let before:=afterTileGuard p thread p.m p.n (start p thread)
  let state:=exitResult p thread before
  let point : ProgramPoint:=⟨(geometry p).threadId thread,before.instruction,0,0⟩
  let event : Event SymbolicByte:=⟨.program point,.threadExit⟩
  have oracleEq : e.execution.oracle thread=defaultTail:=by
    simp only [e,observed,execution,inactive,Bool.true_eq_false,↓reduceDIte]
  have bound : 21≤e.execution.steps thread:=by
    change 21≤(if tileInactive p thread p.m p.n then 21 else 96+15*(p.k.toNat/16))
    rw [inactive]
    exact Nat.le_refl 21
  have run : runState p profile thread (e.execution.oracle thread) 21=state:=by
    rw [oracleEq]
    exact actual_inactive_exit p profile thread defaultTail inactive
  have member : event∈state.events:=by
    change event∈before.events++[_]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨id,actual⟩:=observed_event_of_prefix e
    (kernel_admitted p profile initial a b pre) thread 21 bound state run event member
  refine ⟨⟨id,event,point,actual rf co sc,rfl,rfl,rfl⟩,?_⟩
  intro arrival ap use found threadEq _
  obtain ⟨emitter,active,_,_,pointEq,_⟩:=
    graph_barrier_source false p profile initial a b pre rf co sc arrival ap use found
  have idEq : (geometry p).threadId emitter=(geometry p).threadId thread:=by
    simpa only [pointEq,sourceBarrierPoint] using threadEq
  have coordEq:=(geometry p).threadId_injective idEq
  subst emitter
  rw [inactive] at active
  cases active

#print axioms inactive_exited_before_generation

theorem source_barrier_id_generation (returning : Bool) (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) (side : Bool)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (sourceBarrierMatching (observed p profile c.initial c.a c.b c.pre)).generation
      (sourceBarrierId returning p profile c slice side)=2*slice.val+(if side then 1 else 0) :=
  source_barrier_generation (observed p profile c.initial c.a c.b c.pre) returning rf co sc
    (sourceBarrierId returning p profile c slice side) (sourceBarrierPoint p c.thread slice.val side returning)
      ⟨0,none,true⟩ slice.val side (source_barrier_found returning p profile c slice side rf co sc) rfl

theorem graph_barrier_source_identity (returning : Bool) (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : barrierLookup ((observed p profile initial a b pre).toGraph rf co sc)
      returning id=some (point,use)) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (slice : Fin (p.k.toNat/16)) (side : Bool),
      let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
      point=sourceBarrierPoint p thread slice.val side returning ∧ use=⟨0,none,true⟩ ∧
        id=sourceBarrierId returning p profile c slice side := by
  obtain ⟨thread,active,slice,side,pointEq,useEq⟩:=
    graph_barrier_source returning p profile initial a b pre rf co sc id point use found
  let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  rw [pointEq,useEq] at found
  have canonical:=source_barrier_found returning p profile c slice side rf co sc
  have idEq:=barrier_id_unique_of_projection _ returning
    (observed_barrier_projection_nodup returning p profile initial a b pre)
      id (sourceBarrierId returning p profile c slice side)
        (sourceBarrierPoint p thread slice.val side returning,⟨0,none,true⟩) found canonical
  exact ⟨thread,active,slice,side,pointEq,useEq,idEq⟩

#print axioms source_barrier_id_generation
#print axioms graph_barrier_source_identity
end AmpereTiledMatmul.Witness

