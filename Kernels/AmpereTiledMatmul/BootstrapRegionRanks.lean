import Kernels.AmpereTiledMatmul.BootstrapOwnership
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def ctaRank : Bool → Nat → Nat
  | false,block=>if block=0 then 1 else 2
  | true,block=>if block=0 then 2 else 1

theorem cta_rank_bounds (swap : Bool) (block : Nat) : 1≤ctaRank swap block ∧ ctaRank swap block≤2 := by
  cases swap <;> by_cases zero : block=0 <;> simp [ctaRank,zero]

def eventRank (swap : Bool) (event : Event SymbolicByte) : Nat :=
  match event.origin with
  | .program p=>ctaRank swap p.thread.cta.block
  | .asynchronous issuer _ _ _=>ctaRank swap issuer.cta.block
  | .observer _ _=>4
  | .boundary _=>match event.kind with | .boundary .kernelStart=>0 | _=>3

noncomputable def regionRank (profile : MachineProfile) (swap : Bool) (id : Nat) : Nat :=
  match (graph profile).event? id with | none=>0 | some event=>eventRank swap event

theorem rank_program (profile : MachineProfile) (swap : Bool) (id : Nat)
    (event : Event SymbolicByte) (point : ProgramPoint)
    (he : (graph profile).event? id=some event) (ho : event.origin=.program point) :
    regionRank profile swap id=ctaRank swap point.thread.cta.block := by
  simp only [regionRank,he,eventRank,ho]

theorem rank_async (profile : MachineProfile) (swap : Bool) (id : Nat)
    (event : Event SymbolicByte) (issuer : ThreadId) (clock agent slot : Nat)
    (he : (graph profile).event? id=some event) (ho : event.origin=.asynchronous issuer clock agent slot) :
    regionRank profile swap id=ctaRank swap issuer.cta.block := by
  simp only [regionRank,he,eventRank,ho]

theorem rank_observer (profile : MachineProfile) (swap : Bool) (id : Nat)
    (event : Event SymbolicByte) (launch : LaunchId) (address : ByteAddress)
    (he : (graph profile).event? id=some event) (ho : event.origin=.observer launch address) :
    regionRank profile swap id=4 := by
  simp only [regionRank,he,eventRank,ho]

theorem rank_start (profile : MachineProfile) (swap : Bool) (id : Nat)
    (event : Event SymbolicByte) (launch : LaunchId)
    (he : (graph profile).event? id=some event) (ho : event.origin=.boundary launch)
    (hk : event.kind=.boundary .kernelStart) : regionRank profile swap id=0 := by
  simp only [regionRank,he,eventRank,ho,hk]

theorem rank_finish (profile : MachineProfile) (swap : Bool) (id : Nat)
    (event : Event SymbolicByte) (launch : LaunchId)
    (he : (graph profile).event? id=some event) (ho : event.origin=.boundary launch)
    (hk : event.kind=.boundary .kernelEnd) : regionRank profile swap id=3 := by
  simp only [regionRank,he,eventRank,ho,hk]

theorem rank_program_point (profile : MachineProfile) (swap : Bool) (id : Nat) (point : ProgramPoint)
    (hp : (graph profile).programPoint id=some point) :
    regionRank profile swap id=ctaRank swap point.thread.cta.block := by
  cases he : (graph profile).event? id with
  | none=>simp only [ExecutionGraph.programPoint,he,Option.bind_none,reduceCtorEq] at hp
  | some event=>
    have ho : event.origin.programPoint=some point := by
      simpa only [ExecutionGraph.programPoint,he,Option.bind_some,Event.programPoint] using hp
    cases horigin : event.origin <;>
      simp only [EventOrigin.programPoint,horigin,reduceCtorEq] at ho
    cases ho
    exact rank_program profile swap id event _ he horigin

theorem po_rank_equal (profile : MachineProfile) (swap : Bool) (x y : Nat)
    (h : (graph profile).po x y) : regionRank profile swap x=regionRank profile swap y := by
  obtain ⟨p,q,hp,hq,before⟩:=h
  rw [rank_program_point profile swap x p hp,rank_program_point profile swap y q hq,before.1]

theorem barrier_rank_equal (profile : MachineProfile) (swap : Bool) (matching : BarrierMatching)
    (x y : Nat) (h : (graph profile).barrierSW matching x y) :
    regionRank profile swap x=regionRank profile swap y := by
  obtain ⟨a,b,p,q,ua,ub,ha,hb,hoa,hob,hka,hkb,cta,_⟩:=h
  rw [rank_program profile swap x a p ha hoa,rank_program profile swap y b q hb hob,cta]

theorem completion_rank_le (profile : MachineProfile) (swap : Bool) (x y : Nat)
    (h : (graph profile).completionSW x y) : regionRank profile swap x≤regionRank profile swap y := by
  rcases h with ⟨a,b,p,launch,ha,hb,hoa,hka,hob,hkb,hl⟩ |
    ⟨a,b,launch,address,ha,hb,hoa,hka,hob,hm⟩ |
    ⟨a,b,p,launch,ha,hb,hoa,hka,hob,hkb,hl⟩ |
    ⟨a,b,issuer,clock,agent,slot,launch,ha,hb,hoa,hob,hkb,hl⟩
  · rw [rank_program profile swap x a p ha hoa,rank_finish profile swap y b launch hb hob hkb]
    have bound:=(cta_rank_bounds swap p.thread.cta.block).2
    omega
  · rw [rank_finish profile swap x a launch ha hoa hka,rank_observer profile swap y b launch address hb hob]
    decide
  · rw [rank_start profile swap x a launch ha hoa hka,rank_program profile swap y b p hb hob]
    exact Nat.zero_le _
  · rw [rank_async profile swap x a issuer clock agent slot ha hoa,rank_finish profile swap y b launch hb hob hkb]
    have bound:=(cta_rank_bounds swap issuer.cta.block).2
    omega

theorem mixed_read_origin (profile : MachineProfile) :
    ((graph profile).event? 393).map Event.origin=
      some (.asynchronous ((geometry params).threadId (thread 1 0)) 78 0 0) := by
  change (graph profile).events[393]?.map Event.origin=_
  rw [graph_events]
  rfl

theorem mixed_write_origin (profile : MachineProfile) :
    ((graph profile).event? 8).map Event.origin=
      some (.program ⟨(geometry params).threadId (thread 0 0),92,0,0⟩) := by
  change (graph profile).events[8]?.map Event.origin=_
  rw [graph_events]
  rfl

theorem mixed_read_rank (profile : MachineProfile) (swap : Bool) :
    regionRank profile swap 393=ctaRank swap 1 := by
  have origin:=mixed_read_origin profile
  cases he : (graph profile).event? 393 with
  | none=>simp only [he,Option.map_none,reduceCtorEq] at origin
  | some event=>
    simp only [he,Option.map_some,Option.some.injEq] at origin
    exact rank_async profile swap 393 event _ 78 0 0 he origin

theorem mixed_write_rank (profile : MachineProfile) (swap : Bool) :
    regionRank profile swap 8=ctaRank swap 0 := by
  have origin:=mixed_write_origin profile
  cases he : (graph profile).event? 8 with
  | none=>simp only [he,Option.map_none,reduceCtorEq] at origin
  | some event=>
    simp only [he,Option.map_some,Option.some.injEq] at origin
    exact rank_program profile swap 8 event _ he origin

#print axioms cta_rank_bounds
#print axioms rank_program
#print axioms rank_async
#print axioms rank_observer
#print axioms rank_start
#print axioms rank_finish
#print axioms rank_program_point
#print axioms po_rank_equal
#print axioms barrier_rank_equal
#print axioms completion_rank_le
#print axioms mixed_read_origin
#print axioms mixed_write_origin
#print axioms mixed_read_rank
#print axioms mixed_write_rank
end AmpereTiledMatmul.ParameterDependencyForward
