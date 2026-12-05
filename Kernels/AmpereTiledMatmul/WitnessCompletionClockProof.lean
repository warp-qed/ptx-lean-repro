import Kernels.AmpereTiledMatmul.WitnessBarrierRankProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem thread_program_clock (p : Params) (thread : ThreadCoord (geometry p)) (point : ProgramPoint)
    (member : EventOrigin.program point∈threadNativeOrigins p thread) :
    point.instruction≤96+15*(p.k.toNat/16) := by
  cases inactive : tileInactive p thread p.m p.n <;>
    simp only [threadNativeOrigins,inactive,↓reduceIte] at member
  · rcases List.mem_append.mp member with previous|output
    · rcases List.mem_append.mp previous with initial|loop
      · have upper : point.instruction<7:=(plain_origins_clock _ 0 7 (.program point) initial).2
        omega
      · obtain ⟨slice,before,inSlice⟩:=loop_native_origins_cases _ (p.k.toNat/16) (.program point) loop
        have upper : point.instruction≤86+15*slice:=
          (cycle_native_origins_clock _ slice (.program point) inSlice).2
        omega
    · have upper : point.instruction<92+15*(p.k.toNat/16)+5:=
        (plain_origins_clock _ _ 5 (.program point) output).2
      omega
  · rcases List.mem_append.mp member with initial|exited
    · have upper : point.instruction<7:=(plain_origins_clock _ 0 7 (.program point) initial).2
      omega
    · have upper : point.instruction<22:=(plain_origins_clock _ 21 1 (.program point) exited).2
      omega

theorem observed_program_clock (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).programPoint id=some point) :
    point.instruction≤96+15*(p.k.toNat/16) := by
  let e:=observed p profile initial a b pre
  let g:=e.toGraph rf co sc
  have selected:=program_point_native_origin g id point found
  have projected : EventOrigin.program point∈nativeOrigins e.events:=by
    cases actual : g.event? id with
    | none=>simp [actual] at selected
    | some event=>
      have member : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,actual⟩
      have here : nativeOrigin event=some (.program point):=by
        simpa only [actual,Option.bind_some] using selected
      exact List.mem_filterMap.mpr ⟨event,member,here⟩
  change EventOrigin.program point∈nativeOrigins (observed p profile initial a b pre).events at projected
  rw [observed_native_origins] at projected
  obtain ⟨thread,_,member⟩:=List.mem_flatMap.mp projected
  exact thread_program_clock p thread point member


theorem event_id_bound (g : ExecutionGraph SymbolicByte) (id : Nat) (event : Event SymbolicByte)
    (found : g.event? id=some event) : id<g.events.length :=
  (List.getElem?_eq_some_iff.mp found).1

theorem witness_key_asynchronous {launch : KernelLaunch} (p : Params) (e : ObservedExecution launch)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte) (issuer : ThreadId) (clock agent slot : Nat)
    (found : (e.toGraph rf co sc).event? id=some event)
    (origin : event.origin=.asynchronous issuer clock agent slot) :
    witnessEventKey p e id=(16*(clock+1)+slot+1)*(e.events.length+1)+id := by
  have actual : e.events[id]?=some event:=found
  simp only [witnessEventKey,actual,witnessEventRank,origin]

theorem witness_key_kernel_end {launch : KernelLaunch} (p : Params) (e : ObservedExecution launch)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte) (boundary : LaunchId)
    (found : (e.toGraph rf co sc).event? id=some event)
    (origin : event.origin=.boundary boundary) (kind : event.kind=.boundary .kernelEnd) :
    witnessEventKey p e id=(16*(98+15*(p.k.toNat/16)))*(e.events.length+1)+id := by
  have actual : e.events[id]?=some event:=found
  simp only [witnessEventKey,actual,witnessEventRank,origin,kind]

theorem witness_key_kernel_start {launch : KernelLaunch} (p : Params) (e : ObservedExecution launch)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte) (boundary : LaunchId)
    (found : (e.toGraph rf co sc).event? id=some event)
    (origin : event.origin=.boundary boundary) (kind : event.kind=.boundary .kernelStart) :
    witnessEventKey p e id=0*(e.events.length+1)+id := by
  have actual : e.events[id]?=some event:=found
  simp only [witnessEventKey,actual,witnessEventRank,origin,kind]

theorem witness_key_observer {launch : KernelLaunch} (p : Params) (e : ObservedExecution launch)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte) (boundary : LaunchId) (address : ByteAddress)
    (found : (e.toGraph rf co sc).event? id=some event)
    (origin : event.origin=.observer boundary address) :
    witnessEventKey p e id=(16*(99+15*(p.k.toNat/16)))*(e.events.length+1)+id := by
  have actual : e.events[id]?=some event:=found
  simp only [witnessEventKey,actual,witnessEventRank,origin]

theorem observed_program_rank_lt_end (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).programPoint id=some point) :
    16*(point.instruction+1)+point.phase<16*(98+15*(p.k.toNat/16)) := by
  have clock:=observed_program_clock p profile initial a b pre rf co sc id point found
  have phase:=observed_program_phase p profile initial a b pre rf co sc id point found
  omega

theorem observed_async_rank_lt_end (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte) (issuer : ThreadId) (clock agent slot : Nat)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).event? id=some event)
    (origin : event.origin=.asynchronous issuer clock agent slot) :
    16*(clock+1)+slot+1<16*(98+15*(p.k.toNat/16)) := by
  obtain ⟨thread,active,slice,isB,_,clockEq,_,slotEq⟩:=
    graph_async_source p profile initial a b pre rf co sc id event issuer clock agent slot found origin
  have before:=slice.isLt
  cases isB <;> simp only [Bool.false_eq_true,ite_false,ite_true] at clockEq <;> omega

#print axioms observed_program_clock
#print axioms observed_program_rank_lt_end
#print axioms observed_async_rank_lt_end
end AmpereTiledMatmul.Witness
