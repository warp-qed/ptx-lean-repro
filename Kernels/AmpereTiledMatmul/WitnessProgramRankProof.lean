import Kernels.AmpereTiledMatmul.WitnessMemoryOrderProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def SourceOriginKey.programPhase : SourceOriginKey → Nat
  | .program _ _ phase=>phase
  | .asynchronous _ _ _=>0

theorem cycle_origin_keys_phase_bounded :
    cycleOriginKeys.all (fun key=>decide (key.programPhase<16))=true := by decide

theorem plain_program_phase (issuer : ThreadId) (start count : Nat) (point : ProgramPoint)
    (member : EventOrigin.program point∈plainOrigins issuer start count) : point.phase<16 := by
  obtain ⟨index,_,same⟩:=List.mem_map.mp member
  have phases:=congrArg ProgramPoint.phase (EventOrigin.program.inj same)
  change 0=point.phase at phases
  omega

theorem cycle_program_phase (issuer : ThreadId) (slice : Nat) (point : ProgramPoint)
    (member : EventOrigin.program point∈cycleNativeOrigins issuer slice) : point.phase<16 := by
  rw [cycle_native_origins_eq_keys] at member
  obtain ⟨key,keyMember,same⟩:=List.mem_map.mp member
  have bound : key.programPhase<16:=
    of_decide_eq_true (List.all_eq_true.mp cycle_origin_keys_phase_bounded key keyMember)
  cases key with
  | program clock slot phase=>
    have phases:=congrArg ProgramPoint.phase (EventOrigin.program.inj same)
    change phase=point.phase at phases
    change phase<16 at bound
    omega
  | asynchronous clock agent slot=>cases same

theorem thread_program_phase (p : Params) (thread : ThreadCoord (geometry p)) (point : ProgramPoint)
    (member : EventOrigin.program point∈threadNativeOrigins p thread) : point.phase<16 := by
  cases inactive : tileInactive p thread p.m p.n <;>
    simp only [threadNativeOrigins,inactive,↓reduceIte] at member
  · rcases List.mem_append.mp member with previous|output
    · rcases List.mem_append.mp previous with initial|loop
      · exact plain_program_phase _ 0 7 point initial
      · obtain ⟨slice,_,inSlice⟩:=loop_native_origins_cases _ (p.k.toNat/16) (.program point) loop
        exact cycle_program_phase _ slice point inSlice
    · exact plain_program_phase _ _ 5 point output
  · rcases List.mem_append.mp member with initial|exited
    · exact plain_program_phase _ 0 7 point initial
    · exact plain_program_phase _ 21 1 point exited

theorem observed_program_phase (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).programPoint id=some point) :
    point.phase<16 := by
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
  exact thread_program_phase p thread point member

theorem program_event_id_bound (g : ExecutionGraph SymbolicByte) (id : Nat) (point : ProgramPoint)
    (found : g.programPoint id=some point) : id<g.events.length := by
  cases eventHere : g.event? id with
  | none=>simp [ExecutionGraph.programPoint,eventHere] at found
  | some event=>exact (List.getElem?_eq_some_iff.mp eventHere).1

theorem witness_key_program {launch : KernelLaunch} (p : Params) (e : ObservedExecution launch)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (found : (e.toGraph rf co sc).programPoint id=some point) :
    witnessEventKey p e id=(16*(point.instruction+1)+point.phase)*(e.events.length+1)+id := by
  cases eventHere : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.programPoint,eventHere] at found
  | some event=>
    have hp : event.origin.programPoint=some point:=by
      simpa only [ExecutionGraph.programPoint,eventHere,Option.bind_some,Event.programPoint] using found
    have originEq : event.origin=.program point:=by
      cases origin : event.origin <;> simp_all [EventOrigin.programPoint]
    have actual : e.events[id]?=some event:=eventHere
    simp only [witnessEventKey,actual,witnessEventRank,originEq]

theorem key_block_strict (size first second firstRank secondRank : Nat)
    (bound : first<size) (less : firstRank<secondRank) :
    firstRank*(size+1)+first<secondRank*(size+1)+second := by
  have step : firstRank+1≤secondRank:=by omega
  have scaled:=Nat.mul_le_mul_right (size+1) step
  rw [Nat.add_mul,Nat.one_mul] at scaled
  omega

/-- Actual program order increases the chosen witness key. This checks one
REAL component of original causality; other causal generators remain to prove. -/
theorem observed_po_key_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat)
    (ordered : ((observed p profile initial a b pre).toGraph rf co sc).po first second) :
    witnessEventKey p (observed p profile initial a b pre) first<
      witnessEventKey p (observed p profile initial a b pre) second := by
  let e:=observed p profile initial a b pre
  let g:=e.toGraph rf co sc
  obtain ⟨firstPoint,secondPoint,firstHere,secondHere,relation⟩:=ordered
  have phaseBound:=observed_program_phase p profile initial a b pre rf co sc first firstPoint firstHere
  have rankLess : 16*(firstPoint.instruction+1)+firstPoint.phase<
      16*(secondPoint.instruction+1)+secondPoint.phase:=by
    simp only [ProgramPoint.before] at relation
    omega
  rw [witness_key_program p e rf co sc first firstPoint firstHere,
    witness_key_program p e rf co sc second secondPoint secondHere]
  exact key_block_strict e.events.length first second _ _
    (program_event_id_bound g first firstPoint firstHere) rankLess

#print axioms observed_program_phase
#print axioms observed_po_key_forward
end AmpereTiledMatmul.Witness
