import Kernels.AmpereTiledMatmul.WitnessWriteFinalProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem execution_active_writes (p : Params) (profile : MachineProfile) (c : ActiveInput p) :
    WritesIn p c ((observed p profile c.initial c.a c.b c.pre).execution.finalState c.thread) := by
  have contextEq : (⟨c.initial,c.a,c.b,c.pre,c.thread,c.active⟩ : ActiveInput p)=c:=by cases c;rfl
  have actual:=actual_final_writes p profile c
  simpa only [observed,execution,ExecutionCandidate.finalState,kernel,c.active,↓reduceDIte,
    ↓reduceIte,Bool.false_eq_true,contextEq,runState] using actual

theorem execution_inactive_no_writes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (inactive : tileInactive p thread p.m p.n=true) :
    NoMemoryWrites ((observed p profile initial a b pre).execution.finalState thread) := by
  have actual:=inactive_final_no_writes p profile thread defaultTail inactive
  simpa only [observed,execution,ExecutionCandidate.finalState,kernel,inactive,↓reduceDIte,
    ↓reduceIte,Bool.true_eq_false,runState] using actual

/-- Classify a write from the actual full observed graph, without any
Consistent/CandidateConstraints premise. Observer events remain present. -/
theorem graph_positive_write (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).memory? id=some operation)
    (written : operation.write=some access) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (event : Event SymbolicByte),
      ((observed p profile initial a b pre).toGraph rf co sc).event? id=some event ∧
      PositiveWriteAt p ⟨initial,a,b,pre,thread,active⟩ event access := by
  let e:=observed p profile initial a b pre
  rcases graph_memory_cases p profile initial e rf co sc id operation found with
    ⟨thread,event,member,here,memory⟩|⟨site,_,observer,_⟩
  · cases active : tileInactive p thread p.m p.n with
    | false=>
      let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
      have inventory:=execution_active_writes p profile c
      exact ⟨thread,active,event,here,inventory event operation access member memory written⟩
    | true=>
      exact False.elim (execution_inactive_no_writes p profile initial a b pre thread active
        event operation access member memory written)
  · rw [observer] at written
    cases written

theorem positive_copy_memory (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (isB : Bool) (event : Event SymbolicByte)
    (access : MemoryAccess SymbolicByte)
    (classified : SharedCopyWriteAt p c.thread isB ((if isB then 79 else 78)+15*slice.val) event access) :
    event.memory?=some ⟨.gpuThread ((geometry p).threadId c.thread),.store,
      ⟨.weak,none,.generic⟩,none,some access⟩ := by
  simp only [Event.memory?,classified.2.1]

theorem positive_output_memory (p : Params) (c : ActiveInput p) (i : Fin 4)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (eventEq : event=⟨.program ⟨(geometry p).threadId c.thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
      .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,
        none,some (outputAccess p c (finalAccumulator p c) i)⟩⟩)
    (accessEq : access=outputAccess p c (finalAccumulator p c) i) :
    event.memory?=some ⟨.gpuThread ((geometry p).threadId c.thread),.store,
      ⟨.weak,none,.generic⟩,none,some access⟩ := by
  rw [eventEq,accessEq]
  rfl

theorem positive_write_memory (p : Params) (c : ActiveInput p)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (classified : PositiveWriteAt p c event access) :
    event.memory?=some ⟨.gpuThread ((geometry p).threadId c.thread),.store,
      ⟨.weak,none,.generic⟩,none,some access⟩ := by
  rcases classified with ⟨slice,isB,copy⟩|⟨i,eventEq,accessEq⟩
  · exact positive_copy_memory p c slice isB event access copy
  · exact positive_output_memory p c i event access eventEq accessEq

#print axioms graph_positive_write
#print axioms positive_write_memory
end AmpereTiledMatmul.Witness
