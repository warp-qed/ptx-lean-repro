import Kernels.MoECombine.MemoryEventsProof

namespace MoECombine.HistoryTrace
open PTX.Model
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Actual control/trace recovery from direct entry parameters and completion.
No local Consistent,mathematical input values or strengthened Pre is used.
The original kernel certificate and its proof modules remain unchanged. -/
theorem completed_parameter_registers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (runState p profile thread (e.execution.oracle thread) 5).registers (slotDst slot)=
      some (parameterArguments p slot).value := by
  exact actual_parameter_register p profile thread (e.execution.oracle thread) slot

theorem completed_row_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    runState p profile thread (e.execution.oracle thread) 15=
      afterRowGuard p thread (runState p profile thread (e.execution.oracle thread) 5) p.arena.n := by
  obtain ⟨hpc,hs,_⟩:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 5 (by omega)
  have hr : (runState p profile thread (e.execution.oracle thread) 5).registers 2=
      some (.bits 32 p.arena.n) := by
    simpa [slotDst,parameterArguments] using
      completed_parameter_registers p profile initial e complete thread 3
  exact row_guard_of_coordinate_prefix p profile thread (e.execution.oracle thread) _ p.arena.n hpc hs hr
    (complete_coordinates p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      (complete thread) 8 (by omega))

theorem completed_col_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) :
    runState p profile thread (e.execution.oracle thread) 17=
      afterColGuard p thread (runState p profile thread (e.execution.oracle thread) 5) p.arena.n p.arena.h := by
  obtain ⟨hpc,hs,_⟩:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 5 (by omega)
  have hr : (runState p profile thread (e.execution.oracle thread) 5).registers 3=
      some (.bits 32 p.arena.h) := by
    simpa [slotDst,parameterArguments] using
      completed_parameter_registers p profile initial e complete thread 4
  exact col_guard_of_row_prefix p profile thread (e.execution.oracle thread) _ p.arena.n p.arena.h
    hpc hs hr activeRow (completed_row_guard p profile initial e complete thread)

theorem completed_active_entry (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    runState p profile thread (e.execution.oracle thread) 24=
      activeEntry p thread (runState p profile thread (e.execution.oracle thread) 5) := by
  let s:=runState p profile thread (e.execution.oracle thread) 5
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 5 (by omega)
  have frame:=active_guard_frame p thread s p.arena.n p.arena.h activeRow activeCol
  have indices:=guard_indices p thread s p.arena.n p.arena.h
  have parameters : ∀ slot : ParameterSlot,(afterColGuard p thread s p.arena.n p.arena.h).registers
      (slotDst slot)=some (parameterArguments p slot).value := by
    intro slot
    rw [guard_keeps_parameter_registers]
    exact completed_parameter_registers p profile initial e complete thread slot
  exact run_address_of_prefix p profile thread (e.execution.oracle thread)
    (afterColGuard p thread s p.arena.n p.arena.h) 17
    (rowWord p thread) (colWord p thread) p.arena.h
    (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8)
    (frame.2.1.trans base.2.1) (by rw [frame.1,base.1]) indices.2 indices.1
    (parameters 4) (parameters 0) (parameters 1) (parameters 2)
    (completed_col_guard p profile initial e complete thread activeRow) 7 (by omega)

theorem completed_active_run (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    ∃ (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte),
      e.execution.oracle thread 0=.scalar (.real .f32 left) ∧
      e.execution.oracle thread 1=.scalar (.real .f32 right) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (p.arena.pointer 6+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
        ⟨4,by decide,realBytes .f32 left⟩ 4=.ok readA ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (p.arena.pointer 7+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
        ⟨4,by decide,realBytes .f32 right⟩ 4=.ok readB ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (p.arena.pointer 8+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
        ⟨4,by decide,realBytes .f32 (left+right)⟩ 4=.ok write ∧
      29≤e.execution.steps thread ∧
      runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)=
        activeFinal p thread (runState p profile thread (e.execution.oracle thread) 5)
          left right readA readB write := by
  let s:=runState p profile thread (e.execution.oracle thread) 5
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 5 (by omega)
  have frame:=active_entry_frame p thread s activeRow activeCol
  have registers:=address_registers (afterColGuard p thread s p.arena.n p.arena.h)
    (rowWord p thread) (colWord p thread) p.arena.h
    (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8)
  obtain ⟨left,right,readA,readB,write,oA,oB,aA,aB,aW,bound,final⟩:=
    complete_active_body p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      (activeEntry p thread s)
      (p.arena.pointer 6+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      (p.arena.pointer 7+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      (p.arena.pointer 8+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      (complete thread) (completed_active_entry p profile initial e complete
        thread activeRow activeCol)
      (frame.2.1.trans base.2.1) (by rw [frame.1,base.1])
      registers.1 registers.2.1 registers.2.2
  rw [frame.2.2.1,base.2.2.1] at oA oB
  exact ⟨left,right,readA,readB,write,oA,oB,aA,aB,aW,bound,final⟩

theorem completed_thread_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    ∃ d : ThreadData,d.valid p thread ∧ d.launchAndQueries p (e.execution.oracle thread) ∧
      runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)=d.final p thread := by
  obtain ⟨answers,oracle,states⟩:=complete_parameter_normal_form p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)
  have values : ∀ slot,(answers slot).value=(parameterArguments p slot).value:=oracle
  have rowGuard:=completed_row_guard p profile initial e complete thread
  cases hr : rowInactive p thread p.arena.n with
  | true=>
    obtain ⟨bound,final⟩:=complete_row_inactive p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread) rowGuard hr
    let d : ThreadData:=⟨answers,.rowInactive⟩
    refine ⟨d,⟨values,hr⟩,⟨oracle,trivial⟩,?_⟩
    simpa only [d,ThreadData.final,ThreadData.state,states 5 (by omega)] using final
  | false=>
    have colGuard:=completed_col_guard p profile initial e complete thread hr
    cases hc : colInactive p thread p.arena.h with
    | true=>
      obtain ⟨bound,final⟩:=complete_col_inactive p profile thread (e.execution.oracle thread)
        (e.execution.steps thread) (complete thread) colGuard hr hc
      let d : ThreadData:=⟨answers,.colInactive⟩
      refine ⟨d,⟨values,hr,hc⟩,⟨oracle,trivial⟩,?_⟩
      simpa only [d,ThreadData.final,ThreadData.state,states 5 (by omega)] using final
    | false=>
      obtain ⟨left,right,readA,readB,write,oA,oB,aA,aB,aW,bound,final⟩:=
        completed_active_run p profile initial e complete thread hr hc
      let d : ThreadData:=⟨answers,.active left right readA readB write⟩
      refine ⟨d,⟨values,hr,hc,aA,aB,aW⟩,⟨oracle,oA,oB⟩,?_⟩
      simpa only [d,ThreadData.final,ThreadData.state,states 5 (by omega)] using final

theorem completed_event_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) (answer : ParameterArgument slot),
      op=parameterOperation p thread slot answer) ∨
    (∃ (thread : ThreadCoord (geometry p)) (d : ThreadData),d.valid p thread ∧
      d.launchAndQueries p (e.execution.oracle thread) ∧ e.execution.finalState thread=d.final p thread ∧
      ∃ (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte),
        d.outcome=.active left right read0 read1 write ∧
        ((op=inputOperation p thread read0 ∧
            (e.toGraph rf co sc).event? id=some (inputEvent p thread 25 read0)) ∨
         (op=inputOperation p thread read1 ∧
            (e.toGraph rf co sc).event? id=some (inputEvent p thread 26 read1)) ∨
         (op=outputOperation p thread write ∧
            (e.toGraph rf co sc).event? id=some (outputEvent p thread write)))) ∨
    (∃ site ∈ e.domain.sites,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (e.toGraph rf co sc).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) := by
  cases he : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    have member : event∈e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
    rcases member with ((hstart | hraw) | hend) | hobs
    · subst event;cases hm
    · obtain ⟨thread,ht⟩:=(e.execution.event_mem event).mp hraw
      obtain ⟨d,hd,ha,hfinal⟩:=completed_thread_data p profile initial e complete thread
      have hf : e.execution.finalState thread=d.final p thread := hfinal
      change event∈(runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events at ht
      rw [hfinal,final_events p thread d hd] at ht
      simp only [ThreadData.events,List.mem_append,List.mem_singleton] at ht
      rcases ht with ((hstart | hparam) | hactive) | hexit
      · subst event;cases hm
      · obtain ⟨slot,_,eq⟩:=List.mem_map.mp hparam
        subst event
        exact Or.inl ⟨thread,slot,d.answers slot,(Option.some.inj hm).symm⟩
      · cases kind : d.outcome with
        | rowInactive=>simp [kind] at hactive
        | colInactive=>simp [kind] at hactive
        | active left right read0 read1 write=>
          simp only [kind,List.mem_cons,List.not_mem_nil,or_false] at hactive
          rcases hactive with readZero | readOne | written
          · subst event
            exact Or.inr (Or.inl ⟨thread,d,hd,ha,hf,left,right,read0,read1,write,kind,
              Or.inl ⟨(Option.some.inj hm).symm,rfl⟩⟩)
          · subst event
            exact Or.inr (Or.inl ⟨thread,d,hd,ha,hf,left,right,read0,read1,write,kind,
              Or.inr (Or.inl ⟨(Option.some.inj hm).symm,rfl⟩)⟩)
          · subst event
            exact Or.inr (Or.inl ⟨thread,d,hd,ha,hf,left,right,read0,read1,write,kind,
              Or.inr (Or.inr ⟨(Option.some.inj hm).symm,rfl⟩)⟩)
      · subst event;cases hm
    · subst event;cases hm
    · obtain ⟨site,hs,eq⟩:=List.mem_map.mp hobs
      subst event
      exact Or.inr (Or.inr ⟨site,hs,(Option.some.inj hm).symm,rfl⟩)

theorem completed_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (d : ThreadData) (left right : ℝ)
      (read0 read1 write : MemoryAccess SymbolicByte),
      d.valid p thread ∧ d.launchAndQueries p (e.execution.oracle thread) ∧
      d.outcome=.active left right read0 read1 write ∧
      e.execution.finalState thread=d.final p thread ∧
      (e.toGraph rf co sc).event? id=some (outputEvent p thread write) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (p.arena.pointer 8+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
        ⟨4,by decide,realBytes .f32 (left+right)⟩ 4=.ok write ∧
      write.atPhysical (memory p).layout byte value := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at hphysical
  rcases completed_event_memory_cases p profile initial e complete rf co sc id op hm with
    ⟨thread,slot,answer,rfl⟩ |
      ⟨thread,d,hd,ha,hfinal,left,right,read0,read1,write,kind,kinds⟩ |
      ⟨site,hs,rfl,he⟩
  · cases hw
  · rcases kinds with ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
    · cases hw
    · cases hw
    · have same : access=write := (Option.some.inj hw).symm
      subst access
      have valid:=hd.2
      rw [kind] at valid
      exact ⟨thread,d,left,right,read0,read1,write,hd,ha,kind,hfinal,he,valid.2.2.2.2,hphysical⟩
  · cases hw

#print axioms completed_parameter_registers
#print axioms completed_row_guard
#print axioms completed_col_guard
#print axioms completed_active_entry
#print axioms completed_active_run
#print axioms completed_thread_data
#print axioms completed_event_memory_cases
#print axioms completed_write_global_access
end MoECombine.HistoryTrace
