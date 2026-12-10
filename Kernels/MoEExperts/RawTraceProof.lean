import Kernels.MoEExperts.MemoryEventsProof

namespace MoEExperts.HistoryTrace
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
    (runState p profile thread (e.execution.oracle thread) 9).registers (slotDst slot)=
      some (parameterArguments p slot).value := by
  exact actual_parameter_register p profile thread (e.execution.oracle thread) slot

theorem completed_row_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    runState p profile thread (e.execution.oracle thread) 20=
      afterRowGuard p thread (runState p profile thread (e.execution.oracle thread) 9) p.arena.n := by
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 9 (by omega)
  have nReg : (runState p profile thread (e.execution.oracle thread) 9).registers 5=some (.bits 32 p.arena.n) :=
    completed_parameter_registers p profile initial e complete thread 6
  exact row_guard_of_coordinate_prefix p profile thread (e.execution.oracle thread) _ p.arena.n
    base.1 base.2.1 nReg (complete_expert_coordinate p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread))

theorem completed_col_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) :
    runState p profile thread (e.execution.oracle thread) 22=
      afterColGuard p thread (runState p profile thread (e.execution.oracle thread) 9) p.arena.n p.arena.h := by
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 9 (by omega)
  have hReg : (runState p profile thread (e.execution.oracle thread) 9).registers 7=some (.bits 32 p.arena.h) :=
    completed_parameter_registers p profile initial e complete thread 8
  exact col_guard_of_row_prefix p profile thread (e.execution.oracle thread) _ p.arena.n p.arena.h
    base.1 base.2.1 hReg activeRow
    (completed_row_guard p profile initial e complete thread)

theorem completed_header_prefix (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    runState p profile thread (e.execution.oracle thread) 27=
      headerPrefix p thread (afterColGuard p thread
        (runState p profile thread (e.execution.oracle thread) 9) p.arena.n p.arena.h) 5 := by
  let s:=runState p profile thread (e.execution.oracle thread) 9
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 9 (by omega)
  have frame:=active_guard_frame p thread s p.arena.n p.arena.h activeRow activeCol
  have indices:=guard_indices p thread s p.arena.n p.arena.h
  have params : ∀ slot : ParameterSlot,
      (afterColGuard p thread s p.arena.n p.arena.h).registers (slotDst slot)=some (parameterArguments p slot).value := by
    intro slot
    rw [guard_keeps_parameter_registers]
    exact completed_parameter_registers p profile initial e complete thread slot
  exact run_header_of_prefix p profile thread (e.execution.oracle thread)
    (afterColGuard p thread s p.arena.n p.arena.h) 22
    (by rw [frame.1,base.1]) (frame.2.1.trans base.2.1) indices.2.2 indices.2.1
    (params 0) (params 2) (params 3) (params 4) (params 5)
    (completed_col_guard p profile initial e complete thread activeRow) 5 (by omega)

theorem completed_route_dispatch (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    ∃ (value : BitVec 32) (access : MemoryAccess SymbolicByte),
      e.execution.oracle thread 0=.scalar (.bits 32 value) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (p.arena.pointer 2+routeOffset p thread) (encodeInteger .w32 value) 4=.ok access ∧
      runState p profile thread (e.execution.oracle thread) 31=
        routeStageState p thread (runState p profile thread (e.execution.oracle thread) 9) value access := by
  let s:=runState p profile thread (e.execution.oracle thread) 9
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 9 (by omega)
  have frame:=header_state_frame p thread s activeRow activeCol
  have selected:=header_registers p thread (afterColGuard p thread s p.arena.n p.arena.h)
  obtain ⟨raw,value,access,pointer,answer,actual,loaded⟩:=complete_route_read p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (headerState p thread s) (complete thread)
    (completed_header_prefix p profile initial e complete thread activeRow activeCol)
    (by rw [frame.1,base.1]) (frame.2.1.trans base.2.1)
  have pointerReg : (headerState p thread s).registers 48=
      some (.bits 64 (p.arena.pointer 2+routeOffset p thread)):=selected.2.2
  have expectedPointer : (headerState p thread s).memoryPointer (geometry p) thread routeLoad.address=
      .ok (p.arena.pointer 2+routeOffset p thread):=by
    simp [routeLoad,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
      pointerReg,bind,Except.bind,pure,Except.pure]
  have same : raw=p.arena.pointer 2+routeOffset p thread:=Except.ok.inj (pointer.symm.trans expectedPointer)
  subst raw
  have valueHere : (routeResult p thread (headerState p thread s) value access).registers 17=some (.bits 32 value):=by
    simp [routeResult,MachineState.write,PTX.put]
  have expertHere : (routeResult p thread (headerState p thread s) value access).registers 16=
      some (.bits 32 (expertWord p thread)):=
    (route_result_register_frame p thread (headerState p thread s) value access 16 (by decide)).trans
      (header_state_indices p thread s).2.2
  have dispatch:=route_dispatch_of_prefix p profile thread (e.execution.oracle thread)
    (routeResult p thread (headerState p thread s) value access) value
    (by change (headerState p thread s).pc+1=28;rw [frame.1,base.1])
    (frame.2.1.trans base.2.1) expertHere valueHere loaded
  rw [frame.2.2.1,base.2.2.1] at answer
  exact ⟨value,access,answer,actual,dispatch⟩

theorem completed_thread_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    ∃ d : ThreadData,d.valid p thread (e.execution.oracle thread) ∧ d.launchAndQueries p (e.execution.oracle thread) ∧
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
    simpa only [d,ThreadData.final,unselectedFinal,ThreadData.state,states 9 (by omega)] using final
  | false=>
    have colGuard:=completed_col_guard p profile initial e complete thread hr
    cases hc : colInactive p thread p.arena.h with
    | true=>
      obtain ⟨bound,final⟩:=complete_col_inactive p profile thread (e.execution.oracle thread)
        (e.execution.steps thread) (complete thread) colGuard hr hc
      let d : ThreadData:=⟨answers,.colInactive⟩
      refine ⟨d,⟨values,hr,hc⟩,⟨oracle,trivial⟩,?_⟩
      simpa only [d,ThreadData.final,unselectedFinal,ThreadData.state,states 9 (by omega)] using final
    | false=>
      obtain ⟨value,route,query,access,reached⟩:=completed_route_dispatch p profile initial e complete thread hr hc
      have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
        (e.execution.steps thread) (complete thread) 9 (by omega)
      have params : ∀ slot : ParameterSlot,
          (runState p profile thread (e.execution.oracle thread) 9).registers (slotDst slot)=
            some (parameterArguments p slot).value:=
        completed_parameter_registers p profile initial e complete thread
      cases selected : routeDifferent p thread value with
      | true=>
        obtain ⟨write,actual,bound,final⟩:=complete_unselected_route p profile thread (e.execution.oracle thread)
          (e.execution.steps thread) _ value route base.2.1 params hr hc selected (complete thread) reached
        let d : ThreadData:=⟨answers,.unselected value route write⟩
        refine ⟨d,⟨values,hr,hc,selected,access,actual⟩,⟨oracle,query⟩,?_⟩
        simpa only [d,ThreadData.final,unselectedFinal,ThreadData.state,states 9 (by omega)] using final
      | false=>
        obtain ⟨history,write,length,valid,actual,bound,final⟩:=complete_selected_route p profile thread
          (e.execution.oracle thread) (e.execution.steps thread) _ value route base.1 base.2.1 params
          hr hc selected (complete thread) reached
        let d : ThreadData:=⟨answers,.selected value route history write⟩
        refine ⟨d,⟨values,hr,hc,selected,access,length,?_,actual⟩,⟨oracle,query⟩,?_⟩
        · simpa only [d,ThreadData.state,states 9 (by omega)] using valid
        · simpa only [d,ThreadData.final,unselectedFinal,ThreadData.state,states 9 (by omega)] using final

theorem completed_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (acc : ℝ) (clock : Nat) (access : MemoryAccess SymbolicByte),
      rowInactive p thread p.arena.n=false ∧ colInactive p thread p.arena.h=false ∧
      (e.toGraph rf co sc).event? id=some (outputEvent p thread clock access) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputAddress (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread))
        ⟨4,by decide,realBytes .f32 acc⟩ 4=.ok access ∧
      access.atPhysical (memory p).layout byte value:= by
  obtain ⟨op,hm,access,hw,physical⟩:=written
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at physical
  cases he : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at hm
  | some event=>
    have operation : event.memory?=some op:=by simpa [ExecutionGraph.memory?,he] using hm
    have writesHere : event.memory?.bind MemoryOperation.write=some access:=by rw [operation];exact hw
    have member : event∈e.events:=List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
    rcases member with ((hstart|hraw)|hend)|hobserver
    · subst event;simp [Event.memory?] at writesHere
    · obtain ⟨thread,ht⟩:=(e.execution.event_mem event).mp hraw
      obtain ⟨d,valid,answers,final⟩:=completed_thread_data p profile initial e complete thread
      change event∈(runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events at ht
      rw [final,final_events p thread d (e.execution.oracle thread) valid] at ht
      obtain ⟨acc,clock,hr,hc,actual,same⟩:=thread_event_write_cases p thread d
        (e.execution.oracle thread) valid event access ht writesHere
      exact ⟨thread,acc,clock,access,hr,hc,by simpa only [same] using he,actual,physical⟩
    · subst event;simp [Event.memory?] at writesHere
    · obtain ⟨site,hs,same⟩:=List.mem_map.mp hobserver
      subst event
      simp [observerEvent,Event.memory?] at writesHere

#print axioms completed_parameter_registers
#print axioms completed_row_guard
#print axioms completed_col_guard
#print axioms completed_header_prefix
#print axioms completed_route_dispatch
#print axioms completed_thread_data
#print axioms completed_write_global_access
end MoEExperts.HistoryTrace
