
import Kernels.FlashAttention.WitnessTraceProof
namespace FlashAttention.Witness
open PTX.Model
open FlashAttention.Outer

theorem execution_thread_trace (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p)) :
    (execution p profile initial q k v alpha).threadEvents thread=
        (parameterPrefix p thread (parameterArguments p alpha) 8).events++[exitEvent p thread 19] ∨
    (execution p profile initial q k v alpha).threadEvents thread=
        (parameterPrefix p thread (parameterArguments p alpha) 8).events++[exitEvent p thread 21] ∨
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat),
      (execution p profile initial q k v alpha).threadEvents thread=
        activeEvents p initial q k v alpha pre thread hr hc := by
  have actual : (execution p profile initial q k v alpha).threadEvents thread=
      (runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (steps p thread)).events:=rfl
  rw [actual]
  cases hrow : rowInactive p thread p.m with
  | true=>
    apply Or.inl
    simp only [steps,hrow,reduceIte]
    exact row_out_trace p profile initial q k v alpha pre thread hrow
  | false=>
    cases hcol : colInactive p thread p.d with
    | true=>
      apply Or.inr
      apply Or.inl
      simp only [steps,hrow,hcol,Bool.false_eq_true,reduceIte]
      exact col_out_trace p profile initial q k v alpha pre thread hrow hcol
    | false=>
      apply Or.inr
      apply Or.inr
      refine ⟨active_row_lt p thread pre.rowNoWrap hrow,active_col_lt p thread pre.colNoWrap hcol,?_⟩
      simp only [steps,hrow,hcol,Bool.false_eq_true,reduceIte]
      exact active_trace p profile initial q k v alpha pre thread _ _

def startEvent (p : Params) (thread : ThreadCoord (geometry p)) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩

noncomputable def parameterEvent (p : Params) (alpha : ℝ) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,slot.val+1,0,0⟩,
    .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
      some (parameterAccess p slot (parameterArguments p alpha slot).encoded (parameterArguments p alpha slot).size),none⟩⟩

theorem parameter_event_cases (p : Params) (alpha : ℝ) (thread : ThreadCoord (geometry p)) :
    ∀ count,count≤8 → ∀ event,
      event∈(parameterPrefix p thread (parameterArguments p alpha) count).events →
      event=startEvent p thread ∨ ∃ slot : ParameterSlot,slot.val<count ∧ event=parameterEvent p alpha thread slot := by
  intro count bound
  induction count with
  | zero=>
    intro event member
    change event∈[startEvent p thread] at member
    exact Or.inl (List.mem_singleton.mp member)
  | succ count ih=>
    intro event member
    have less : count<8:=by omega
    let slot : ParameterSlot:=⟨count,less⟩
    have clock : (parameterPrefix p thread (parameterArguments p alpha) count).instruction=count+1 :=
      (parameter_prefix_frame p thread (parameterArguments p alpha) count (by omega)).2.2.2
    simp only [parameterPrefix,less,reduceDIte,parameterResult,MachineState.write,
      MachineState.emitMemory,MachineState.advance] at member
    rcases List.mem_append.mp member with old|fresh
    · rcases ih (by omega) event old with start|⟨slot,prior,equal⟩
      · exact Or.inl start
      · exact Or.inr ⟨slot,by omega,equal⟩
    · simp only [List.mem_singleton] at fresh
      exact Or.inr ⟨slot,by dsimp [slot];omega,by simpa only [clock,parameterEvent,slot] using fresh⟩

#print axioms execution_thread_trace
#print axioms parameter_event_cases

theorem dot_event_cases (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (key : Fin p.n.toNat) (instruction : Nat) :
    ∀ count,count≤p.d.toNat → ∀ event,
      event∈Dot.historyEvents p thread instruction
        (dotHistory p initial q k v alpha pre ⟨row p thread,hr⟩ key count) →
      ∃ d : Fin p.d.toNat,d.val<count ∧
        (event=Dot.inputEvent p thread (instruction+9*d.val+2)
          (dotData p initial q k v alpha pre ⟨row p thread,hr⟩ key d).readA ∨
         event=Dot.inputEvent p thread (instruction+9*d.val+3)
          (dotData p initial q k v alpha pre ⟨row p thread,hr⟩ key d).readB) := by
  intro count bound
  induction count with
  | zero=>
    intro event member
    simp [dotHistory,Dot.historyEvents] at member
  | succ count ih=>
    intro event member
    have less : count<p.d.toNat:=by omega
    simp only [dotHistory,less,reduceDIte,Dot.historyEvents] at member
    rw [dot_history_length p initial q k v alpha pre _ key count (by omega)] at member
    rcases List.mem_append.mp member with old|fresh
    · obtain ⟨d,prior,equal⟩:=ih (by omega) event old
      exact ⟨d,by omega,equal⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
      exact ⟨⟨count,less⟩,by simp,fresh⟩

theorem outer_event_cases (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    ∀ count,count≤p.n.toNat → ∀ event,
      event∈outerEvents p initial q k v alpha pre thread hr hc count →
      ∃ key : Fin p.n.toNat,key.val<count ∧
        event∈iterationEvents p initial q k v alpha pre thread hr hc key (loopTime p key.val+1) := by
  intro count bound
  induction count with
  | zero=>
    intro event member
    simp [outerEvents] at member
  | succ count ih=>
    intro event member
    have less : count<p.n.toNat:=by omega
    simp only [outerEvents,less,reduceDIte] at member
    rcases List.mem_append.mp member with old|fresh
    · obtain ⟨key,prior,member⟩:=ih (by omega) event old
      exact ⟨key,by omega,member⟩
    · exact ⟨⟨count,less⟩,by simp,fresh⟩

#print axioms dot_event_cases
#print axioms outer_event_cases


/-- A proved classification of generated witness events, not an additional
execution or consistency premise. -/
inductive EventCase (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p)) : Event SymbolicByte → Prop where
  | start : EventCase p initial q k v alpha pre thread (startEvent p thread)
  | parameter (slot : ParameterSlot) :
      EventCase p initial q k v alpha pre thread (parameterEvent p alpha thread slot)
  | qLoad (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
      (key : Fin p.n.toNat) (d : Fin p.d.toNat) :
      EventCase p initial q k v alpha pre thread
        (Dot.inputEvent p thread (loopTime p key.val+1+6+9*d.val+2)
          (dotData p initial q k v alpha pre ⟨row p thread,hr⟩ key d).readA)
  | kLoad (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
      (key : Fin p.n.toNat) (d : Fin p.d.toNat) :
      EventCase p initial q k v alpha pre thread
        (Dot.inputEvent p thread (loopTime p key.val+1+6+9*d.val+3)
          (dotData p initial q k v alpha pre ⟨row p thread,hr⟩ key d).readB)
  | vLoad (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) (key : Fin p.n.toNat) :
      EventCase p initial q k v alpha pre thread
        (Dot.inputEvent p thread (loopTime p key.val+1+9+9*p.d.toNat)
          (bufferAccess p .v ⟨key.val*p.d.toNat+col p thread,matrix_cell_lt key.isLt hc⟩
            (v key ⟨col p thread,hc⟩) (pre.noWrap .v)))
  | output (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
      EventCase p initial q k v alpha pre thread
        (outputEvent p thread (loopTime p p.n.toNat+4)
          (bufferAccess p .o (outputCell p thread hr hc) (outputValue p q k v alpha thread hr hc) (pre.noWrap .o)))
  | rowExit : EventCase p initial q k v alpha pre thread (exitEvent p thread 19)
  | colExit : EventCase p initial q k v alpha pre thread (exitEvent p thread 21)
  | activeExit : EventCase p initial q k v alpha pre thread (exitEvent p thread (loopTime p p.n.toNat+5))

theorem iteration_event_classified (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) (key : Fin p.n.toNat)
    (event : Event SymbolicByte)
    (member : event∈iterationEvents p initial q k v alpha pre thread hr hc key (loopTime p key.val+1)) :
    EventCase p initial q k v alpha pre thread event := by
  simp only [iterationEvents,dotEvents] at member
  rcases List.mem_append.mp member with dot|value
  · obtain ⟨d,_,equal⟩:=dot_event_cases p initial q k v alpha pre thread hr key
      (loopTime p key.val+1+6) p.d.toNat (by omega) event dot
    rcases equal with rfl|rfl
    · exact .qLoad hr hc key d
    · exact .kLoad hr hc key d
  · simp only [List.mem_singleton] at value
    subst event
    exact .vLoad hr hc key

theorem execution_event_classified (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (event : Event SymbolicByte) (member : event∈(execution p profile initial q k v alpha).threadEvents thread) :
    EventCase p initial q k v alpha pre thread event := by
  have parameters (event : Event SymbolicByte)
      (member : event∈(parameterPrefix p thread (parameterArguments p alpha) 8).events) :
      EventCase p initial q k v alpha pre thread event := by
    rcases parameter_event_cases p alpha thread 8 (by omega) event member with rfl|⟨slot,_,rfl⟩
    · exact .start
    · exact .parameter slot
  rcases execution_thread_trace p profile initial q k v alpha pre thread with rowOut|colOut|⟨hr,hc,active⟩
  · rw [rowOut] at member
    rcases List.mem_append.mp member with prior|last
    · exact parameters event prior
    · simp only [List.mem_singleton] at last
      subst event
      exact .rowExit
  · rw [colOut] at member
    rcases List.mem_append.mp member with prior|last
    · exact parameters event prior
    · simp only [List.mem_singleton] at last
      subst event
      exact .colExit
  · rw [active] at member
    simp only [activeEvents] at member
    rcases List.mem_append.mp member with prior|last
    · rcases List.mem_append.mp prior with params|outer
      · exact parameters event params
      · obtain ⟨key,_,inner⟩:=outer_event_cases p initial q k v alpha pre thread hr hc
          p.n.toNat (by omega) event outer
        exact iteration_event_classified p initial q k v alpha pre thread hr hc key event inner
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at last
      rcases last with rfl|rfl
      · exact .output hr hc
      · exact .activeExit

#print axioms iteration_event_classified
#print axioms execution_event_classified


theorem event_case_basic (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (event : Event SymbolicByte) (classification : EventCase p initial q k v alpha pre thread event) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false := by
  cases classification <;>
    simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,EventOrigin.participant,
      startEvent,parameterEvent,Dot.inputEvent,outputEvent,exitEvent]

theorem observed_event_partition (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((observed p profile initial q k v alpha pre).toGraph rf co sc).event? id=some event) :
    event=⟨.boundary (geometry p).launch,.boundary .kernelStart⟩ ∨
    (∃ thread,EventCase p initial q k v alpha pre thread event) ∨
    event=⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ ∨
    (∃ site∈observationSites p,event=
      observerEvent (geometry p).launch site (resultMemory p initial q k v alpha site.physical)) := by
  have member : event∈(observed p profile initial q k v alpha pre).events:=List.mem_of_getElem? he
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start|raw)|finish)|observer
  · exact Or.inl start
  · obtain ⟨thread,present⟩:=((observed p profile initial q k v alpha pre).execution.event_mem event).mp raw
    change event∈(execution p profile initial q k v alpha).threadEvents thread at present
    exact Or.inr (Or.inl ⟨thread,execution_event_classified p profile initial q k v alpha pre thread event present⟩)
  · exact Or.inr (Or.inr (Or.inl finish))
  · obtain ⟨site,hs,rfl⟩:=List.mem_map.mp observer
    exact Or.inr (Or.inr (Or.inr ⟨site,hs,rfl⟩))

theorem observed_event_basic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((observed p profile initial q k v alpha pre).toGraph rf co sc).event? id=some event) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false := by
  rcases observed_event_partition p profile initial q k v alpha pre rf co sc id event he with
    rfl|⟨thread,classification⟩|rfl|⟨site,hs,rfl⟩
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · exact event_case_basic p initial q k v alpha pre thread event classification
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,observerEvent,EventOrigin.participant]

#print axioms event_case_basic
#print axioms observed_event_partition
#print axioms observed_event_basic

end FlashAttention.Witness
