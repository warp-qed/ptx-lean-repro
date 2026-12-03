
import Kernels.FlashAttention.WitnessSourceProof
namespace FlashAttention.Witness
open PTX.Model
theorem event_case_origin_program (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (event : Event SymbolicByte) (classification : EventCase p initial q k v alpha pre thread event) :
    ∃ point,event.origin=.program point := by
  cases classification <;> exact ⟨_,rfl⟩
theorem event_position (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((observed p profile initial q k v alpha pre).toGraph rf co sc).event? id=some event) :
    (id=0 ∧ event=⟨.boundary (geometry p).launch,.boundary .kernelStart⟩) ∨
    (0 < id ∧ id < 1+(execution p profile initial q k v alpha).events.length ∧
      ∃ point,event.origin=.program point) ∨
    (id=1+(execution p profile initial q k v alpha).events.length ∧
      event=⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩) ∨
    (1+(execution p profile initial q k v alpha).events.length < id ∧
      ∃ site ∈ observationSites p,event=
        observerEvent (geometry p).launch site (resultMemory p initial q k v alpha site.physical)) := by
  let e:=observed p profile initial q k v alpha pre
  have hes : e.events=
      ⟨.boundary (geometry p).launch,.boundary .kernelStart⟩::
        (e.execution.events++⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩::e.observerEvents) := by
    simp [ObservedExecution.events,List.append_assoc,e,kernel]
  change e.events[id]?=some event at he
  rw [hes] at he
  cases id with
  | zero=>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at he
    exact Or.inl ⟨rfl,he.symm⟩
  | succ n=>
    simp only [List.getElem?_cons_succ] at he
    by_cases hn : n<e.execution.events.length
    · simp only [List.getElem?_append,hn,↓reduceIte] at he
      have hm:=List.mem_of_getElem? he
      obtain ⟨thread,ht⟩:=(e.execution.event_mem event).mp hm
      change event ∈ (execution p profile initial q k v alpha).threadEvents thread at ht
      have classification:=execution_event_classified p profile initial q k v alpha pre thread event ht
      exact Or.inr (Or.inl ⟨by omega,by change n+1<1+e.execution.events.length;omega,
        event_case_origin_program p initial q k v alpha pre thread event classification⟩)
    · simp only [List.getElem?_append,hn,↓reduceIte] at he
      by_cases heq : n=e.execution.events.length
      · rw [heq,Nat.sub_self] at he
        simp only [List.getElem?_cons_zero,Option.some.injEq] at he
        exact Or.inr (Or.inr (Or.inl ⟨by change n+1=1+e.execution.events.length;omega,he.symm⟩))
      · have hsub : n-e.execution.events.length=(n-e.execution.events.length-1)+1:=by omega
        rw [hsub] at he
        simp only [List.getElem?_cons_succ] at he
        obtain ⟨site,hs,hevent⟩:=List.mem_map.mp (List.mem_of_getElem? he)
        refine Or.inr (Or.inr (Or.inr ⟨?_,site,hs,hevent.symm⟩))
        change 1+e.execution.events.length<n+1
        omega
#print axioms event_position


section WitnessPositions
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => ObservedExecution.toGraph (observed p profile initial q k v alpha pre) rf co sc
local notation "ending" => 1+List.length (ExecutionCandidate.events (execution p profile initial q k v alpha))

theorem program_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (point : ProgramPoint) (hp : event.origin=.program point) : 0 < id ∧ id < ending := by
  rcases event_position p profile initial q k v alpha pre rf co sc id event he with
    ⟨_,rfl⟩ | ⟨hpos,hbound,hpoint⟩ | ⟨_,rfl⟩ | ⟨_,site,hs,rfl⟩
  · cases hp
  · exact ⟨hpos,hbound⟩
  · cases hp
  · cases hp

theorem end_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (ho : event.origin=.boundary launch) (hk : event.kind=.boundary .kernelEnd) :
    id=ending := by
  rcases event_position p profile initial q k v alpha pre rf co sc id event he with
    ⟨_,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨hpos,rfl⟩ | ⟨_,site,hs,rfl⟩
  · cases hk
  · rw [hpoint] at ho;cases ho
  · exact hpos
  · cases ho

theorem start_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (ho : event.origin=.boundary launch) (hk : event.kind=.boundary .kernelStart) :
    id=0 := by
  rcases event_position p profile initial q k v alpha pre rf co sc id event he with
    ⟨hpos,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨_,rfl⟩ | ⟨_,site,hs,rfl⟩
  · exact hpos
  · rw [hpoint] at ho;cases ho
  · cases hk
  · cases ho

theorem observer_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (address : ByteAddress) (ho : event.origin=.observer launch address) :
    ending < id := by
  rcases event_position p profile initial q k v alpha pre rf co sc id event he with
    ⟨_,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨_,rfl⟩ | ⟨hpos,site,hs,rfl⟩
  · cases ho
  · rw [hpoint] at ho;cases ho
  · cases ho
  · exact hpos

theorem completion_forward (x y : Nat) (h : (g).completionSW x y) : x<y := by
  rcases h with
    ⟨a,b,point,launch,ha,hb,hao,hak,hbo,hbk,hlaunch⟩ |
    ⟨a,b,launch,address,ha,hb,hao,hak,hbo,hbm⟩ |
    ⟨a,b,point,launch,ha,hb,hao,hak,hbo,hbk,hlaunch⟩ |
    ⟨a,b,thread,instruction,agent,slot,launch,ha,hb,hao,hbo,hbk,hlaunch⟩
  · have hx:=program_position p profile initial q k v alpha pre rf co sc x a ha point hao
    have hy:=end_position p profile initial q k v alpha pre rf co sc y b hb launch hbo hbk
    omega
  · have hx:=end_position p profile initial q k v alpha pre rf co sc x a ha launch hao hak
    have hy:=observer_position p profile initial q k v alpha pre rf co sc y b hb launch address hbo
    omega
  · have hx:=start_position p profile initial q k v alpha pre rf co sc x a ha launch hao hak
    have hy:=program_position p profile initial q k v alpha pre rf co sc y b hb point hbo
    omega
  · have hp:=(observed_event_basic p profile initial q k v alpha pre rf co sc x a ha).1
    simp [PlainEvent,hao] at hp
end WitnessPositions
#print axioms completion_forward

theorem read_is_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.reads id byte value)
    (hb : byte.allocation=3) :
    ∃ site∈observationSites p,
      ((observed p profile initial q k v alpha pre).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial q k v alpha site.physical)) := by
  rcases observed_read_partition p profile initial q k v alpha pre rf co sc id byte value h with
    ⟨halloc,hvalue⟩ | ⟨site,hs,he,hbyte,hvalue⟩
  · exact False.elim (halloc hb)
  · exact ⟨site,hs,he⟩

#print axioms event_case_origin_program
#print axioms read_is_observer


end FlashAttention.Witness
