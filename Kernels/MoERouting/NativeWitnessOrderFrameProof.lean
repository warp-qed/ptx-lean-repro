import Kernels.MoERouting.NativeWitnessGraphFrameProof

namespace MoERouting.NativeFrame
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem witness_event_position (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial score0 score1 pre larger domain).toGraph rf co sc).event? id=some event) :
    (id=0 ∧ event=⟨.boundary (geometry p).launch,.boundary .kernelStart⟩) ∨
    (0 < id ∧ id < 1+(witnessExecution p profile initial score0 score1 larger).events.length ∧
      ∃ point,event.origin=.program point) ∨
    (id=1+(witnessExecution p profile initial score0 score1 larger).events.length ∧
      event=⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩) ∨
    (1+(witnessExecution p profile initial score0 score1 larger).events.length < id ∧
      ∃ site ∈ domain.sites,event=
        observerEvent (geometry p).launch site (resultMemory p initial score0 score1 site.physical)) := by
  let e:=witnessObserved p profile initial score0 score1 pre larger domain
  have hes : e.events=
      ⟨.boundary (geometry p).launch,.boundary .kernelStart⟩::
        (e.execution.events++⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩::e.observerEvents) := by
    simp [ObservedExecution.events,List.append_assoc,e,kernel,extendedKernel]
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
      change event ∈ (witnessExecution p profile initial score0 score1 larger).threadEvents thread at ht
      rw [witness_thread_events p profile initial score0 score1 pre larger extension domain thread] at ht
      exact Or.inr (Or.inl ⟨by omega,by change n+1<1+e.execution.events.length;omega,
        data_event_origin_program p thread _ event ht⟩)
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
#print axioms witness_event_position


section WitnessPositions
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial score0 score1 pre larger domain) rf co sc
local notation "ending" => 1+List.length (ExecutionCandidate.events (witnessExecution p profile initial score0 score1 larger))
include extension

theorem witness_program_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (point : ProgramPoint) (hp : event.origin=.program point) : 0 < id ∧ id < ending := by
  rcases witness_event_position p profile initial score0 score1 pre larger extension domain rf co sc id event he with
    ⟨_,rfl⟩ | ⟨hpos,hbound,hpoint⟩ | ⟨_,rfl⟩ | ⟨_,site,hs,rfl⟩
  · cases hp
  · exact ⟨hpos,hbound⟩
  · cases hp
  · cases hp

theorem witness_end_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (ho : event.origin=.boundary launch) (hk : event.kind=.boundary .kernelEnd) :
    id=ending := by
  rcases witness_event_position p profile initial score0 score1 pre larger extension domain rf co sc id event he with
    ⟨_,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨hpos,rfl⟩ | ⟨_,site,hs,rfl⟩
  · cases hk
  · rw [hpoint] at ho;cases ho
  · exact hpos
  · cases ho

theorem witness_start_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (ho : event.origin=.boundary launch) (hk : event.kind=.boundary .kernelStart) :
    id=0 := by
  rcases witness_event_position p profile initial score0 score1 pre larger extension domain rf co sc id event he with
    ⟨hpos,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨_,rfl⟩ | ⟨_,site,hs,rfl⟩
  · exact hpos
  · rw [hpoint] at ho;cases ho
  · cases hk
  · cases ho

theorem witness_observer_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (address : ByteAddress) (ho : event.origin=.observer launch address) :
    ending < id := by
  rcases witness_event_position p profile initial score0 score1 pre larger extension domain rf co sc id event he with
    ⟨_,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨_,rfl⟩ | ⟨hpos,site,hs,rfl⟩
  · cases ho
  · rw [hpoint] at ho;cases ho
  · cases ho
  · exact hpos

theorem witness_completion_forward (x y : Nat) (h : (g).completionSW x y) : x<y := by
  rcases h with
    ⟨a,b,point,launch,ha,hb,hao,hak,hbo,hbk,hlaunch⟩ |
    ⟨a,b,launch,address,ha,hb,hao,hak,hbo,hbm⟩ |
    ⟨a,b,point,launch,ha,hb,hao,hak,hbo,hbk,hlaunch⟩ |
    ⟨a,b,thread,instruction,agent,slot,launch,ha,hb,hao,hbo,hbk,hlaunch⟩
  · have hx:=witness_program_position p profile initial score0 score1 pre larger extension domain rf co sc x a ha point hao
    have hy:=witness_end_position p profile initial score0 score1 pre larger extension domain rf co sc y b hb launch hbo hbk
    omega
  · have hx:=witness_end_position p profile initial score0 score1 pre larger extension domain rf co sc x a ha launch hao hak
    have hy:=witness_observer_position p profile initial score0 score1 pre larger extension domain rf co sc y b hb launch address hbo
    omega
  · have hx:=witness_start_position p profile initial score0 score1 pre larger extension domain rf co sc x a ha launch hao hak
    have hy:=witness_program_position p profile initial score0 score1 pre larger extension domain rf co sc y b hb point hbo
    omega
  · have hp:=(witness_event_basic p profile initial score0 score1 pre larger extension domain rf co sc x a ha).1
    simp [PlainEvent,hao] at hp
end WitnessPositions
#print axioms witness_completion_forward
end MoERouting.NativeFrame
