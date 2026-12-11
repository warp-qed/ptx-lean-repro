import Kernels.SimpleMegakernel.NativeCorrectnessFrameProof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

def witnessExecution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) : ExecutionCandidate (extendedKernel p profile initial larger) :=
  ⟨(SimpleMegakernel.Unified.witnessExecution p profile initial).oracle,
    (SimpleMegakernel.Unified.witnessExecution p profile initial).steps⟩

def witnessObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (domain : GlobalObservationDomain larger.layout) :
    ObservedExecution (extendedKernel p profile initial larger) :=
  ⟨witnessExecution p profile initial larger,domain,resultMemory initial⟩

theorem witness_execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) :
    (witnessExecution p profile initial larger).Complete :=
  (complete_iff p profile initial pre larger extension _).mp
    (SimpleMegakernel.Unified.witness_execution_complete p profile initial pre)

theorem witness_raw_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (_domain : GlobalObservationDomain larger.layout) :
    (witnessExecution p profile initial larger).events=
      (witnessData p initial pre 0).events 0++(witnessData p initial pre 1).events 1 :=
  (program_events_eq p profile initial pre larger extension _).symm.trans
    (SimpleMegakernel.Unified.witness_raw_events p profile initial pre)

section WitnessInventory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
include pre extension
local notation "fixture" => witnessObserved p profile initial larger domain
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial larger domain) rf co sc

theorem witness_events : (fixture).events=witnessPrefix p initial pre++(fixture).observerEvents := by
  change [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++
    (witnessExecution p profile initial larger).events++[⟨.boundary geometry.launch,.boundary .kernelEnd⟩]++
    (fixture).observerEvents=_
  rw [witness_raw_events p profile initial pre larger extension domain]
  simp only [witnessPrefix,List.append_assoc]

theorem witness_prefix_event (id : Nat) (hi : id<16) :
    (g).event? id=(witnessPrefix p initial pre)[id]? := by
  change (fixture).events[id]?=_
  rw [witness_events p profile initial pre larger extension domain]
  exact List.getElem?_append_left (by rw [witness_prefix_length];exact hi)

theorem witness_event_partition (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    (id<16 ∧ (witnessPrefix p initial pre)[id]?=some event) ∨
    (16 ≤ id ∧ ∃ site ∈ domain.sites,event=observerEvent geometry.launch site (resultMemory initial site.physical)) := by
  by_cases hi : id<16
  · exact Or.inl ⟨hi,(witness_prefix_event p profile initial pre larger extension domain rf co sc id hi).symm.trans he⟩
  · right
    refine ⟨by omega,?_⟩
    change (fixture).events[id]?=some event at he
    rw [witness_events p profile initial pre larger extension domain,List.getElem?_append_right (by rw [witness_prefix_length];omega)] at he
    have hm:=List.mem_of_getElem? he
    obtain ⟨site,hs,heq⟩:=List.mem_map.mp hm
    exact ⟨site,hs,heq.symm⟩

theorem witness_event_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    witnessPosition id event := by
  rcases witness_event_partition p profile initial pre larger extension domain rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨
      id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [witnessPrefix,ThreadData.events,witnessData,witnessTicket] at hp
    all_goals cases hp
    all_goals simp [witnessPosition,parameterEvent,atomicEvent,storeEvent,exitEvent,ThreadData.exitIndex]
  · simpa [witnessPosition,observerEvent] using hi

theorem witness_plain_events : (g).PlainEvents := by
  intro id event he
  have h:=witness_event_position p profile initial pre larger extension domain rf co sc id event he
  rcases event with ⟨origin,kind⟩
  cases origin <;> cases kind <;> simp_all [witnessPosition,PlainEvent]

end WitnessInventory

section WitnessInventoryMore
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
include pre extension
local notation "fixture" => witnessObserved p profile initial larger domain
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial larger domain) rf co sc
theorem witness_program_point_cases (id : Nat) (point : ProgramPoint) (h : (g).programPoint id=some point) :
    ∃ (t : Tid) (slot : Fin 7),id=1+7*t.val+slot.val ∧ point=⟨thread t,dynamicAt t slot,0,0⟩ := by
  cases he : (g).event? id with
  | none => simp [ExecutionGraph.programPoint,he] at h
  | some event =>
    have hp : event.programPoint=some point := by simpa [ExecutionGraph.programPoint,he] using h
    rcases witness_event_partition p profile initial pre larger extension domain rf co sc id event he with ⟨hi,hprefix⟩ | ⟨_,site,_,rfl⟩
    · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [witnessPrefix,ThreadData.events,witnessData,witnessTicket] at hprefix
      all_goals cases hprefix
      all_goals simp only [Event.programPoint,EventOrigin.programPoint,parameterEvent,atomicEvent,storeEvent,exitEvent] at hp
      all_goals cases hp
      all_goals first
        | exact ⟨0,0,rfl,rfl⟩
        | exact ⟨0,1,rfl,rfl⟩
        | exact ⟨0,2,rfl,rfl⟩
        | exact ⟨0,3,rfl,rfl⟩
        | exact ⟨0,4,rfl,rfl⟩
        | exact ⟨0,5,rfl,rfl⟩
        | exact ⟨0,6,rfl,rfl⟩
        | exact ⟨1,0,rfl,rfl⟩
        | exact ⟨1,1,rfl,rfl⟩
        | exact ⟨1,2,rfl,rfl⟩
        | exact ⟨1,3,rfl,rfl⟩
        | exact ⟨1,4,rfl,rfl⟩
        | exact ⟨1,5,rfl,rfl⟩
        | exact ⟨1,6,rfl,rfl⟩
    · cases hp

theorem witness_po_forward (x y : Nat) (h : (g).po x y) : x<y := by
  obtain ⟨px,py,hx,hy,hthread,horder⟩:=h
  obtain ⟨tx,sx,hidx,rfl⟩:=witness_program_point_cases p profile initial pre larger extension domain rf co sc x px hx
  obtain ⟨ty,sy,hidy,rfl⟩:=witness_program_point_cases p profile initial pre larger extension domain rf co sc y py hy
  have ht : tx=ty := thread_injective hthread
  subst ty
  have hi : dynamicAt tx sx<dynamicAt tx sy := by simpa using horder
  have hslot:=(dynamicAt_lt_iff tx sx sy).mp hi
  omega

theorem witness_program_points_unique : (g).uniqueProgramPoints := by
  intro x y point hx hy
  obtain ⟨tx,sx,hidx,hpx⟩:=witness_program_point_cases p profile initial pre larger extension domain rf co sc x point hx
  obtain ⟨ty,sy,hidy,hpy⟩:=witness_program_point_cases p profile initial pre larger extension domain rf co sc y point hy
  have hthread : thread tx=thread ty := congrArg ProgramPoint.thread (hpx.symm.trans hpy)
  have ht:=thread_injective hthread
  subst ty
  have hinst : dynamicAt tx sx=dynamicAt tx sy := congrArg ProgramPoint.instruction (hpx.symm.trans hpy)
  have hinj : ∀ (t : Tid) (i j : Fin 7),dynamicAt t i=dynamicAt t j → i=j := by decide
  have hslot:=hinj tx sx sy hinst
  subst sy
  omega

theorem witness_completion_forward (x y : Nat) (h : (g).completionSW x y) : x<y := by
  rcases h with ⟨ea,eb,point,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨ea,eb,launch,address,hx,hy,ho,hk,hbo,_⟩ |
    ⟨ea,eb,point,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨ea,eb,issuer,instruction,agent,slot,launch,hx,hy,ho,hbo,hbk,_⟩
  all_goals
    have hxs:=witness_event_position p profile initial pre larger extension domain rf co sc x ea hx
    have hys:=witness_event_position p profile initial pre larger extension domain rf co sc y eb hy
    simp_all [witnessPosition]
  all_goals omega

theorem witness_no_release (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    event.hasRelease=false := by
  rcases witness_event_partition p profile initial pre larger extension domain rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [witnessPrefix,ThreadData.events,witnessData,witnessTicket] at hp
    all_goals cases hp
    all_goals simp [Event.hasRelease,parameterEvent,atomicEvent,atomicOperation,storeEvent,storeOperation,exitEvent]
  · simp [observerEvent,Event.hasRelease]

theorem witness_ownership : (g).eventOwnership := by
  intro id event he
  rcases witness_event_partition p profile initial pre larger extension domain rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [witnessPrefix,ThreadData.events,witnessData,witnessTicket] at hp
    all_goals cases hp
    all_goals simp [Event.ownershipOK,Event.memory?,parameterEvent,atomicEvent,atomicOperation,storeEvent,storeOperation,exitEvent,EventOrigin.participant]
  · simp [Event.ownershipOK,Event.memory?,observerEvent,EventOrigin.participant]



end WitnessInventoryMore

section WitnessMemoryInventory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
include pre extension
local notation "fixture" => witnessObserved p profile initial larger domain
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial larger domain) rf co sc

theorem witness_memory_cases (id : Nat) (op : MemoryOperation SymbolicByte) (h : (g).memory? id=some op) :
    (∃ (t : Tid) (slot : Fin 3),id=2+7*t.val+slot.val ∧
      op=parameterOperation t slot (parameterPointer p slot.val)) ∨
    (∃ t : Tid,id=5+7*t.val ∧
      op=atomicOperation t (cellAccess p .counter (witnessTicket t) (pre.noWrap .counter))
        (cellAccess p .counter (witnessTicket t+1) (pre.noWrap .counter))) ∨
    (∃ t : Tid,id=6+7*t.val ∧ op=storeOperation t
      (cellAccess p (witnessJobCell t) (jobValue (witnessJobCell t)) (pre.noWrap (witnessJobCell t)))) ∨
    (∃ site ∈ domain.sites,16 ≤ id ∧
      op=⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>resultMemory initial site.physical⟩,none⟩) := by
  cases he : (g).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    rcases witness_event_partition p profile initial pre larger extension domain rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
    · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨
        id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [witnessPrefix,ThreadData.events,witnessData,witnessTicket] at hp
      all_goals cases hp
      all_goals simp only [Event.memory?,parameterEvent,atomicEvent,storeEvent,exitEvent] at hm
      all_goals cases hm
      all_goals first
        | exact Or.inl ⟨0,0,rfl,rfl⟩
        | exact Or.inl ⟨0,1,rfl,rfl⟩
        | exact Or.inl ⟨0,2,rfl,rfl⟩
        | exact Or.inl ⟨1,0,rfl,rfl⟩
        | exact Or.inl ⟨1,1,rfl,rfl⟩
        | exact Or.inl ⟨1,2,rfl,rfl⟩
        | exact Or.inr (Or.inl ⟨0,rfl,rfl⟩)
        | exact Or.inr (Or.inl ⟨1,rfl,rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨0,rfl,rfl⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨1,rfl,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨site,hs,hi,(Option.some.inj hm).symm⟩))

theorem witness_atomic_event (t : Tid) :
    (g).event? (5+7*t.val)=some (counterEvent p initial pre t (witnessTicket t)) := by
  fin_cases t
  · exact (witness_prefix_event p profile initial pre larger extension domain rf co sc 5 (by decide)).trans rfl
  · exact (witness_prefix_event p profile initial pre larger extension domain rf co sc 12 (by decide)).trans rfl

theorem witness_store_event (t : Tid) :
    (g).event? (6+7*t.val)=some (storeEvent t (jobIndex (witnessJobCell t))
      (cellAccess p (witnessJobCell t) (jobValue (witnessJobCell t)) (pre.noWrap (witnessJobCell t)))) := by
  fin_cases t
  · exact (witness_prefix_event p profile initial pre larger extension domain rf co sc 6 (by decide)).trans rfl
  · exact (witness_prefix_event p profile initial pre larger extension domain rf co sc 13 (by decide)).trans rfl

theorem witness_cell_write (cell : Cell) (word : Word) (t : Tid) (id : Nat)
    (hm : (g).memory? id=some (storeOperation t (cellAccess p cell word (pre.noWrap cell))) ∨
      (g).memory? id=some (atomicOperation t (cellAccess p cell (word-1) (pre.noWrap cell))
        (cellAccess p cell word (pre.noWrap cell))))
    (i : Fin 4) : (g).toByteGraph.writes id ⟨allocation cell,i.val⟩ (integerBytes 4 word i) := by
  rcases hm with hm | hm
  all_goals
    refine ⟨_,hm,cellAccess p cell word (pre.noWrap cell),rfl,
      (cellAccess p cell word (pre.noWrap cell)).footprint.byteAt i,
      MemoryAccess.atAddress_byteAt (cellAccess p cell word (pre.noWrap cell)) i,
      cell_byte_resolves p initial pre larger extension cell word i⟩

theorem witness_write_bytes (t : Tid) (i : Fin 4) :
    (g).toByteGraph.writes (5+7*t.val) ⟨0,i.val⟩ (integerBytes 4 (witnessTicket t+1) i) ∧
    (g).toByteGraph.writes (6+7*t.val) ⟨allocation (witnessJobCell t),i.val⟩
      (integerBytes 4 (jobValue (witnessJobCell t)) i) := by
  constructor
  · have hm : (g).memory? (5+7*t.val)=some
        (atomicOperation t (cellAccess p .counter (witnessTicket t) (pre.noWrap .counter))
          (cellAccess p .counter (witnessTicket t+1) (pre.noWrap .counter))) := by
      simp [ExecutionGraph.memory?,witness_atomic_event p profile initial pre larger extension domain rf co sc t,counterEvent,atomicEvent,Event.memory?]
    refine ⟨_,hm,cellAccess p .counter (witnessTicket t+1) (pre.noWrap .counter),rfl,
      (cellAccess p .counter (witnessTicket t+1) (pre.noWrap .counter)).footprint.byteAt i,
      MemoryAccess.atAddress_byteAt (cellAccess p .counter (witnessTicket t+1) (pre.noWrap .counter)) i,
      cell_byte_resolves p initial pre larger extension .counter (witnessTicket t+1) i⟩
  · apply witness_cell_write p profile initial pre larger extension domain rf co sc (witnessJobCell t) (jobValue (witnessJobCell t)) t (6+7*t.val)
    exact Or.inl (by simp [ExecutionGraph.memory?,witness_store_event p profile initial pre larger extension domain rf co sc t,storeEvent,Event.memory?])

theorem witness_write_cases (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.writes id byte value) :
    ∃ i : Fin 4,byte.offset=i.val ∧
      ((byte.allocation=0 ∧ id=5 ∧ value=integerBytes 4 1 i) ∨
       (byte.allocation=0 ∧ id=12 ∧ value=integerBytes 4 2 i) ∨
       (byte.allocation=1 ∧ id=6 ∧ value=integerBytes 4 1 i) ∨
       (byte.allocation=2 ∧ id=13 ∧ value=integerBytes 4 2 i)) := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  rcases witness_memory_cases p profile initial pre larger extension domain rf co sc id op hm with
    ⟨t,slot,hid,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨site,hs,hid,rfl⟩
  · cases hw
  · have he:=Option.some.inj hw
    subst access
    obtain ⟨i,hbyte,rfl⟩:=cell_physical_index p initial pre larger extension .counter (witnessTicket t+1) byte value hphysical
    subst byte
    fin_cases t
    · exact ⟨i,rfl,Or.inl ⟨rfl,hid,rfl⟩⟩
    · exact ⟨i,rfl,Or.inr (Or.inl ⟨rfl,hid,rfl⟩)⟩
  · have he:=Option.some.inj hw
    subst access
    obtain ⟨i,hbyte,rfl⟩:=cell_physical_index p initial pre larger extension (witnessJobCell t) (jobValue (witnessJobCell t)) byte value hphysical
    subst byte
    fin_cases t
    · exact ⟨i,rfl,Or.inr (Or.inr (Or.inl ⟨rfl,hid,rfl⟩))⟩
    · exact ⟨i,rfl,Or.inr (Or.inr (Or.inr ⟨rfl,hid,rfl⟩))⟩
  · cases hw

end WitnessMemoryInventory
#print axioms witness_ownership
#print axioms witness_write_cases
#print axioms witness_program_points_unique
end SimpleMegakernel.Unified.NativeFrame
