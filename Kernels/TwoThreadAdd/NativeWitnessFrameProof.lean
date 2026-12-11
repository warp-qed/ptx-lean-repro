import Kernels.TwoThreadAdd.NativeCorrectnessFrameProof
import Common.Proof.Witness.IndependentWriterWitnessRules
namespace TwoThreadAdd.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

/-- The original executable oracle/step witness, interpreted by the same
common semantics in the extended environment. -/
def witnessExecution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (larger : MemoryEnvironment) :
    ExecutionCandidate (extendedKernel p profile initial larger) :=
  ⟨(TwoThreadAdd.Unified.witnessExecution p profile initial a b).oracle,
    (TwoThreadAdd.Unified.witnessExecution p profile initial a b).steps⟩

def witnessObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (larger : MemoryEnvironment)
    (domain : GlobalObservationDomain larger.layout) :
    ObservedExecution (extendedKernel p profile initial larger) :=
  ⟨witnessExecution p profile initial a b larger,domain,resultMemory initial a b⟩

theorem witness_execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) :
    (witnessExecution p profile initial a b larger).Complete :=
  (complete_iff p profile initial a b pre larger extension _).mp
    (TwoThreadAdd.Unified.witness_execution_complete p profile initial a b pre)

theorem witness_raw_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (_domain : GlobalObservationDomain larger.layout) :
    (witnessExecution p profile initial a b larger).events =
      (witnessData p initial a b pre 0).events 0 ++ (witnessData p initial a b pre 1).events 1 :=
  (program_events_eq p profile initial a b pre larger extension _).symm.trans
    (TwoThreadAdd.Unified.witness_raw_events p profile initial a b pre)

section WitnessInventory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "fixture" => witnessObserved p profile initial a b larger domain
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial a b larger domain) rf co sc

include pre extension

theorem witness_events : (fixture).events=witnessPrefix p initial a b pre++(fixture).observerEvents := by
  change [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++
    (witnessExecution p profile initial a b larger).events++[⟨.boundary geometry.launch,.boundary .kernelEnd⟩]++
    (fixture).observerEvents=_
  rw [witness_raw_events p profile initial a b pre larger extension domain]
  simp only [witnessPrefix,List.append_assoc]

theorem witness_prefix_event (id : Nat) (hi : id<18) :
    (g).event? id=(witnessPrefix p initial a b pre)[id]? := by
  change (fixture).events[id]?=_
  rw [witness_events p profile initial a b pre larger extension domain]
  exact List.getElem?_append_left (by rw [witness_prefix_length];exact hi)

theorem witness_event_partition (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    (id<18 ∧ (witnessPrefix p initial a b pre)[id]?=some event) ∨
    (18 ≤ id ∧ ∃ site ∈ domain.sites,event=observerEvent geometry.launch site (resultMemory initial a b site.physical)) := by
  by_cases hi : id<18
  · exact Or.inl ⟨hi,(witness_prefix_event p profile initial a b pre larger extension domain rf co sc id hi).symm.trans he⟩
  · right
    refine ⟨by omega,?_⟩
    change (fixture).events[id]?=some event at he
    rw [witness_events p profile initial a b pre larger extension domain,List.getElem?_append_right (by rw [witness_prefix_length];omega)] at he
    have hm:=List.mem_of_getElem? he
    obtain ⟨site,hs,heq⟩:=List.mem_map.mp hm
    exact ⟨site,hs,heq.symm⟩

theorem witness_event_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    witnessPosition id event := by
  rcases witness_event_partition p profile initial a b pre larger extension domain rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [witnessPrefix,ThreadData.events,List.getElem?_append,List.getElem?_cons_zero,
      List.getElem?_cons_succ,List.length_cons,List.length_nil] at hp
    all_goals cases hp
    all_goals simp [witnessPosition,parameterEvent,dataEvent]
  · simpa [witnessPosition,observerEvent] using hi

theorem witness_plain_events : (g).PlainEvents := by
  intro id event he
  have h:=witness_event_position p profile initial a b pre larger extension domain rf co sc id event he
  rcases event with ⟨origin,kind⟩
  cases origin <;> cases kind <;> simp_all [witnessPosition,PlainEvent]


theorem witness_program_point_cases (id : Nat) (point : ProgramPoint) (h : (g).programPoint id=some point) :
    ∃ (t : Tid) (slot : Fin 8),id=1+8*t.val+slot.val ∧ point=⟨thread t,dynamicAt slot,0,0⟩ := by
  cases he : (g).event? id with
  | none => simp [ExecutionGraph.programPoint,he] at h
  | some event =>
    have hp : event.programPoint=some point := by simpa [ExecutionGraph.programPoint,he] using h
    rcases witness_event_partition p profile initial a b pre larger extension domain rf co sc id event he with ⟨hi,hprefix⟩ | ⟨_,site,_,rfl⟩
    · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [witnessPrefix,ThreadData.events,List.getElem?_append,List.getElem?_cons_zero,
        List.getElem?_cons_succ,List.length_cons,List.length_nil] at hprefix
      all_goals cases hprefix
      all_goals simp only [Event.programPoint,EventOrigin.programPoint,parameterEvent,dataEvent] at hp
      all_goals cases hp
      all_goals first
        | exact ⟨0,0,rfl,rfl⟩
        | exact ⟨0,1,rfl,rfl⟩
        | exact ⟨0,2,rfl,rfl⟩
        | exact ⟨0,3,rfl,rfl⟩
        | exact ⟨0,4,rfl,rfl⟩
        | exact ⟨0,5,rfl,rfl⟩
        | exact ⟨0,6,rfl,rfl⟩
        | exact ⟨0,7,rfl,rfl⟩
        | exact ⟨1,0,rfl,rfl⟩
        | exact ⟨1,1,rfl,rfl⟩
        | exact ⟨1,2,rfl,rfl⟩
        | exact ⟨1,3,rfl,rfl⟩
        | exact ⟨1,4,rfl,rfl⟩
        | exact ⟨1,5,rfl,rfl⟩
        | exact ⟨1,6,rfl,rfl⟩
        | exact ⟨1,7,rfl,rfl⟩
    · cases hp

theorem witness_po_forward (x y : Nat) (h : (g).po x y) : x<y := by
  obtain ⟨px,py,hx,hy,hthread,horder⟩:=h
  obtain ⟨tx,sx,hidx,rfl⟩:=witness_program_point_cases p profile initial a b pre larger extension domain rf co sc x px hx
  obtain ⟨ty,sy,hidy,rfl⟩:=witness_program_point_cases p profile initial a b pre larger extension domain rf co sc y py hy
  have ht : tx=ty := thread_injective hthread
  subst ty
  have hi : dynamicAt sx<dynamicAt sy := by simpa using horder
  have hslot:=(dynamicAt_lt_iff sx sy).mp hi
  omega

theorem witness_program_points_unique : (g).uniqueProgramPoints := by
  intro x y point hx hy
  obtain ⟨tx,sx,hidx,hpx⟩:=witness_program_point_cases p profile initial a b pre larger extension domain rf co sc x point hx
  obtain ⟨ty,sy,hidy,hpy⟩:=witness_program_point_cases p profile initial a b pre larger extension domain rf co sc y point hy
  have hthread : thread tx=thread ty := congrArg ProgramPoint.thread (hpx.symm.trans hpy)
  have ht:=thread_injective hthread
  subst ty
  have hinst : dynamicAt sx=dynamicAt sy := congrArg ProgramPoint.instruction (hpx.symm.trans hpy)
  have hinj : ∀ i j : Fin 8,dynamicAt i=dynamicAt j → i=j := by decide
  have hslot:=hinj sx sy hinst
  subst sy
  omega

theorem witness_completion_forward (x y : Nat) (h : (g).completionSW x y) : x<y := by
  rcases h with ⟨ea,eb,point,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨ea,eb,launch,address,hx,hy,ho,hk,hbo,_⟩ |
    ⟨ea,eb,point,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨ea,eb,issuer,instruction,agent,slot,launch,hx,hy,ho,hbo,hbk,_⟩
  all_goals
    have hxs:=witness_event_position p profile initial a b pre larger extension domain rf co sc x ea hx
    have hys:=witness_event_position p profile initial a b pre larger extension domain rf co sc y eb hy
    simp_all [witnessPosition]
  all_goals omega

theorem witness_no_release (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    event.hasRelease=false := by
  rcases witness_event_partition p profile initial a b pre larger extension domain rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [witnessPrefix,ThreadData.events,List.getElem?_append,List.getElem?_cons_zero,
      List.getElem?_cons_succ,List.length_cons,List.length_nil] at hp
    all_goals cases hp
    all_goals simp [Event.hasRelease,parameterEvent,dataEvent,dataOperation]
  · simp [observerEvent,Event.hasRelease]

theorem witness_ownership : (g).eventOwnership := by
  intro id event he
  rcases witness_event_partition p profile initial a b pre larger extension domain rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [witnessPrefix,ThreadData.events,List.getElem?_append,List.getElem?_cons_zero,
      List.getElem?_cons_succ,List.length_cons,List.length_nil] at hp
    all_goals cases hp
    all_goals simp [Event.ownershipOK,Event.memory?,parameterEvent,dataEvent,dataOperation,EventOrigin.participant]
  · simp [Event.ownershipOK,Event.memory?,observerEvent,EventOrigin.participant]


theorem witness_memory_cases (id : Nat) (op : MemoryOperation SymbolicByte) (h : (g).memory? id=some op) :
    (∃ (t : Tid) (slot : Fin 3),id=2+8*t.val+slot.val ∧
      op=dataOperation t .load (some (parameterAccess slot (parameterPointer p slot.val))) none) ∨
    (∃ t : Tid,id=5+8*t.val ∧ op=dataOperation t .load (some (bufferAccess p .a t (a t) (pre.noWrap .a))) none) ∨
    (∃ t : Tid,id=6+8*t.val ∧ op=dataOperation t .load (some (bufferAccess p .b t (b t) (pre.noWrap .b))) none) ∨
    (∃ t : Tid,id=7+8*t.val ∧ op=dataOperation t .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c)))) ∨
    (∃ site ∈ domain.sites,18 ≤ id ∧
      op=⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>resultMemory initial a b site.physical⟩,none⟩) := by
  cases he : (g).event? id with
  | none => simp [ExecutionGraph.memory?,he] at h
  | some event =>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    rcases witness_event_partition p profile initial a b pre larger extension domain rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
    · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [witnessPrefix,ThreadData.events,List.getElem?_append,List.getElem?_cons_zero,
        List.getElem?_cons_succ,List.length_cons,List.length_nil] at hp
      all_goals cases hp
      all_goals simp only [Event.memory?,parameterEvent,dataEvent] at hm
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
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,rfl,rfl⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1,rfl,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨site,hs,hi,(Option.some.inj hm).symm⟩)))

theorem witness_store_event (t : Tid) :
    (g).event? (7+8*t.val)=some
      (dataEvent t 12 .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c)))) := by
  fin_cases t
  · exact (witness_prefix_event p profile initial a b pre larger extension domain rf co sc 7 (by decide)).trans rfl
  · exact (witness_prefix_event p profile initial a b pre larger extension domain rf co sc 15 (by decide)).trans rfl

theorem witness_write_bytes (t : Tid) (i : Fin 4) :
    (g).toByteGraph.writes (7+8*t.val) ⟨2,4*t.val+i.val⟩ (integerBytes 4 (a t+b t) i) := by
  refine ⟨dataOperation t .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c))),?_,
    bufferAccess p .c t (a t+b t) (pre.noWrap .c),rfl,
    (bufferAccess p .c t (a t+b t) (pre.noWrap .c)).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (bufferAccess p .c t (a t+b t) (pre.noWrap .c)) i,
    buffer_byte_resolves p initial a b pre larger extension .c t (a t+b t) i⟩
  change (g).memory? (7+8*t.val)=_
  simp [ExecutionGraph.memory?,witness_store_event p profile initial a b pre larger extension domain rf co sc t,dataEvent,Event.memory?]

theorem witness_write_cases (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.writes id byte value) :
    ∃ (t : Tid) (i : Fin 4),id=7+8*t.val ∧ byte=⟨2,4*t.val+i.val⟩ ∧ value=integerBytes 4 (a t+b t) i := by
  obtain ⟨op,hop,access,hw,hphysical⟩:=h
  rcases witness_memory_cases p profile initial a b pre larger extension domain rf co sc id op hop with
    ⟨t,slot,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨site,hs,_,rfl⟩
  · cases hw
  · cases hw
  · cases hw
  · cases hw
    obtain ⟨i,hbyte,hvalue⟩:=buffer_physical_index p initial a b pre larger extension .c t (a t+b t) byte value hphysical
    exact ⟨t,i,hid,hbyte,hvalue⟩
  · cases hw

theorem witness_writes_unique (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (g).toByteGraph.writes x byte vx) (hy : (g).toByteGraph.writes y byte vy) : x=y ∧ vx=vy := by
  obtain ⟨tx,i,hx,hbyteX,hvalueX⟩:=witness_write_cases p profile initial a b pre larger extension domain rf co sc x byte vx hx
  obtain ⟨ty,j,hy,hbyteY,hvalueY⟩:=witness_write_cases p profile initial a b pre larger extension domain rf co sc y byte vy hy
  have hoff:=congrArg PhysicalByte.offset (hbyteX.symm.trans hbyteY)
  have ht : tx=ty := by
    apply Fin.ext
    have hi:=i.isLt;have hj:=j.isLt
    change 4*tx.val+i.val=4*ty.val+j.val at hoff
    omega
  subst ty
  have hij : i=j := by apply Fin.ext;change 4*tx.val+i.val=4*tx.val+j.val at hoff;omega
  subst j
  exact ⟨hx.trans hy.symm,hvalueX.trans hvalueY.symm⟩



end WitnessInventory
#print axioms witness_writes_unique
#print axioms witness_ownership
#print axioms witness_completion_forward
end TwoThreadAdd.Unified.NativeFrame
