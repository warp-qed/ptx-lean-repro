import Tests.Execution.LoadBuffering.Kernel

namespace PTX.Model.Tests.LoadBufferingExecution
open PTX.Model
set_option maxHeartbeats 2000000

def site (i : Fin 8) : GlobalObservationSite :=
  ⟨⟨.global 0,BitVec.ofNat 64 i.val⟩,⟨0,i.val⟩⟩

theorem site_resolves (i : Fin 8) :
    memory.layout (site i).address=some (site i).physical := by
  have bound:=i.isLt
  have rem : i.val%18446744073709551616=i.val:=Nat.mod_eq_of_lt (by omega)
  simp [memory,site,BitVec.toNat_ofNat,rem,bound]

def domain : GlobalObservationDomain kernel.memory.layout :=
  { sites := (List.finRange 8).map site
    global := by
      intro s hs
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hs
      exact ⟨0,rfl⟩
    resolved := by
      intro s hs
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hs
      exact site_resolves i
    unique := by
      rw [List.map_map]
      apply (List.nodup_finRange 8).map
      intro i j eq
      apply Fin.ext
      exact congrArg PhysicalByte.offset eq
    covers := by
      intro device offset byte h
      cases device with
      | succ d => simp [kernel,memory] at h
      | zero =>
        have bound : offset.toNat<8 := by
          by_contra hn
          simp [kernel,memory,hn] at h
        have eq : byte=⟨0,offset.toNat⟩ := by simpa [kernel,memory,bound] using h.symm
        subst byte
        rw [List.map_map]
        exact List.mem_map.mpr ⟨⟨offset.toNat,bound⟩,by simp,rfl⟩ }

def output (byte : PhysicalByte) : SymbolicByte :=
  integerBytes 4 (1 : BitVec 32) ⟨byte.offset%4,by omega⟩

def observed : ObservedExecution kernel := ⟨execution,domain,output⟩

def writer (byte : PhysicalByte) : Nat := if byte.offset<4 then 3 else 7

def programRead (byte : PhysicalByte) (read : Nat) : Prop :=
  (read=2 ∧ 4≤byte.offset) ∨ (read=6 ∧ byte.offset<4)

def rf (byte : PhysicalByte) (source : WriteSource) (read : Nat) : Prop :=
  byte.allocation=0 ∧ byte.offset<8 ∧ source=.event (writer byte) ∧
    (programRead byte read ∨ read=10+byte.offset)

def co (byte : PhysicalByte) (source target : WriteSource) : Prop :=
  byte.allocation=0 ∧ byte.offset<8 ∧ source=.initial ∧ target=.event (writer byte)

def witness : ConsistencyWitness :=
  { rf:=rf
    co:=co
    sc:=fun _ _=>False
    barriers:=⟨fun _=>0⟩
    mbarriers:=ExecutionGraph.emptyMBarrierMatching
    shuffles:=⟨fun _=>0⟩
    mma:=⟨fun _=>0⟩
    ldMatrix:=⟨fun _=>0⟩
    wgmma:=⟨fun _=>0⟩
    wgmmaControls:=⟨fun _=>0⟩ }

noncomputable def graph : ExecutionGraph SymbolicByte := witness.graph observed

def events : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++
  threadEvents 0++threadEvents 1++
  [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]++
  (List.finRange 8).map (fun i=>observerEvent geometry.launch (site i) (output (site i).physical))

theorem actual_events : graph.events=events := by
  have coords : geometry.threadCoords=[coord 0,coord 1] := rfl
  change [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++
    geometry.threadCoords.flatMap execution.threadEvents++
    [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]++
    (List.finRange 8).map (fun i=>observerEvent geometry.launch (site i) (output (site i).physical))=events
  rw [coords]
  simp only [List.flatMap_cons,List.flatMap_nil,actual_thread_events]
  rfl

theorem event_shape (id : Nat) (event : Event SymbolicByte)
    (h : graph.event? id=some event) : event ∈ events := by
  have hm:=List.mem_of_getElem? h
  rw [actual_events] at hm
  exact hm

theorem plain : graph.PlainEvents := by
  intro id event h
  have hm:=event_shape id event h
  simp only [events,List.mem_append,threadEvents,List.mem_cons,List.not_mem_nil,
    or_false,List.mem_map] at hm
  rcases hm with (((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | rfl) |
    ⟨i,_,rfl⟩ <;> trivial

theorem no_release (id : Nat) (event : Event SymbolicByte)
    (h : graph.event? id=some event) : event.hasRelease=false := by
  have hm:=event_shape id event h
  simp only [events,List.mem_append,threadEvents,List.mem_cons,List.not_mem_nil,
    or_false,List.mem_map] at hm
  rcases hm with (((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | rfl) |
    ⟨i,_,rfl⟩ <;> rfl

theorem final_output (cell : Fin 2) (i : Fin 4) :
    observed.observe ⟨0,4*cell.val+i.val⟩=integerBytes 4 (1 : BitVec 32) i := by
  have bound : 4*cell.val+i.val<8 := by have hc:=cell.isLt;have hi:=i.isLt;omega
  have resolves:=site_resolves ⟨4*cell.val+i.val,bound⟩
  have ho:=observed.observe_allocated 0 (BitVec.ofNat 64 (4*cell.val+i.val))
    ⟨0,4*cell.val+i.val⟩ resolves
  rw [ho]
  change integerBytes 4 (1 : BitVec 32) ⟨(4*cell.val+i.val)%4,by omega⟩=_
  congr 1
  apply Fin.ext
  change (4*cell.val+i.val)%4=i.val
  have hi:=i.isLt
  omega

def observerOperation (i : Fin 8) : MemoryOperation SymbolicByte :=
  ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
    some ⟨singletonFootprint (site i).address,fun _=>output (site i).physical⟩,none⟩

def operation (id : Nat) : Option (MemoryOperation SymbolicByte) :=
  if id=3 then some (store 0)
  else if id=2 then some (load 0)
  else if id=7 then some (store 1)
  else if id=6 then some (load 1)
  else if h : 10 ≤ id ∧ id < 18 then some (observerOperation ⟨id-10,by omega⟩)
  else none

theorem operation_lookup (id : Nat) : graph.memory? id=operation id := by
  unfold ExecutionGraph.memory? ExecutionGraph.event?
  rw [actual_events]
  by_cases bound : id < 18
  · have cases : id=0 ∨ id=1 ∨ id=3 ∨ id=2 ∨ id=4 ∨ id=5 ∨ id=7 ∨ id=6 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hn : events[id]?=none := List.getElem?_eq_none (by change 18 ≤ id;omega)
    simp only [hn]
    have h2 : id≠3:=by omega
    have h3 : id≠2:=by omega
    have h6 : id≠7:=by omega
    have h7 : id≠6:=by omega
    have hobs : ¬(10 ≤ id ∧ id < 18):=by omega
    simp [operation,h2,h3,h6,h7,hobs]

theorem access_resolves (cell : Fin 2) (value : BitVec 32)
    (i : Fin (access cell value).footprint.size) :
    memory.layout ((access cell value).footprint.byteAt i)=
      some ⟨0,4*cell.val+i.val⟩ := by
  have hc:=cell.isLt
  have hi : i.val<4:=i.isLt
  have sum : 4*cell.val+i.val<8:=by omega
  have rem : (4*cell.val+i.val)%18446744073709551616=4*cell.val+i.val :=
    Nat.mod_eq_of_lt (by omega)
  simp [memory,access,Footprint.byteAt,BitVec.toNat_ofNat,rem,sum]

theorem access_physical (cell : Fin 2) (stored : BitVec 32)
    (byte : PhysicalByte) (value : SymbolicByte) :
    (access cell stored).atPhysical memory.layout byte value ↔
      ∃ i : Fin 4,byte=⟨0,4*cell.val+i.val⟩ ∧ value=integerBytes 4 stored i := by
  rw [MemoryAccess.atPhysical_iff_index]
  constructor
  · rintro ⟨i,hl,hv⟩
    have eq:=Option.some.inj ((access_resolves cell stored i).symm.trans hl)
    exact ⟨i,eq.symm,hv.symm⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i,access_resolves cell stored i,rfl⟩

theorem observer_physical (i : Fin 8) (byte : PhysicalByte) (value : SymbolicByte) :
    (observerOperation i).reads memory.layout byte value ↔
      byte=(site i).physical ∧ value=output (site i).physical := by
  constructor
  · rintro ⟨a,ha,h⟩
    cases ha
    exact observer_access_physical_unique memory.layout (site i)
      (output (site i).physical) byte value (site_resolves i) h
  · rintro ⟨rfl,rfl⟩
    refine ⟨_,rfl,?_⟩
    rw [MemoryAccess.atPhysical_iff_index]
    refine ⟨⟨0,by change 0<1;decide⟩,?_,rfl⟩
    rw [singletonFootprint_byte]
    exact site_resolves i

theorem writes_shape (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    graph.toByteGraph.writes id byte value ↔
      ∃ cell : Fin 2,∃ i : Fin 4,
        id=3+4*cell.val ∧ byte=⟨0,4*cell.val+i.val⟩ ∧
        value=integerBytes 4 (1 : BitVec 32) i := by
  change (∃ op,graph.memory? id=some op ∧ op.writes memory.layout byte value) ↔ _
  rw [operation_lookup]
  by_cases h2 : id=3
  · subst id
    simp [operation,store,MemoryOperation.writes,access_physical,Fin.exists_fin_succ]
  · by_cases h6 : id=7
    · subst id
      simp [operation,store,MemoryOperation.writes,access_physical,Fin.exists_fin_succ]
    · have none : ∀ op,operation id=some op → op.write=none := by
        intro op ho
        by_cases h3 : id=2
        · subst id
          simp only [operation,ite_true,ite_false,reduceCtorEq] at ho
          cases ho
          rfl
        · by_cases h7 : id=6
          · subst id
            simp only [operation,ite_true,ite_false,reduceCtorEq] at ho
            cases ho
            rfl
          · simp only [operation,if_neg h2,if_neg h3,if_neg h6,if_neg h7] at ho
            split at ho
            · cases ho;rfl
            · cases ho
      constructor
      · rintro ⟨op,ho,a,ha,_⟩
        rw [none op ho] at ha
        cases ha
      · rintro ⟨cell,i,hi,_,_⟩
        fin_cases cell <;> simp_all

theorem single_writer (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : graph.toByteGraph.writes x byte vx)
    (hy : graph.toByteGraph.writes y byte vy) : x=y ∧ vx=vy := by
  obtain ⟨cell,i,rfl,hb,rfl⟩:=(writes_shape x byte vx).mp hx
  obtain ⟨other,j,rfl,hc,rfl⟩:=(writes_shape y byte vy).mp hy
  have offsets:=congrArg PhysicalByte.offset (hb.symm.trans hc)
  change 4*cell.val+i.val=4*other.val+j.val at offsets
  have hi:=i.isLt
  have hj:=j.isLt
  have equal : cell=other := by apply Fin.ext;omega
  subst other
  have index : i=j := by apply Fin.ext;omega
  subst j
  exact ⟨rfl,rfl⟩

end PTX.Model.Tests.LoadBufferingExecution
