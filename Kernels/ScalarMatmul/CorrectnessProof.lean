import Kernels.ScalarMatmul.Proof

namespace ScalarMatmul
open PTX.Model

-- EventInventory
def parameterEvents (raw : RawParameters) (p : Params) (thread : ThreadCoord (geometry p)) :
    List (Event SymbolicByte) :=
  (List.finRange 6).map fun slot=>parameterEvent p thread slot (raw.answers slot).encoded (raw.answers slot).size

def exitEvent (p : Params) (thread : ThreadCoord (geometry p)) (instruction : Nat) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,.threadExit⟩

def outputEvent (p : Params) (thread : ThreadCoord (geometry p)) (instruction : Nat)
    (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,
    .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩

theorem raw_parameter_events (raw : RawParameters) (p : Params) (thread : ThreadCoord (geometry p)) :
    (raw.state p thread).events=
      [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++parameterEvents raw p thread := by
  rfl

theorem row_guard_metadata (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) (m : BitVec 32) :
    (afterRowGuard p thread s m).query=s.query ∧
    (afterRowGuard p thread s m).instruction=s.instruction+10 ∧
    (afterRowGuard p thread s m).events=s.events := by
  have frame:=coordinate_prefix_frame p thread s 8 (by decide)
  cases h : rowInactive p thread m <;>
    simp [afterRowGuard,afterRowCompare,h,MachineState.write,MachineState.advance,
      frame.2.2.1,frame.2.2.2.1,frame.2.2.2.2,Nat.add_assoc]

theorem col_guard_metadata (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) (m n : BitVec 32) :
    (afterColGuard p thread s m n).query=s.query ∧
    (afterColGuard p thread s m n).instruction=s.instruction+12 ∧
    (afterColGuard p thread s m n).events=s.events := by
  have frame:=row_guard_metadata p thread s m
  cases h : colInactive p thread n <;>
    simp [afterColGuard,afterColCompare,h,MachineState.write,MachineState.advance,
      frame.1,frame.2.1,frame.2.2,Nat.add_assoc]

theorem loop_limit_metadata (s : MachineState) (k : BitVec 32) :
    (loopGuarded s k k.toNat).query=s.query ∧
    (loopGuarded s k k.toNat).instruction=s.instruction+2 ∧
    (loopGuarded s k k.toNat).events=s.events := by
  simp [loopGuarded,loop_guard_at_limit,loopCompared,MachineState.write,MachineState.advance,Nat.add_assoc]

theorem raw_entry_metadata (raw : RawParameters) (p : Params) (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread raw.m=false) (hcol : colInactive p thread raw.n=false) :
    (raw.entry p thread).query=6 ∧ (raw.entry p thread).instruction=28 ∧
    (raw.entry p thread).events=(raw.state p thread).events := by
  have parameters:=raw_parameter_frame raw p thread
  have guards:=col_guard_metadata p thread (raw.state p thread) raw.m raw.n
  have frame:=initial_prefix_frame p thread (raw.state p thread) raw.m raw.n raw.k raw.aPtr raw.bPtr 9 (by decide)
  have events:=initial_events_unchanged p thread (raw.state p thread) raw.m raw.n raw.k raw.aPtr raw.bPtr hrow hcol
  refine ⟨?_,?_,events⟩
  · change (initialPrefix p thread (raw.state p thread) raw.m raw.n raw.k raw.aPtr raw.bPtr 9).query=6
    rw [frame.2.2.1,guards.1,parameters.2.2.1]
  · change (initialPrefix p thread (raw.state p thread) raw.m raw.n raw.k raw.aPtr raw.bPtr 9).instruction=28
    rw [frame.2.2.2.1,guards.2.1,parameters.2.2.2]

theorem exit_result_events (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    (exitResult p thread s).events=s.events++[exitEvent p thread s.instruction] := rfl

theorem output_result_events (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (access : MemoryAccess SymbolicByte) :
    (outputResult p thread s access).events=s.events++[outputEvent p thread s.instruction access] := rfl

def ThreadData.events (data : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) :
    List (Event SymbolicByte) :=
  [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++
  parameterEvents data.parameters p thread++
  match data.outcome with
  | .rowOut=>[exitEvent p thread 17]
  | .colOut=>[exitEvent p thread 19]
  | .active history write=>historyEvents p thread 28 history++
      [outputEvent p thread (34+9*data.parameters.k.toNat) write,
       exitEvent p thread (35+9*data.parameters.k.toNat)]

#print axioms raw_parameter_events
#print axioms row_guard_metadata
#print axioms col_guard_metadata
#print axioms loop_limit_metadata
#print axioms raw_entry_metadata
#print axioms exit_result_events
#print axioms output_result_events


theorem thread_data_events (data : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (valid : data.Valid p thread O) :
    (data.finalState p thread).events=data.events p thread := by
  rcases data with ⟨raw,outcome⟩
  cases outcome with
  | rowOut=>
    have guards:=row_guard_metadata p thread (raw.state p thread) raw.m
    have parameters:=raw_parameter_frame raw p thread
    change (exitResult p thread (afterRowGuard p thread (raw.state p thread) raw.m)).events=_
    rw [exit_result_events,guards.2.2,guards.2.1,parameters.2.2.2,raw_parameter_events]
    simp only [ThreadData.events,List.append_assoc,List.cons_append,List.nil_append]
  | colOut=>
    have guards:=col_guard_metadata p thread (raw.state p thread) raw.m raw.n
    have parameters:=raw_parameter_frame raw p thread
    change (exitResult p thread (afterColGuard p thread (raw.state p thread) raw.m raw.n)).events=_
    rw [exit_result_events,guards.2.2,guards.2.1,parameters.2.2.2,raw_parameter_events]
    simp only [ThreadData.events,List.append_assoc,List.cons_append,List.nil_append]
  | active history write=>
    obtain ⟨hrow,hcol,hlen,hvalid,haccess⟩:=valid
    have entryMeta:=raw_entry_metadata raw p thread hrow hcol
    have histMeta:=history_metadata p thread O (raw.entry p thread) raw.k
      (raw.a0 p thread) (raw.b0 p thread) raw.stride history hvalid
    have histEvents:=history_events p thread O (raw.entry p thread) raw.k
      (raw.a0 p thread) (raw.b0 p thread) raw.stride history hvalid
    let lastState:=raw.loopEnd p thread history
    let guarded:=loopGuarded lastState raw.k raw.k.toNat
    let stored:=outputPrefix guarded (rowWord p thread) raw.stride (colBytes p thread) raw.cPtr 4
    have lastInstruction : lastState.instruction=28+9*raw.k.toNat := by
      change (historyState p thread (raw.entry p thread) raw.k
        (raw.a0 p thread) (raw.b0 p thread) raw.stride history).instruction=_
      rw [histMeta.2,entryMeta.2.1,hlen]
    have lastEvents : lastState.events=(raw.state p thread).events++historyEvents p thread 28 history := by
      change (historyState p thread (raw.entry p thread) raw.k
        (raw.a0 p thread) (raw.b0 p thread) raw.stride history).events=_
      rw [histEvents,entryMeta.2.1,entryMeta.2.2]
    have guardMeta:=loop_limit_metadata lastState raw.k
    have outputMeta:=output_prefix_frame guarded (rowWord p thread) raw.stride (colBytes p thread) raw.cPtr 4 (by decide)
    have storedEvents : stored.events=lastState.events := outputMeta.2.2.2.2.trans guardMeta.2.2
    have storedInstruction : stored.instruction=34+9*raw.k.toNat := by
      change (outputPrefix guarded (rowWord p thread) raw.stride (colBytes p thread) raw.cPtr 4).instruction=_
      rw [outputMeta.2.2.2.1,guardMeta.2.1,lastInstruction]
      omega
    have storedFrame:=output_result_frame p thread stored write
    have exitInstruction : stored.instruction+1=35+9*raw.k.toNat := by
      rw [storedInstruction]
      omega
    change (exitResult p thread (outputResult p thread stored write)).events=_
    rw [exit_result_events,output_result_events,storedFrame.2.2.2.1,
      exitInstruction,storedInstruction,storedEvents,lastEvents,raw_parameter_events]
    simp only [ThreadData.events,List.append_assoc,List.cons_append,List.nil_append]

theorem complete_run_events (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ data : ThreadData,
      data.ParameterOracle O ∧ data.Valid p thread O ∧
      data.steps≤steps ∧ (runState p profile thread O steps).events=data.events p thread := by
  obtain ⟨data,ho,hvalid,hsteps,hrun⟩:=complete_run_normal_form p profile thread O steps hexit
  exact ⟨data,ho,hvalid,hsteps,by rw [hrun];exact thread_data_events data p thread O hvalid⟩

#print axioms thread_data_events
#print axioms complete_run_events

-- MemoryCases
def parameterOperation (p : Params) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot)
    (answer : ParameterAnswer slot) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
    some (parameterAccess p slot answer.encoded answer.size),none⟩

def inputOperation (p : Params) (thread : ThreadCoord (geometry p))
    (access : MemoryAccess SymbolicByte) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩

def outputOperation (p : Params) (thread : ThreadCoord (geometry p))
    (access : MemoryAccess SymbolicByte) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩

theorem history_event_data (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 stride : BitVec 64)
    (instruction : Nat) (history : List IterationData) (event : Event SymbolicByte)
    (valid : HistoryValid p thread O entry k a0 b0 stride history)
    (mem : event∈historyEvents p thread instruction history) :
    ∃ (point : Nat) (raw : BitVec 64) (value : ℝ) (access : MemoryAccess SymbolicByte),
      event=inputEvent p thread point access ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access := by
  induction history with
  | nil=>simp [historyEvents] at mem
  | cons data earlier ih=>
    simp only [historyEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with old | rfl | rfl
    · exact ih valid.1 old
    · exact ⟨instruction+9*earlier.length+2,pointerAfter a0 4 earlier.length,
        data.a,data.readA,rfl,valid.2.2.2.2.1⟩
    · exact ⟨instruction+9*earlier.length+3,pointerAfter b0 stride earlier.length,
        data.b,data.readB,rfl,valid.2.2.2.2.2⟩

theorem data_memory_cases (data : ThreadData) (p : Params)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (valid : data.Valid p thread O) (event : Event SymbolicByte) (op : MemoryOperation SymbolicByte)
    (mem : event∈data.events p thread) (hmemory : event.memory?=some op) :
    (∃ slot : ParameterSlot,op=parameterOperation p thread slot (data.parameters.answers slot)) ∨
    (∃ (raw : BitVec 64) (value : ℝ) (access : MemoryAccess SymbolicByte),
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access ∧
      (op=inputOperation p thread access ∨ op=outputOperation p thread access)) := by
  simp only [ThreadData.events,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (start | parameter) | body
  · subst event;cases hmemory
  · obtain ⟨slot,_,hevent⟩:=List.mem_map.mp parameter
    left
    refine ⟨slot,?_⟩
    subst event
    exact (Option.some.inj hmemory).symm
  · cases hout : data.outcome with
    | rowOut=>
      simp only [hout,List.mem_cons,List.not_mem_nil,or_false] at body
      subst event;cases hmemory
    | colOut=>
      simp only [hout,List.mem_cons,List.not_mem_nil,or_false] at body
      subst event;cases hmemory
    | active history write=>
      rw [hout] at body
      have facts:=valid
      simp only [ThreadData.Valid,hout] at facts
      obtain ⟨hrow,hcol,hlen,hvalid,hwrite⟩:=facts
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at body
      rcases body with read | store | done
      · obtain ⟨point,raw,value,access,hevent,haccess⟩:=
          history_event_data p thread O (data.parameters.entry p thread) data.parameters.k
            (data.parameters.a0 p thread) (data.parameters.b0 p thread) data.parameters.stride
            28 history event hvalid read
        subst event
        exact Or.inr ⟨raw,value,access,haccess,Or.inl (Option.some.inj hmemory).symm⟩
      · subst event
        exact Or.inr ⟨data.parameters.finalAddress p thread,historyAccumulator history,write,
          hwrite,Or.inr (Option.some.inj hmemory).symm⟩
      · subst event;cases hmemory

#print axioms history_event_data
#print axioms data_memory_cases

-- GlobalCases
theorem complete_event_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) (answer : ParameterAnswer slot),
      op=parameterOperation p thread slot answer) ∨
    (∃ (thread : ThreadCoord (geometry p)) (data : ThreadData),
      data.Valid p thread (e.execution.oracle thread) ∧
      data.ParameterOracle (e.execution.oracle thread) ∧
      e.execution.finalState thread=data.finalState p thread ∧
      ∃ (history : List IterationData) (write : MemoryAccess SymbolicByte),
        data.outcome=.active history write ∧
        ((∃ (point : Nat) (raw : BitVec 64) (value : ℝ) (access : MemoryAccess SymbolicByte),
          MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
            ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access ∧
          op=inputOperation p thread access ∧
          (e.toGraph rf co sc).event? id=some (inputEvent p thread point access)) ∨
         (op=outputOperation p thread write ∧
          (e.toGraph rf co sc).event? id=
            some (outputEvent p thread (34+9*data.parameters.k.toNat) write)))) ∨
    (∃ site ∈ e.domain.sites,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (e.toGraph rf co sc).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) := by
  cases he : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    have hmem : event∈e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hmem
    rcases hmem with ((hstart | hraw) | hend) | hobs
    · subst event;cases hm
    · obtain ⟨thread,ht⟩:=(e.execution.event_mem event).mp hraw
      obtain ⟨data,ho,hd,hsteps,hfinal⟩:=complete_run_normal_form p profile thread
        (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
      have hf : e.execution.finalState thread=data.finalState p thread := hfinal
      change event∈(runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events at ht
      rw [hfinal,thread_data_events data p thread (e.execution.oracle thread) hd] at ht
      simp only [ThreadData.events,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with (hstart | hparameter) | hbody
      · subst event;cases hm
      · obtain ⟨slot,_,hevent⟩:=List.mem_map.mp hparameter
        subst event
        exact Or.inl ⟨thread,slot,data.parameters.answers slot,(Option.some.inj hm).symm⟩
      · cases hout : data.outcome with
        | rowOut=>
          simp only [hout,List.mem_cons,List.not_mem_nil,or_false] at hbody
          subst event;cases hm
        | colOut=>
          simp only [hout,List.mem_cons,List.not_mem_nil,or_false] at hbody
          subst event;cases hm
        | active history write=>
          rw [hout] at hbody
          have valid:=hd
          simp only [ThreadData.Valid,hout] at valid
          obtain ⟨hrow,hcol,hlen,hvalid,hwrite⟩:=valid
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hbody
          rcases hbody with hread | hstore | hexit
          · obtain ⟨point,raw,value,access,hevent,haccess⟩:=
              history_event_data p thread (e.execution.oracle thread) (data.parameters.entry p thread)
                data.parameters.k (data.parameters.a0 p thread) (data.parameters.b0 p thread)
                data.parameters.stride 28 history event hvalid hread
            subst event
            exact Or.inr (Or.inl ⟨thread,data,hd,ho,hf,history,write,hout,
              Or.inl ⟨point,raw,value,access,haccess,(Option.some.inj hm).symm,rfl⟩⟩)
          · subst event
            exact Or.inr (Or.inl ⟨thread,data,hd,ho,hf,history,write,hout,
              Or.inr ⟨(Option.some.inj hm).symm,rfl⟩⟩)
          · subst event;cases hm
    · subst event;cases hm
    · obtain ⟨site,hs,hevent⟩:=List.mem_map.mp hobs
      subst event
      exact Or.inr (Or.inr ⟨site,hs,(Option.some.inj hm).symm,rfl⟩)

theorem global_byte_not_parameter (p : Params) (address : ByteAddress) (byte : PhysicalByte)
    (hspace : address.space=.global p.launch.device)
    (h : (memory p).layout address=some byte) : byte.allocation≠3 := by
  simp only [memory,hspace] at h
  split at h
  · split at h
    · cases h;simp
    · split at h
      · cases h;simp
      · split at h
        · cases h;simp
        · cases h
  · cases h

theorem actual_global4_shape (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (value : ℝ) (access : MemoryAccess SymbolicByte)
    (h : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
      ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access) :
    access.footprint.space=.global p.launch.device ∧ access.footprint.size=4 ∧
      access.footprint.base.toNat%4=0 := by
  obtain ⟨address,hr,hs,hbase,hsize,_,_,_,halign,_⟩ :=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId thread) .global raw
      ⟨4,by decide,realBytes .f32 value⟩ 4 access h
  have hm:=congrArg (Option.map ByteAddress.space) hr
  change some (MemorySpace.global p.launch.device)=some address.space at hm
  exact ⟨hs.trans (Option.some.inj hm).symm,hsize,by simpa [hbase] using halign⟩

#print axioms complete_event_memory_cases
#print axioms global_byte_not_parameter
#print axioms actual_global4_shape

-- ParameterMemory
theorem complete_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (data : ThreadData)
      (history : List IterationData) (write : MemoryAccess SymbolicByte),
      data.Valid p thread (e.execution.oracle thread) ∧ data.ParameterOracle (e.execution.oracle thread) ∧
      data.outcome=.active history write ∧ e.execution.finalState thread=data.finalState p thread ∧
      (e.toGraph rf co sc).event? id=some (outputEvent p thread (34+9*data.parameters.k.toNat) write) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (data.parameters.finalAddress p thread) ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩
        4=.ok write ∧ write.atPhysical (memory p).layout byte value := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at hphysical
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op hm with
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,data,hd,ho,hfinal,history,write,hout,hkind⟩ | ⟨site,hs,rfl,he⟩
  · cases hw
  · rcases hkind with hread | ⟨rfl,he⟩
    · obtain ⟨point,raw,x,read,haccess,rfl,he⟩:=hread
      cases hw
    · have heq : access=write := (Option.some.inj hw).symm
      subst access
      have valid:=hd
      simp only [ThreadData.Valid,hout] at valid
      obtain ⟨hrow,hcol,hlen,hhistory,hwrite⟩:=valid
      exact ⟨thread,data,history,write,hd,ho,hout,hfinal,he,hwrite,hphysical⟩
  · cases hw

theorem complete_parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨3,offset⟩ value := by
  intro hw
  obtain ⟨thread,data,history,write,hd,ho,hout,hfinal,he,hwrite,hphysical⟩:=
    complete_write_global_access p profile initial e complete rf co sc id ⟨3,offset⟩ value hw
  have hshape:=actual_global4_shape p thread _ (historyAccumulator history) write hwrite
  obtain ⟨address,hvalue,hlayout⟩:=hphysical
  have hc : write.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have hs : address.space=.global p.launch.device := hc.1.trans hshape.1
  exact global_byte_not_parameter p address ⟨3,offset⟩ hs hlayout rfl

theorem complete_parameter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨3,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact complete_parameter_unwritten p profile initial e complete rf co sc offset w v hw
  · exact complete_parameter_unwritten p profile initial e complete rf co sc offset w v hw

#print axioms complete_write_global_access
#print axioms complete_parameter_unwritten
#print axioms complete_parameter_untainted

-- ObserverCause
theorem raw_event_in_observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (event : Event SymbolicByte)
    (h : event ∈ e.execution.events) : event ∈ e.events := by
  simp only [ObservedExecution.events]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem complete_exit_event_for_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (hd : d.Valid p thread (e.execution.oracle thread))
    (hfinal : e.execution.finalState thread=d.finalState p thread) :
    ∃ id,(e.toGraph rf co sc).event? id=some (exitEvent p thread d.steps) := by
  have ht : exitEvent p thread d.steps ∈ e.execution.threadEvents thread := by
    change _ ∈ (e.execution.finalState thread).events
    rw [hfinal,thread_data_events d p thread (e.execution.oracle thread) hd]
    cases hout : d.outcome <;> simp [ThreadData.events,ThreadData.steps,hout]
  have he:=raw_event_in_observed p profile initial e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  exact List.mem_iff_getElem?.mp he

theorem end_event_exists (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ∃ id,(e.toGraph rf co sc).event? id=
      some ⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ := by
  have hmem : (⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ : Event SymbolicByte) ∈ e.events := by
    simp [ObservedExecution.events,kernel]
  exact List.mem_iff_getElem?.mp hmem

theorem complete_memory_proxy_generic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    op.attributes.proxy=.generic := by
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op h with
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,data,hd,ha,hfinal,history,write,ho,hkind⟩ | ⟨site,hs,rfl,he⟩
  · rfl
  · rcases hkind with ⟨point,raw,value,access,haccess,rfl,he⟩ | ⟨rfl,he⟩ <;> rfl
  · rfl

theorem write_cause_to_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (read write : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (e.toGraph rf co sc).event? read=
      some (observerEvent (geometry p).launch site (e.observed site.physical)))
    (written : SymbolicByte) (hw : (e.toGraph rf co sc).toByteGraph.writes write site.physical written) :
    (e.toGraph rf co sc).wgmmaAwareCause barriers mbarriers site.physical write read := by
  let g:=e.toGraph rf co sc
  obtain ⟨thread,d,history,output,hd,ha,ho,hfinal,hout,haccess,hphysical⟩ :=
    complete_write_global_access p profile initial e complete rf co sc write site.physical written hw
  obtain ⟨op,hm,access,hwrite,address,hvalue,hlayout⟩:=hw
  change g.memory? write=some op at hm
  have hproxy:=complete_memory_proxy_generic p profile initial e complete rf co sc write op hm
  have hc : access.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have hr : g.memory? read=some
      ⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ := by
    simp [g,ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  obtain ⟨exit,hexit⟩:=complete_exit_event_for_data p profile initial e rf co sc thread d hd hfinal
  obtain ⟨finish,hfinish⟩:=end_event_exists p profile initial e rf co sc
  have hwaddress : g.accessesAddress write address site.physical :=
    ⟨hlayout,op,access,hm,Or.inr hwrite,hc⟩
  have hraddress : g.accessesAddress read site.address site.physical :=
    ⟨e.domain.resolved site hs,_,⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,
      hr,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩
  have hpo : g.po write exit := by
    refine ⟨⟨(geometry p).threadId thread,34+9*d.parameters.k.toNat,0,0⟩,
      ⟨(geometry p).threadId thread,d.steps,0,0⟩,?_,?_,rfl,Or.inl ?_⟩
    · simp [g,ExecutionGraph.programPoint,hout,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [g,ExecutionGraph.programPoint,hexit,exitEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ThreadData.steps,ho]
  have hdone : g.completionSW exit finish :=
    Or.inl ⟨_,_,⟨(geometry p).threadId thread,d.steps,0,0⟩,(geometry p).launch,
      hexit,hfinish,rfl,rfl,rfl,rfl,LaunchGeometry.threadId_launch (geometry p) thread⟩
  have hobs : g.completionSW finish read :=
    Or.inr (Or.inl ⟨_,_,(geometry p).launch,site.address,hfinish,he,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  have hord:=g.completion_cause_from_exit barriers site.physical write exit finish read address site.address
    .generic .generic hwaddress hraddress ⟨op,hm,hproxy⟩ ⟨_,hr,rfl⟩ (by decide) hpo hdone hobs
  exact g.copy_aware_cause_subset_wgmma_cause barriers mbarriers site.physical
    (g.ordinary_cause_subset_copy_aware_cause barriers mbarriers site.physical hord)

#print axioms write_cause_to_observer


theorem parameter_access_allocation (p : Params) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (answer : ParameterAnswer slot) (byte : PhysicalByte)
    (value : SymbolicByte)
    (h : (parameterAccess p slot answer.encoded answer.size).atPhysical (memory p).layout byte value) :
    byte.allocation=3 := by
  obtain ⟨i,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have hr:=parameter_byte_resolves p slot answer.encoded answer.size i
  exact congrArg PhysicalByte.allocation (Option.some.inj (hl.symm.trans hr))


#print axioms complete_exit_event_for_data
#print axioms end_event_exists
#print axioms complete_memory_proxy_generic
#print axioms parameter_access_allocation

-- MemoryRegime
section MemoryRegime
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
local notation "g" => e.toGraph rf co sc
local notation "cause" => ExecutionGraph.wgmmaAwareCause (e.toGraph rf co sc) barriers mbarriers
include complete

theorem parameter_operation_no_race (id : Nat) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (answer : ParameterAnswer slot)
    (hm : (g).memory? id=some (parameterOperation p thread slot answer)) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id := by
  apply ByteGraph.readonly_no_race_of_unwritten_reads
  · intro byte written hw
    obtain ⟨operation,hop,access,hwrite,_⟩:=hw
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hwrite
  · intro byte readValue hr write written hw
    obtain ⟨operation,hop,access,hread,hphysical⟩:=hr
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hread
    have hb:=parameter_access_allocation p thread slot answer byte readValue hphysical
    rcases byte with ⟨allocation,offset⟩
    change allocation=3 at hb
    subst allocation
    exact complete_parameter_unwritten p profile initial e complete rf co sc offset write written hw

theorem observer_operation_no_race (id : Nat) (site : GlobalObservationSite)
    (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id := by
  have hm : (g).memory? id=some
      ⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  apply ByteGraph.readonly_no_race_of_incoming_causes
  · intro byte written hw
    obtain ⟨operation,hop,access,hwrite,_⟩:=hw
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hwrite
  · intro byte readValue hr write written hw
    obtain ⟨operation,hop,access,hread,hphysical⟩:=hr
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hread
    have hb:=observer_access_physical_unique (memory p).layout site (e.observed site.physical)
      byte readValue (e.domain.resolved site hs) hphysical
    rw [hb.1] at hw ⊢
    exact write_cause_to_observer p profile initial e complete rf co sc barriers mbarriers
      id write site hs he written hw

theorem complete_operation_memory_regime (id : Nat) (op : MemoryOperation SymbolicByte)
    (hm : (g).memory? id=some op) :
    (∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id) ∨
    (op.wellFormed ∧ ∀ access,(op.read=some access ∨ op.write=some access) →
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0) := by
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op hm with
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,d,hd,ha,hf,history,write,ho,hkind⟩ | ⟨site,hs,rfl,he⟩
  · exact Or.inl (parameter_operation_no_race p profile initial e complete rf co sc barriers mbarriers
      id thread slot answer hm)
  · right
    rcases hkind with ⟨point,raw,value,read,haccess,rfl,he⟩ | ⟨rfl,he⟩
    · have hshape:=actual_global4_shape p thread raw value read haccess
      constructor
      · simp [inputOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · have heq : access=read := (Option.some.inj hr).symm
          subst access;exact hshape.2
        · cases hw
    · have hvalid:=hd
      simp only [ThreadData.Valid,ho] at hvalid
      obtain ⟨hrow,hcol,hlen,hhistory,haccess⟩:=hvalid
      have hshape:=actual_global4_shape p thread _ (historyAccumulator history) write haccess
      constructor
      · simp [outputOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · cases hr
        · have heq : access=write := (Option.some.inj hw).symm
          subst access;exact hshape.2
  · exact Or.inl (observer_operation_no_race p profile initial e complete rf co sc barriers mbarriers
      id site hs he)

theorem complete_no_mixed_size_race : (g).toByteGraph.noMixedSizeRace (g).po cause := by
  intro x y hrace
  have hraceCopy:=hrace
  obtain ⟨byte,hconflict,_,_,_⟩:=hraceCopy
  obtain ⟨mx,ny,a,b,hxm,hyn,_,_,hov⟩:=hconflict.2.1
  rcases complete_operation_memory_regime p profile initial e complete rf co sc barriers mbarriers x mx hxm with hx | ⟨hm,hsx⟩
  · exact False.elim ((hx y).1 hrace)
  · rcases complete_operation_memory_regime p profile initial e complete rf co sc barriers mbarriers y ny hyn with hy | ⟨hn,hsy⟩
    · exact False.elim ((hy x).2 hrace)
    · exact ByteGraph.uniformSize_of_aligned_overlap (g).toByteGraph x y mx ny 4 hxm hyn hm hn hsx hsy hconflict.2.1
end MemoryRegime
#print axioms complete_no_mixed_size_race

-- ParameterBytes
theorem consistent_parameter_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      e.execution.oracle thread slot.val=.scalar value ∧
      (slotType slot).accepts value ∧ encodeMemoryValue (slotType slot) value=some encoded ∧
      ∀ i : Fin encoded.size,encoded.bytes i=initial ⟨3,slotOffset slot+i.val⟩ := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  obtain ⟨value,encoded,hsize,id,ho,ht,he,hid,hreads⟩ :=
    complete_parameter_read_in_graph p profile initial e consistent.1 complete w.rf w.co w.sc thread slot
  refine ⟨value,encoded,hsize,ho,ht,he,?_⟩
  intro i
  have huntainted:=complete_parameter_untainted p profile initial e complete w.rf w.co w.sc
    (w.cause e) (slotOffset slot+i.val) id
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨3,slotOffset slot+i.val⟩ (encoded.bytes i) (hreads i) huntainted
    (fun write written=>complete_parameter_unwritten p profile initial e complete w.rf w.co w.sc
      (slotOffset slot+i.val) write written)


#print axioms consistent_parameter_bytes

-- ParameterValues
theorem pre_parameter_a (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,0+i.val⟩=integerBytes 8 p.a i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨0+i.val,by omega⟩
  have hb8 : 0+i.val<8 := by omega
  simpa [parameterByte,hb8] using h

theorem consistent_parameter_a (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 0=.scalar (.bits 64 p.a) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 0
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.a := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨3,0+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_a p initial a b pre i)
  simpa [hvalue] using ho

#print axioms pre_parameter_a
#print axioms consistent_parameter_a

theorem pre_parameter_b (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,8+i.val⟩=integerBytes 8 p.b i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨8+i.val,by omega⟩
  have hb8 : ¬8+i.val<8 := by omega
  have hb16 : 8+i.val<16 := by omega
  simpa [parameterByte,hb8,hb16] using h

theorem consistent_parameter_b (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 1=.scalar (.bits 64 p.b) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 1
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.b := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨3,8+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_b p initial a b pre i)
  simpa [hvalue] using ho

#print axioms pre_parameter_b
#print axioms consistent_parameter_b

theorem pre_parameter_c (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,16+i.val⟩=integerBytes 8 p.c i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨16+i.val,by omega⟩
  have hb8 : ¬16+i.val<8 := by omega
  have hb16 : ¬16+i.val<16 := by omega
  have hb24 : 16+i.val<24 := by omega
  simpa [parameterByte,hb8,hb16,hb24] using h

theorem consistent_parameter_c (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 2=.scalar (.bits 64 p.c) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 2
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.c := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨3,16+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_c p initial a b pre i)
  simpa [hvalue] using ho

#print axioms pre_parameter_c
#print axioms consistent_parameter_c

theorem pre_parameter_m (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 4) :
    initial ⟨3,24+i.val⟩=integerBytes 4 p.m i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨24+i.val,by omega⟩
  have hb8 : ¬24+i.val<8 := by omega
  have hb16 : ¬24+i.val<16 := by omega
  have hb24 : ¬24+i.val<24 := by omega
  have hb28 : 24+i.val<28 := by omega
  simpa [parameterByte,hb8,hb16,hb24,hb28] using h

theorem consistent_parameter_m (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 3=.scalar (.bits 32 p.m) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 3
  obtain ⟨bits,rfl⟩:=unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.m := by
    apply integerBytes_injective 4
    intro i
    have h : integerBytes 4 bits i=initial ⟨3,24+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_m p initial a b pre i)
  simpa [hvalue] using ho

#print axioms pre_parameter_m
#print axioms consistent_parameter_m

theorem pre_parameter_n (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 4) :
    initial ⟨3,28+i.val⟩=integerBytes 4 p.n i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨28+i.val,by omega⟩
  have hb8 : ¬28+i.val<8 := by omega
  have hb16 : ¬28+i.val<16 := by omega
  have hb24 : ¬28+i.val<24 := by omega
  have hb28 : ¬28+i.val<28 := by omega
  have hb32 : 28+i.val<32 := by omega
  simpa [parameterByte,hb8,hb16,hb24,hb28,hb32] using h

theorem consistent_parameter_n (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 4=.scalar (.bits 32 p.n) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 4
  obtain ⟨bits,rfl⟩:=unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.n := by
    apply integerBytes_injective 4
    intro i
    have h : integerBytes 4 bits i=initial ⟨3,28+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_n p initial a b pre i)
  simpa [hvalue] using ho

#print axioms pre_parameter_n
#print axioms consistent_parameter_n

theorem pre_parameter_k (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 4) :
    initial ⟨3,32+i.val⟩=integerBytes 4 p.k i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨32+i.val,by omega⟩
  have hb8 : ¬32+i.val<8 := by omega
  have hb16 : ¬32+i.val<16 := by omega
  have hb24 : ¬32+i.val<24 := by omega
  have hb28 : ¬32+i.val<28 := by omega
  have hb32 : ¬32+i.val<32 := by omega
  simpa [parameterByte,hb8,hb16,hb24,hb28,hb32] using h

theorem consistent_parameter_k (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 5=.scalar (.bits 32 p.k) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 5
  obtain ⟨bits,rfl⟩:=unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.k := by
    apply integerBytes_injective 4
    intro i
    have h : integerBytes 4 bits i=initial ⟨3,32+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_k p initial a b pre i)
  simpa [hvalue] using ho

#print axioms pre_parameter_k
#print axioms consistent_parameter_k

theorem scalar_bits_injective (width : Nat) : Function.Injective (Scalar.bits width) := by
  intro a b h
  cases h
  rfl

theorem consistent_data_parameters (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (d : ThreadData) (ha : d.ParameterOracle (e.execution.oracle thread)) :
    d.parameters.aPtr=p.a ∧ d.parameters.bPtr=p.b ∧ d.parameters.cPtr=p.c ∧
    d.parameters.m=p.m ∧ d.parameters.n=p.n ∧ d.parameters.k=p.k := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply scalar_bits_injective 64
    apply OracleValue.scalar.inj
    exact ((ha 0).trans (congrArg OracleValue.scalar d.parameters.aValue)).symm.trans
      (consistent_parameter_a p profile initial a b pre e consistent complete thread)
  · apply scalar_bits_injective 64
    apply OracleValue.scalar.inj
    exact ((ha 1).trans (congrArg OracleValue.scalar d.parameters.bValue)).symm.trans
      (consistent_parameter_b p profile initial a b pre e consistent complete thread)
  · apply scalar_bits_injective 64
    apply OracleValue.scalar.inj
    exact ((ha 2).trans (congrArg OracleValue.scalar d.parameters.cValue)).symm.trans
      (consistent_parameter_c p profile initial a b pre e consistent complete thread)
  · apply scalar_bits_injective 32
    apply OracleValue.scalar.inj
    exact ((ha 3).trans (congrArg OracleValue.scalar d.parameters.mValue)).symm.trans
      (consistent_parameter_m p profile initial a b pre e consistent complete thread)
  · apply scalar_bits_injective 32
    apply OracleValue.scalar.inj
    exact ((ha 4).trans (congrArg OracleValue.scalar d.parameters.nValue)).symm.trans
      (consistent_parameter_n p profile initial a b pre e consistent complete thread)
  · apply scalar_bits_injective 32
    apply OracleValue.scalar.inj
    exact ((ha 5).trans (congrArg OracleValue.scalar d.parameters.kValue)).symm.trans
      (consistent_parameter_k p profile initial a b pre e consistent complete thread)

#print axioms consistent_data_parameters

-- BufferLayout
def elementAddress (p : Params) (buffer : Buffer) (i : Nat) : BitVec 64 :=
  p.pointer buffer+BitVec.ofNat 64 (4*i)
theorem element_address_nat (p : Params) (buffer : Buffer) (i : Fin (p.elements buffer))
    (hw : (p.pointer buffer).toNat+4*p.elements buffer≤2^64) :
    (elementAddress p buffer i.val).toNat=(p.pointer buffer).toNat+4*i.val := by
  have hi:=i.isLt
  have hoff : 4*i.val<2^64:=by omega
  have hbound : (p.pointer buffer).toNat+4*i.val<2^64:=by omega
  simp only [elementAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hoff,Nat.mod_eq_of_lt hbound]

noncomputable def bufferAccess (p : Params) (buffer : Buffer) (i : Fin (p.elements buffer)) (value : ℝ)
    (hw : (p.pointer buffer).toNat+4*p.elements buffer≤2^64) : MemoryAccess SymbolicByte :=
  ⟨⟨.global p.launch.device,elementAddress p buffer i.val,4,by decide,by
      rw [element_address_nat p buffer i hw];have hi:=i.isLt;omega⟩,realBytes .f32 value⟩
theorem buffer_byte_address (p : Params) (buffer : Buffer) (i : Fin (p.elements buffer)) (value : ℝ)
    (hw : (p.pointer buffer).toNat+4*p.elements buffer≤2^64) (j : Fin 4) :
    (bufferAccess p buffer i value hw).footprint.byteAt j=
      ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+4*i.val+j.val)⟩ := by
  simp only [bufferAccess,Footprint.byteAt,element_address_nat p buffer i hw]

theorem pre_buffer_layout (p : Params) (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (buffer : Buffer)
    (delta : Nat) (hdelta : delta<4*p.elements buffer) :
    (memory p).layout ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+delta)⟩=
      some ⟨allocation buffer,delta⟩ := by
  have hn:=pre.noWrap buffer
  have hmod : ((p.pointer buffer).toNat+delta)%18446744073709551616=(p.pointer buffer).toNat+delta :=
    Nat.mod_eq_of_lt (by omega)
  have hmem : (p.pointer buffer).toNat≤(p.pointer buffer).toNat+delta ∧
      (p.pointer buffer).toNat+delta<(p.pointer buffer).toNat+4*p.elements buffer := by omega
  have separate (other : Buffer) (hne : other≠buffer) :
      ¬((p.pointer other).toNat≤(p.pointer buffer).toNat+delta ∧
        (p.pointer buffer).toNat+delta<(p.pointer other).toNat+4*p.elements other) := by
    have hh:=pre.disjoint other buffer hne
    rcases hh with hz | hz | hleft | hright <;> omega
  cases buffer with
  | a=>
    simp only [Params.pointer,Params.elements] at hmod hmem
    simp [memory,Params.pointer,Params.elements,allocation,BitVec.toNat_ofNat,hmod,hmem]
  | b=>
    have hnotA:=separate .a (by decide)
    simp only [Params.pointer,Params.elements] at hmod hmem hnotA
    simp [memory,Params.pointer,Params.elements,allocation,BitVec.toNat_ofNat,hmod,hmem,hnotA]
  | c=>
    have hnotA:=separate .a (by decide)
    have hnotB:=separate .b (by decide)
    simp only [Params.pointer,Params.elements] at hmod hmem hnotA hnotB
    simp [memory,Params.pointer,Params.elements,allocation,BitVec.toNat_ofNat,hmod,hmem,hnotA,hnotB]

theorem buffer_byte_resolves (p : Params) (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (buffer : Buffer)
    (i : Fin (p.elements buffer)) (value : ℝ) (j : Fin 4) :
    (memory p).layout ((bufferAccess p buffer i value (pre.noWrap buffer)).footprint.byteAt j)=
      some ⟨allocation buffer,4*i.val+j.val⟩ := by
  rw [buffer_byte_address]
  simpa only [Nat.add_assoc] using pre_buffer_layout p initial a b pre buffer (4*i.val+j.val)
    (by have hi:=i.isLt;have hj:=j.isLt;omega)
#print axioms element_address_nat
#print axioms pre_buffer_layout
#print axioms buffer_byte_resolves


theorem buffer_access_valid (p : Params) (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (buffer : Buffer) (i : Fin (p.elements buffer)) (value : ℝ) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (elementAddress p buffer i.val) ⟨4,by decide,realBytes .f32 value⟩ 4=
      .ok (bufferAccess p buffer i value (pre.noWrap buffer)) := by
  apply MachineState.makeMemoryAccess_of_valid (memory p) ((geometry p).threadId thread) .global
    (elementAddress p buffer i.val) _ 4 ⟨.global p.launch.device,elementAddress p buffer i.val⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncate64,
      geometry,LaunchGeometry.threadId]
  · decide
  · rw [element_address_nat p buffer i (pre.noWrap buffer)]
    simp [Nat.add_mod,pre.aligned buffer (by have hi:=i.isLt;omega)]
  · change (elementAddress p buffer i.val).toNat%4=0
    rw [element_address_nat p buffer i (pre.noWrap buffer)]
    simp [Nat.add_mod,pre.aligned buffer (by have hi:=i.isLt;omega)]
  · intro j
    have hj : j.val<4:=j.isLt
    have hj64 : j.val%18446744073709551616=j.val:=Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,
      BitVec.add_def,hj64]
  · intro j
    change ((memory p).layout ((bufferAccess p buffer i value (pre.noWrap buffer)).footprint.byteAt j)).isSome=true
    rw [buffer_byte_resolves p initial a b pre buffer i value j];rfl


#print axioms buffer_access_valid

-- PointerArithmetic
theorem pointer_after_closed (pointer increment : BitVec 64) (j : Nat) :
    pointerAfter pointer increment j=pointer+BitVec.ofNat 64 j*increment := by
  induction j with
  | zero=>simp [pointerAfter]
  | succ j ih=>
    rw [pointerAfter,ih]
    simp [BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc]

theorem stride_bytes_closed (n : BitVec 32) :
    strideBytes n=BitVec.ofNat 64 (4*n.toNat) := by
  rw [strideBytes,←BitVec.ofNat_toNat]
  change BitVec.ofNat 64 n.toNat*BitVec.ofNat 64 4=_
  rw [←BitVec.ofNat_mul]
  congr 1
  omega

theorem row_product_closed (p : Params) (thread : ThreadCoord (geometry p))
    (nowrap : p.gridRows*p.blockRows≤2^32) :
    rowProduct p thread p.k=BitVec.ofNat 64 (row p thread*p.k.toNat) := by
  simp only [rowProduct,integerWideProduct,Bool.false_eq_true,reduceIte]
  have hr : (rowWord p thread).toNat=row p thread := row_word_no_wrap p thread nowrap
  rw [hr]

theorem column_bytes_closed (p : Params) (thread : ThreadCoord (geometry p))
    (nowrap : p.gridCols*p.blockCols≤2^32) :
    colBytes p thread=BitVec.ofNat 64 (4*col p thread) := by
  simp only [colBytes,integerWideProduct,Bool.false_eq_true,reduceIte]
  have hc : (colWord p thread).toNat=col p thread := col_word_no_wrap p thread nowrap
  rw [hc]
  change BitVec.ofNat 64 (col p thread*4)=_
  congr 1
  omega

theorem input_a_pointer_closed (p : Params) (thread : ThreadCoord (geometry p))
    (nowrap : p.gridRows*p.blockRows≤2^32) (j : Nat) :
    pointerAfter (p.a+rowProduct p thread p.k*4) 4 j=
      elementAddress p .a (row p thread*p.k.toNat+j) := by
  rw [pointer_after_closed,row_product_closed p thread nowrap]
  change (p.a+BitVec.ofNat 64 (row p thread*p.k.toNat)*BitVec.ofNat 64 4)+
    BitVec.ofNat 64 j*BitVec.ofNat 64 4=_
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_mul,BitVec.add_assoc,←BitVec.ofNat_add]
  simp only [elementAddress,Params.pointer]
  congr 2 <;> simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm]

theorem input_b_pointer_closed (p : Params) (thread : ThreadCoord (geometry p))
    (nowrap : p.gridCols*p.blockCols≤2^32) (j : Nat) :
    pointerAfter (p.b+colBytes p thread) (strideBytes p.n) j=
      elementAddress p .b (j*p.n.toNat+col p thread) := by
  rw [pointer_after_closed,column_bytes_closed p thread nowrap,stride_bytes_closed]
  rw [←BitVec.ofNat_mul,BitVec.add_assoc,←BitVec.ofNat_add]
  simp only [elementAddress,Params.pointer]
  congr 2 <;> simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm]

theorem output_pointer_closed (p : Params) (thread : ThreadCoord (geometry p))
    (rowNoWrap : p.gridRows*p.blockRows≤2^32) (colNoWrap : p.gridCols*p.blockCols≤2^32) :
    outputAddress (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c=
      elementAddress p .c (row p thread*p.n.toNat+col p thread) := by
  rw [outputAddress,stride_bytes_closed,column_bytes_closed p thread colNoWrap]
  have hrow : (rowWord p thread).setWidth 64=BitVec.ofNat 64 (row p thread) := by
    rw [←BitVec.ofNat_toNat]
    have hr : (rowWord p thread).toNat=row p thread := row_word_no_wrap p thread rowNoWrap
    rw [hr]
  rw [hrow,←BitVec.ofNat_mul,←BitVec.ofNat_add]
  simp only [elementAddress,Params.pointer]
  congr 2 <;> simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm]

#print axioms pointer_after_closed
#print axioms stride_bytes_closed
#print axioms row_product_closed
#print axioms column_bytes_closed
#print axioms input_a_pointer_closed
#print axioms input_b_pointer_closed
#print axioms output_pointer_closed

-- OutputAccess
theorem active_row_lt (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.gridRows*p.blockRows≤2^32) (hi : rowInactive p thread p.m=false) :
    row p thread<p.m.toNat := by
  have hword : (rowWord p thread).toNat=row p thread := row_word_no_wrap p thread hbound
  change decide (p.m.toNat≤(rowWord p thread).toNat)=false at hi
  have hn:=of_decide_eq_false hi
  omega

theorem active_col_lt (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.gridCols*p.blockCols≤2^32) (hi : colInactive p thread p.n=false) :
    col p thread<p.n.toNat := by
  have hword : (colWord p thread).toNat=col p thread := col_word_no_wrap p thread hbound
  change decide (p.n.toNat≤(colWord p thread).toNat)=false at hi
  have hn:=of_decide_eq_false hi
  omega

theorem matrix_cell_lt {rows cols r c : Nat} (hr : r<rows) (hc : c<cols) :
    r*cols+c<rows*cols := by
  calc
    r*cols+c<r*cols+cols := Nat.add_lt_add_left hc _
    _=(r+1)*cols := (Nat.succ_mul _ _).symm
    _≤rows*cols := Nat.mul_le_mul_right cols hr

theorem consistent_active_output_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.Valid p thread (e.execution.oracle thread)) (ha : d.ParameterOracle (e.execution.oracle thread))
    (history : List IterationData) (write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active history write) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
      (hi : row p thread*p.n.toNat+col p thread<p.elements .c),
      write=bufferAccess p .c ⟨row p thread*p.n.toNat+col p thread,hi⟩
        (historyAccumulator history) (pre.noWrap .c) := by
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    consistent_data_parameters p profile initial a b pre e consistent complete thread d ha
  have valid:=hd
  simp only [ThreadData.Valid,ho] at valid
  obtain ⟨hrow,hcol,hlen,hhistory,hwrite⟩:=valid
  rw [hm] at hrow
  rw [hn] at hcol
  have hr:=active_row_lt p thread pre.rowNoWrap hrow
  have hc:=active_col_lt p thread pre.colNoWrap hcol
  have hi : row p thread*p.n.toNat+col p thread<p.elements .c :=
    matrix_cell_lt hr hc
  refine ⟨hr,hc,hi,?_⟩
  have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (elementAddress p .c (row p thread*p.n.toNat+col p thread))
      ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩ 4=.ok write := by
    simpa only [RawParameters.finalAddress,RawParameters.stride,hpc,hn,
      output_pointer_closed p thread pre.rowNoWrap pre.colNoWrap] using hwrite
  exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial a b pre thread
    .c ⟨row p thread*p.n.toNat+col p thread,hi⟩ (historyAccumulator history)))

theorem buffer_access_physical (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (buffer : Buffer)
    (i : Fin (p.elements buffer)) (x : ℝ) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (bufferAccess p buffer i x (pre.noWrap buffer)).atPhysical (memory p).layout byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=realBytes .f32 x j := by
  obtain ⟨j,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have hr:=buffer_byte_resolves p initial a b pre buffer i x j
  exact ⟨j,Option.some.inj (hl.symm.trans hr),hv.symm⟩

theorem consistent_write_allocation (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=2 := by
  obtain ⟨thread,d,history,write,hd,ha,ho,hfinal,he,hwrite,hphysical⟩ :=
    complete_write_global_access p profile initial e complete rf co sc id byte value h
  obtain ⟨hr,hc,hi,hw⟩:=consistent_active_output_access p profile initial a b pre e consistent complete
    thread d hd ha history write ho
  rw [hw] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial a b pre .c
    ⟨row p thread*p.n.toNat+col p thread,hi⟩ (historyAccumulator history) byte value hphysical
  exact congrArg PhysicalByte.allocation hbyte

theorem consistent_input_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (alloc : Nat) (halloc : alloc≠2) (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨alloc,offset⟩ value := by
  intro h
  exact halloc (consistent_write_allocation p profile initial a b pre e consistent complete
    rf co sc id ⟨alloc,offset⟩ value h)

theorem consistent_input_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (alloc : Nat) (halloc : alloc≠2) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨alloc,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact consistent_input_unwritten p profile initial a b pre e consistent complete rf co sc alloc halloc offset w v hw
  · exact consistent_input_unwritten p profile initial a b pre e consistent complete rf co sc alloc halloc offset w v hw

#print axioms active_row_lt
#print axioms active_col_lt
#print axioms matrix_cell_lt
#print axioms consistent_active_output_access
#print axioms buffer_access_physical
#print axioms consistent_write_allocation
#print axioms consistent_input_unwritten
#print axioms consistent_input_untainted

-- MatrixInput
theorem consistent_read_initial_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (buffer : Buffer) (hbuffer : allocation buffer≠2) (i : Fin (p.elements buffer))
    (x : ℝ) (id point : Nat)
    (hid : e.events[id]?=some (inputEvent p thread point (bufferAccess p buffer i x (pre.noWrap buffer)))) :
    ∀ j : Fin 4,realBytes .f32 x j=initial ⟨allocation buffer,4*i.val+j.val⟩ := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  have hreads (j : Fin 4) : (w.graph e).toByteGraph.reads id
      ⟨allocation buffer,4*i.val+j.val⟩ (realBytes .f32 x j) := by
    let access:=bufferAccess p buffer i x (pre.noWrap buffer)
    refine ⟨inputOperation p thread access,?_,access,rfl,
      access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
      buffer_byte_resolves p initial a b pre buffer i x j⟩
    change e.events[id]?.bind Event.memory?=_
    rw [hid];rfl
  intro j
  have huntainted:=consistent_input_untainted p profile initial a b pre e consistent complete
    w.rf w.co w.sc (w.cause e) (allocation buffer) hbuffer (4*i.val+j.val) id
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨allocation buffer,4*i.val+j.val⟩ (realBytes .f32 x j)
    (hreads j) huntainted
    (fun write written=>consistent_input_unwritten p profile initial a b pre e consistent complete
      w.rf w.co w.sc (allocation buffer) hbuffer (4*i.val+j.val) write written)

theorem consistent_input_a_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (r : Fin p.m.toNat) (j : Fin p.k.toNat) (x : ℝ) (id point : Nat)
    (hi : r.val*p.k.toNat+j.val<p.elements .a)
    (hid : e.events[id]?=some (inputEvent p thread point
      (bufferAccess p .a ⟨r.val*p.k.toNat+j.val,hi⟩ x (pre.noWrap .a)))) :
    x=a r j := by
  have hbytes:=consistent_read_initial_bytes p profile initial a b pre e consistent complete thread
    .a (by decide) ⟨r.val*p.k.toNat+j.val,hi⟩ x id point hid
  apply represented_real_unique .f32 (realBytes .f32 x) x (a r j)
  · exact realBytes_represents _ _
  · intro byte
    have hbound : 4*(r.val*p.k.toNat+j.val)+byte.val<4*(p.m.toNat*p.k.toNat) := by
      have hb : byte.val<4 :=byte.isLt
      change r.val*p.k.toNat+j.val<p.m.toNat*p.k.toNat at hi
      omega
    exact (hbytes byte).trans ((pre.inputA ⟨_,hbound⟩).trans
      (matrix_byte_at_cell p.m.toNat p.k.toNat a r j byte hbound))

theorem consistent_input_b_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (j : Fin p.k.toNat) (c : Fin p.n.toNat) (x : ℝ) (id point : Nat)
    (hi : j.val*p.n.toNat+c.val<p.elements .b)
    (hid : e.events[id]?=some (inputEvent p thread point
      (bufferAccess p .b ⟨j.val*p.n.toNat+c.val,hi⟩ x (pre.noWrap .b)))) :
    x=b j c := by
  have hbytes:=consistent_read_initial_bytes p profile initial a b pre e consistent complete thread
    .b (by decide) ⟨j.val*p.n.toNat+c.val,hi⟩ x id point hid
  apply represented_real_unique .f32 (realBytes .f32 x) x (b j c)
  · exact realBytes_represents _ _
  · intro byte
    have hbound : 4*(j.val*p.n.toNat+c.val)+byte.val<4*(p.k.toNat*p.n.toNat) := by
      have hb : byte.val<4 :=byte.isLt
      change j.val*p.n.toNat+c.val<p.k.toNat*p.n.toNat at hi
      omega
    exact (hbytes byte).trans ((pre.inputB ⟨_,hbound⟩).trans
      (matrix_byte_at_cell p.k.toNat p.n.toNat b j c byte hbound))

theorem complete_history_event_in_observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.Valid p thread (e.execution.oracle thread)) (hfinal : e.execution.finalState thread=d.finalState p thread)
    (history : List IterationData) (write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active history write) (event : Event SymbolicByte)
    (hmem : event∈historyEvents p thread 28 history) :
    ∃ id : Nat,e.events[id]?=some event := by
  have ht : event∈e.execution.threadEvents thread := by
    change _∈(e.execution.finalState thread).events
    rw [hfinal,thread_data_events d p thread (e.execution.oracle thread) hd]
    simp only [ThreadData.events,ho,List.mem_append]
    exact Or.inr (Or.inl hmem)
  have he:=raw_event_in_observed p profile initial e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  exact List.mem_iff_getElem?.mp he

#print axioms consistent_read_initial_bytes
#print axioms consistent_input_a_value
#print axioms consistent_input_b_value
#print axioms complete_history_event_in_observed

-- HistoryProduct
theorem consistent_history_product (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (raw : RawParameters)
    (hpa : raw.aPtr=p.a) (hpb : raw.bPtr=p.b) (hn : raw.n=p.n) (hk : raw.k=p.k)
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
    (history : List IterationData)
    (valid : HistoryValid p thread (e.execution.oracle thread) (raw.entry p thread)
      raw.k (raw.a0 p thread) (raw.b0 p thread) raw.stride history)
    (hEvents : ∀ event∈historyEvents p thread 28 history,∃ id : Nat,e.events[id]?=some event) :
    historyAccumulator history=
      partialProduct p a b ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ history.length := by
  revert valid hEvents
  induction history with
  | nil=>
    intro valid hEvents
    simp [historyAccumulator,partial_product_zero]
  | cons data earlier ih=>
    intro valid hEvents
    obtain ⟨previousValid,hlt,hoa,hob,haccessA,haccessB⟩:=valid
    have hj : earlier.length<p.k.toNat := by simpa only [hk] using hlt
    have hia : row p thread*p.k.toNat+earlier.length<p.elements .a := matrix_cell_lt hr hj
    have hib : earlier.length*p.n.toNat+col p thread<p.elements .b := matrix_cell_lt hj hc
    have haActual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .a (row p thread*p.k.toNat+earlier.length))
        ⟨4,by decide,realBytes .f32 data.a⟩ 4=.ok data.readA := by
      simpa only [RawParameters.a0,hpa,hk,input_a_pointer_closed p thread pre.rowNoWrap] using haccessA
    have hbActual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .b (earlier.length*p.n.toNat+col p thread))
        ⟨4,by decide,realBytes .f32 data.b⟩ 4=.ok data.readB := by
      simpa only [RawParameters.b0,RawParameters.stride,hpb,hn,
        input_b_pointer_closed p thread pre.colNoWrap] using haccessB
    have haAccess : data.readA=bufferAccess p .a
        ⟨row p thread*p.k.toNat+earlier.length,hia⟩ data.a (pre.noWrap .a) :=
      Except.ok.inj (haActual.symm.trans (buffer_access_valid p initial a b pre thread
        .a ⟨row p thread*p.k.toNat+earlier.length,hia⟩ data.a))
    have hbAccess : data.readB=bufferAccess p .b
        ⟨earlier.length*p.n.toNat+col p thread,hib⟩ data.b (pre.noWrap .b) :=
      Except.ok.inj (hbActual.symm.trans (buffer_access_valid p initial a b pre thread
        .b ⟨earlier.length*p.n.toNat+col p thread,hib⟩ data.b))
    obtain ⟨ida,haEvent⟩:=hEvents (inputEvent p thread (28+9*earlier.length+2) data.readA)
      (by simp [historyEvents])
    obtain ⟨idb,hbEvent⟩:=hEvents (inputEvent p thread (28+9*earlier.length+3) data.readB)
      (by simp [historyEvents])
    rw [haAccess] at haEvent
    rw [hbAccess] at hbEvent
    have haValue:=consistent_input_a_value p profile initial a b pre e consistent complete thread
      ⟨row p thread,hr⟩ ⟨earlier.length,hj⟩ data.a ida (28+9*earlier.length+2) hia haEvent
    have hbValue:=consistent_input_b_value p profile initial a b pre e consistent complete thread
      ⟨earlier.length,hj⟩ ⟨col p thread,hc⟩ data.b idb (28+9*earlier.length+3) hib hbEvent
    have previousEvents : ∀ event∈historyEvents p thread 28 earlier,∃ id : Nat,e.events[id]?=some event := by
      intro event hmem
      apply hEvents event
      exact List.mem_append_left _ hmem
    rw [historyAccumulator,haValue,hbValue,ih previousValid previousEvents]
    exact (partial_product_step p a b ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ earlier.length hj).symm

theorem consistent_active_product (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.Valid p thread (e.execution.oracle thread)) (ha : d.ParameterOracle (e.execution.oracle thread))
    (hfinal : e.execution.finalState thread=d.finalState p thread)
    (history : List IterationData) (write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active history write) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat),
      historyAccumulator history=product p a b ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ := by
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    consistent_data_parameters p profile initial a b pre e consistent complete thread d ha
  obtain ⟨hr,hc,hi,hwrite⟩:=
    consistent_active_output_access p profile initial a b pre e consistent complete thread d hd ha history write ho
  have valid:=hd
  simp only [ThreadData.Valid,ho] at valid
  obtain ⟨hrow,hcol,hlen,hhistory,haccess⟩:=valid
  have hresult:=consistent_history_product p profile initial a b pre e consistent complete thread d.parameters
    hpa hpb hn hk hr hc history hhistory
    (fun event hmem=>complete_history_event_in_observed p profile initial e thread d hd hfinal history write ho event hmem)
  rw [hlen,hk,partial_product_final] at hresult
  exact ⟨hr,hc,hresult⟩

#print axioms consistent_history_product
#print axioms consistent_active_product

-- OutputUniqueness
def outputCell (p : Params) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) : Fin (p.elements .c) :=
  ⟨row p thread*p.n.toNat+col p thread,matrix_cell_lt hr hc⟩

noncomputable def outputProduct (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) : ℝ :=
  product p a b ⟨row p thread,hr⟩ ⟨col p thread,hc⟩

theorem consistent_thread_active_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) :
    ∃ (d : ThreadData) (history : List IterationData) (write : MemoryAccess SymbolicByte),
      d.Valid p thread (e.execution.oracle thread) ∧ d.ParameterOracle (e.execution.oracle thread) ∧
      e.execution.finalState thread=d.finalState p thread ∧ d.outcome=.active history write := by
  obtain ⟨d,ha,hd,hsteps,hfinal⟩:=complete_run_normal_form p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    consistent_data_parameters p profile initial a b pre e consistent complete thread d ha
  cases ho : d.outcome with
  | rowOut=>
    have valid:=hd
    simp only [ThreadData.Valid,ho,hm] at valid
    change decide (p.m.toNat≤(rowWord p thread).toNat)=true at valid
    have hle:=of_decide_eq_true valid
    have hword : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread pre.rowNoWrap
    omega
  | colOut=>
    have valid:=hd
    simp only [ThreadData.Valid,ho,hm,hn] at valid
    have hcol:=valid.2
    change decide (p.n.toNat≤(colWord p thread).toNat)=true at hcol
    have hle:=of_decide_eq_true hcol
    have hword : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread pre.colNoWrap
    omega
  | active history write=>exact ⟨d,history,write,hd,ha,hfinal,ho⟩

theorem consistent_output_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) :
    ∃ id : Nat,(e.toGraph rf co sc).event? id=some (outputEvent p thread (34+9*p.k.toNat)
      (bufferAccess p .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) (pre.noWrap .c))) ∧
      ∀ j : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨2,4*(outputCell p thread hr hc).val+j.val⟩
        (realBytes .f32 (outputProduct p a b thread hr hc) j) := by
  obtain ⟨d,history,write,hd,ha,hfinal,ho⟩ :=
    consistent_thread_active_data p profile initial a b pre e consistent complete thread hr hc
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    consistent_data_parameters p profile initial a b pre e consistent complete thread d ha
  obtain ⟨hr2,hc2,hi,hwrite⟩:=consistent_active_output_access p profile initial a b pre e consistent complete
    thread d hd ha history write ho
  obtain ⟨hr3,hc3,hproduct⟩:=consistent_active_product p profile initial a b pre e consistent complete
    thread d hd ha hfinal history write ho
  have hcanonical : write=bufferAccess p .c (outputCell p thread hr hc)
      (outputProduct p a b thread hr hc) (pre.noWrap .c) := by
    simpa only [hproduct,outputCell,outputProduct] using hwrite
  have ht : outputEvent p thread (34+9*d.parameters.k.toNat) write ∈ e.execution.threadEvents thread := by
    change _ ∈ (e.execution.finalState thread).events
    rw [hfinal,thread_data_events d p thread (e.execution.oracle thread) hd]
    simp [ThreadData.events,ho]
  rw [hcanonical,hk] at ht
  have he:=raw_event_in_observed p profile initial e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro j
  let access:=bufferAccess p .c (outputCell p thread hr hc)
    (outputProduct p a b thread hr hc) (pre.noWrap .c)
  refine ⟨outputOperation p thread access,?_,access,rfl,
    access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
    buffer_byte_resolves p initial a b pre .c (outputCell p thread hr hc)
      (outputProduct p a b thread hr hc) j⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid];rfl

theorem output_cell_injective (p : Params) (first second : ThreadCoord (geometry p))
    (hf : col p first<p.n.toNat) (hs : col p second<p.n.toNat)
    (heq : row p first*p.n.toNat+col p first=row p second*p.n.toNat+col p second) :
    first=second := by
  have hn : 0<p.n.toNat:=Nat.zero_lt_of_lt hf
  have hrow : row p first=row p second := by
    have hh:=congrArg (fun n=>n/p.n.toNat) heq
    have left : (row p first*p.n.toNat+col p first)/p.n.toNat=row p first := by
      simpa [Nat.mul_comm p.n.toNat (row p first),Nat.div_eq_of_lt hf] using
        Nat.mul_add_div hn (row p first) (col p first)
    have right : (row p second*p.n.toNat+col p second)/p.n.toNat=row p second := by
      simpa [Nat.mul_comm p.n.toNat (row p second),Nat.div_eq_of_lt hs] using
        Nat.mul_add_div hn (row p second) (col p second)
    simpa only [left,right] using hh
  have hcol : col p first=col p second := by rw [hrow] at heq;omega
  exact coordinates_injective p (Prod.ext hrow hcol)

theorem consistent_output_write_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
    (j : Fin 4) (id : Nat)
    (hid : (w.graph e).event? id=some (outputEvent p thread (34+9*p.k.toNat)
      (bufferAccess p .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) (pre.noWrap .c))))
    (other : Nat) (value : SymbolicByte)
    (hwrite : (w.graph e).toByteGraph.writes other ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ value) :
    other=id ∧ value=realBytes .f32 (outputProduct p a b thread hr hc) j := by
  obtain ⟨actual,d,history,write,hd,ha,ho,hfinal,hevent,haccess,hphysical⟩ :=
    complete_write_global_access p profile initial e complete w.rf w.co w.sc
      other ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ value hwrite
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    consistent_data_parameters p profile initial a b pre e consistent complete actual d ha
  obtain ⟨hrow,hcol,hi,houtput⟩:=consistent_active_output_access p profile initial a b pre e consistent complete
    actual d hd ha history write ho
  obtain ⟨hrow2,hcol2,hproduct⟩:=consistent_active_product p profile initial a b pre e consistent complete
    actual d hd ha hfinal history write ho
  rw [houtput] at hphysical
  obtain ⟨k,hbyte,hvalue⟩:=buffer_access_physical p initial a b pre .c
    ⟨row p actual*p.n.toNat+col p actual,hi⟩ (historyAccumulator history)
    ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ value hphysical
  have hoff:=congrArg PhysicalByte.offset hbyte
  have hactual : actual=thread := by
    apply output_cell_injective p actual thread hcol hc
    have hj:=j.isLt
    have hk:=k.isLt
    change 4*(row p thread*p.n.toNat+col p thread)+j.val=
      4*(row p actual*p.n.toNat+col p actual)+k.val at hoff
    omega
  subst actual
  have hkj : k=j := by
    apply Fin.ext
    change 4*(row p thread*p.n.toNat+col p thread)+j.val=
      4*(row p thread*p.n.toNat+col p thread)+k.val at hoff
    omega
  subst k
  constructor
  · apply hw.programPoints other id ⟨(geometry p).threadId thread,34+9*p.k.toNat,0,0⟩
    · change (w.graph e).programPoint other=_
      simp [ConsistencyWitness.graph,ExecutionGraph.programPoint,hevent,hk,outputEvent,
        Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hid,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · simpa only [hproduct,outputProduct] using hvalue

#print axioms consistent_thread_active_data
#print axioms consistent_output_event
#print axioms output_cell_injective
#print axioms consistent_output_write_unique

-- OutputObserver
theorem output_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) (j : Fin 4) :
    ∃ site ∈ e.domain.sites,site.physical=⟨2,4*(outputCell p thread hr hc).val+j.val⟩ ∧
      ∃ id,(e.toGraph rf co sc).event? id=some
        (observerEvent (geometry p).launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id ⟨2,4*(outputCell p thread hr hc).val+j.val⟩
        (e.observed ⟨2,4*(outputCell p thread hr hc).val+j.val⟩) := by
  have hcell : (outputCell p thread hr hc).val<p.elements .c := (outputCell p thread hr hc).isLt
  have hlayout:=pre_buffer_layout p initial a b pre .c (4*(outputCell p thread hr hc).val+j.val)
    (by have hj:=j.isLt;omega)
  have hcover:=e.domain.covers p.launch.device
    (BitVec.ofNat 64 (p.c.toNat+(4*(outputCell p thread hr hc).val+j.val))) ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ hlayout
  obtain ⟨site,hs,hphysical⟩:=List.mem_map.mp hcover
  have hmem : observerEvent (geometry p).launch site (e.observed site.physical) ∈ e.observerEvents :=
    List.mem_map.mpr ⟨site,hs,rfl⟩
  have hglobal : observerEvent (geometry p).launch site (e.observed site.physical) ∈ e.events :=
    List.mem_append_right _ hmem
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hglobal
  refine ⟨site,hs,hphysical,id,hid,?_⟩
  obtain ⟨op,access,hm,hreadSlot,hphysicalRead⟩:=e.observer_reads_site site hs
  refine ⟨op,?_,access,hreadSlot,?_⟩
  · change e.events[id]?.bind Event.memory?=some op
    rw [hid];exact hm
  · change access.atPhysical (memory p).layout ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ (e.observed ⟨2,4*(outputCell p thread hr hc).val+j.val⟩)
    change access.atPhysical (memory p).layout site.physical (e.observed site.physical) at hphysicalRead
    simpa only [hphysical] using hphysicalRead

theorem consistent_output_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) (j : Fin 4) :
    e.observe ⟨2,4*(outputCell p thread hr hc).val+j.val⟩=
      realBytes .f32 (outputProduct p a b thread hr hc) j := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  let byte : PhysicalByte:=⟨2,4*(outputCell p thread hr hc).val+j.val⟩
  let value:=realBytes .f32 (outputProduct p a b thread hr hc) j
  obtain ⟨write,hwriteEvent,hwriteBytes⟩ :=
    consistent_output_event p profile initial a b pre e consistent complete w.rf w.co w.sc thread hr hc
  have hwrite : (w.graph e).toByteGraph.writes write byte value:=hwriteBytes j
  have hunique:=consistent_output_write_unique p profile initial a b pre e consistent complete
    w hw thread hr hc j write hwriteEvent
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩ :=
    output_observer_read p profile initial a b pre e w.rf w.co w.sc thread hr hc j
  have hfree:=observer_operation_no_race p profile initial e complete w.rf w.co w.sc
    w.barriers w.mbarriers read site hs hreadEvent
  have huntainted : ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte := by
    rintro (⟨other,written,_,hrace,_⟩ | ⟨other,last,written,lastValue,ho,hl,hrace,_⟩)
    · exact (hfree other).1 hrace
    · have heq : other=last :=
        (hunique other written ho).1.trans (hunique last lastValue hl).1.symm
      obtain ⟨_,hconflict,_,_,_⟩:=hrace
      exact hconflict.1 heq
  have hvis : (w.cause e) byte write read := by
    have hws : (w.graph e).toByteGraph.writes write site.physical value := by
      simpa only [hphysical] using hwrite
    have hv:=write_cause_to_observer p profile initial e complete w.rf w.co w.sc
      w.barriers w.mbarriers read write site hs hreadEvent value hws
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers
      ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ write read
    simpa only [hphysical] using hv
  have hlatest : ∀ source,(w.graph e).toByteGraph.sourceExists byte source →
      source=.event write ∨ (w.graph e).toByteGraph.co byte source (.event write) := by
    intro source hsource
    cases source with
    | initial=>exact Or.inr (laws.coherenceStructure.2.2.2 byte write value hwrite)
    | event other=>
      obtain ⟨written,hwritten⟩:=hsource
      exact Or.inl (congrArg WriteSource.event (hunique other written hwritten).1)
  have hv:=ByteGraph.observer_value_of_latest (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values laws.writeBeforeRead read write byte (e.observed byte) value
    hread huntainted hwrite (fun written h=>(hunique write written h).2) hvis hlatest
  have hcell : (outputCell p thread hr hc).val<p.elements .c := (outputCell p thread hr hc).isLt
  have hlayout:=pre_buffer_layout p initial a b pre .c (4*(outputCell p thread hr hc).val+j.val)
    (by have hj:=j.isLt;omega)
  exact (e.observe_allocated p.launch.device
    (BitVec.ofNat 64 (p.c.toNat+(4*(outputCell p thread hr hc).val+j.val))) byte hlayout).trans hv


#print axioms output_observer_read
#print axioms consistent_output_bytes

-- Universal
theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) : Post p a b e.observe := by
  intro i
  let cell:=i.val/4
  have hcell : cell<p.m.toNat*p.n.toNat := by have hi:=i.isLt;dsimp [cell];omega
  have hn : 0<p.n.toNat := by
    by_contra hz
    have hz : p.n.toNat=0 := by omega
    simp [hz] at hcell
  let r : Fin p.m.toNat:=⟨cell/p.n.toNat,(Nat.div_lt_iff_lt_mul hn).mpr hcell⟩
  let c : Fin p.n.toNat:=⟨cell%p.n.toNat,Nat.mod_lt _ hn⟩
  let j : Fin 4:=⟨i.val%4,by omega⟩
  have hrp : 0<p.blockRows:=pre.geometry.2.2.2.2.1
  have hcp : 0<p.blockCols:=pre.geometry.2.2.2.1
  let thread:=outputThread p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hrow : row p thread=r.val:=output_thread_row p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hcol : col p thread=c.val:=output_thread_col p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hr : row p thread<p.m.toNat:=by rw [hrow];exact r.isLt
  have hc : col p thread<p.n.toNat:=by rw [hcol];exact c.isLt
  have hindex : (outputCell p thread hr hc).val=cell := by
    change row p thread*p.n.toNat+col p thread=cell
    rw [hrow,hcol]
    dsimp [r,c]
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div cell p.n.toNat
  have hbyte : 4*cell+j.val=i.val := by dsimp [cell,j];omega
  have hvalue:=consistent_output_bytes p profile initial a b pre e consistent complete thread hr hc j
  have hrfin : (⟨row p thread,hr⟩ : Fin p.m.toNat)=r := Fin.ext hrow
  have hcfin : (⟨col p thread,hc⟩ : Fin p.n.toNat)=c := Fin.ext hcol
  change e.observe ⟨2,i.val⟩=realBytes .f32 (product p a b r c) j
  simpa only [hindex,hbyte,outputProduct,hrfin,hcfin] using hvalue

#print axioms universal_correctness

end ScalarMatmul
