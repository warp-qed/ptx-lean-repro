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

end ScalarMatmul
