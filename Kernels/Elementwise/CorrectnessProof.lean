import Kernels.Elementwise.Proof
namespace Elementwise
open PTX.Model
inductive ThreadOutcome where
  | inactive
  | active (input : ℝ) (read write : MemoryAccess SymbolicByte)
structure ThreadData where
  answers : ∀ slot,ParameterAnswer slot
  xptr : BitVec 64
  yptr : BitVec 64
  n : BitVec 32
  alpha : ℝ
  beta : ℝ
  outcome : ThreadOutcome

def ThreadData.state (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) : MachineState :=
  parameterPrefix p thread d.answers 5
def ThreadData.valid (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) : Prop :=
  (d.answers 0).value=.bits 64 d.xptr ∧ (d.answers 1).value=.bits 64 d.yptr ∧
  (d.answers 2).value=.bits 32 d.n ∧ (d.answers 3).value=.real .f32 d.alpha ∧
  (d.answers 4).value=.real .f32 d.beta ∧
  match d.outcome with
  | .inactive=>inactive p thread d.n=true
  | .active x read write=>
    inactive p thread d.n=false ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (d.xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
      ⟨4,by decide,realBytes .f32 x⟩ 4=.ok read ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (d.yptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
      ⟨4,by decide,realBytes .f32 (d.alpha*x+d.beta)⟩ 4=.ok write
def ThreadData.oracleAnswers (d : ThreadData) (O : Oracle) : Prop :=
  (∀ slot,O slot.val=.scalar (d.answers slot).value) ∧
  match d.outcome with | .inactive=>True | .active x _ _=>O 5=.scalar (.real .f32 x)
def ThreadData.exitInstruction (d : ThreadData) : Nat :=
  match d.outcome with | .inactive=>12 | .active _ _ _=>18
def ThreadData.final (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) : MachineState :=
  match d.outcome with
  | .inactive=>exitResult p thread (afterGuard p thread (d.state p thread) d.n)
  | .active x read write=>exitResult p thread (outputResult p thread
      (afterOutputPointer p thread (d.state p thread) d.n d.xptr d.yptr d.alpha x d.beta read) write)

theorem complete_thread_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ d : ThreadData,d.valid p thread ∧ d.oracleAnswers O ∧
      runState p profile thread O steps=d.final p thread := by
  obtain ⟨answers,ho,hprefix⟩ := complete_parameter_normal_form p profile thread O steps hexit
  obtain ⟨xptr,yptr,n,alpha,beta,hx,hy,hn,ha,hb,hfinal⟩ :=
    complete_run_normal_form p profile thread O steps hexit
  have h0 : (answers 0).value=.bits 64 xptr:=OracleValue.scalar.inj ((ho 0).symm.trans hx)
  have h1 : (answers 1).value=.bits 64 yptr:=OracleValue.scalar.inj ((ho 1).symm.trans hy)
  have h2 : (answers 2).value=.bits 32 n:=OracleValue.scalar.inj ((ho 2).symm.trans hn)
  have h3 : (answers 3).value=.real .f32 alpha:=OracleValue.scalar.inj ((ho 3).symm.trans ha)
  have h4 : (answers 4).value=.real .f32 beta:=OracleValue.scalar.inj ((ho 4).symm.trans hb)
  rcases hfinal with ⟨hi,hs,hfinal⟩ | ⟨hi,x,read,write,hinput,hread,hwrite,hs,hfinal⟩
  · let d : ThreadData:=⟨answers,xptr,yptr,n,alpha,beta,.inactive⟩
    refine ⟨d,⟨h0,h1,h2,h3,h4,hi⟩,⟨ho,trivial⟩,?_⟩
    simpa only [d,ThreadData.final,ThreadData.state,hprefix 5 (by omega)] using hfinal
  · let d : ThreadData:=⟨answers,xptr,yptr,n,alpha,beta,.active x read write⟩
    refine ⟨d,⟨h0,h1,h2,h3,h4,hi,hread,hwrite⟩,⟨ho,hinput⟩,?_⟩
    simpa only [d,ThreadData.final,ThreadData.state,hprefix 5 (by omega)] using hfinal

def inputOperation (p : Params) (thread : ThreadCoord (geometry p))
    (read : MemoryAccess SymbolicByte) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some read,none⟩
def outputOperation (p : Params) (thread : ThreadCoord (geometry p))
    (write : MemoryAccess SymbolicByte) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩
def inputEvent (p : Params) (thread : ThreadCoord (geometry p))
    (read : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,14,0,0⟩,.memory (inputOperation p thread read)⟩
def outputEvent (p : Params) (thread : ThreadCoord (geometry p))
    (write : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,17,0,0⟩,.memory (outputOperation p thread write)⟩
def exitEvent (p : Params) (thread : ThreadCoord (geometry p)) (instruction : Nat) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,.threadExit⟩
def ThreadData.events (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) :
    List (Event SymbolicByte) :=
  [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++
  (List.finRange 5).map (fun slot=>parameterEvent p thread slot (d.answers slot).encoded (d.answers slot).size)++
  (match d.outcome with | .inactive=>[] | .active _ read write=>[inputEvent p thread read,outputEvent p thread write])++
  [exitEvent p thread d.exitInstruction]

theorem parameter_prefix_events (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) :
    (parameterPrefix p thread answers 5).events=
      [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++
      (List.finRange 5).map (fun slot=>parameterEvent p thread slot (answers slot).encoded (answers slot).size) := by
  simp [parameterPrefix,parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    MachineState.initial,parameterEvent,List.finRange]

theorem final_events (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.valid p thread) : (d.final p thread).events=d.events p thread := by
  have hf := parameter_prefix_frame p thread d.answers 5 (by omega)
  have hpc:=hf.1
  have hs:=hf.2.1
  have hquery:=hf.2.2.1
  have hinstruction:=hf.2.2.2
  have hpar:=parameter_prefix_events p thread d.answers
  rcases hd with ⟨h0,h1,h2,h3,h4,hout⟩
  cases ho : d.outcome with
  | inactive=>
    rw [ho] at hout
    simp [ThreadData.final,ThreadData.events,ThreadData.exitInstruction,ho,ThreadData.state,
      exitResult,afterGuard,hout,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.advance,MachineState.write,MachineState.emitMemory,hinstruction,hpar,exitEvent]
  | active x read write=>
    rw [ho] at hout
    simp [ThreadData.final,ThreadData.events,ThreadData.exitInstruction,ho,ThreadData.state,
      exitResult,outputResult,afterOutputPointer,afterFma,inputResult,afterInputPointer,afterOffset,
      afterGuard,hout.1,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.advance,MachineState.write,MachineState.emitMemory,hinstruction,hpar,
      exitEvent,inputEvent,outputEvent,inputOperation,outputOperation,List.append_assoc]
#print axioms complete_thread_data
#print axioms parameter_prefix_events
#print axioms final_events

def parameterOperation (p : Params) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (answer : ParameterAnswer slot) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
    some (parameterAccess p slot answer.encoded answer.size),none⟩

theorem complete_event_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) (answer : ParameterAnswer slot),
      op=parameterOperation p thread slot answer) ∨
    (∃ (thread : ThreadCoord (geometry p)) (d : ThreadData),d.valid p thread ∧
      d.oracleAnswers (e.execution.oracle thread) ∧ e.execution.finalState thread=d.final p thread ∧
      ∃ (x : ℝ) (read write : MemoryAccess SymbolicByte),d.outcome=.active x read write ∧
        ((op=inputOperation p thread read ∧ (e.toGraph rf co sc).event? id=some (inputEvent p thread read)) ∨
         (op=outputOperation p thread write ∧ (e.toGraph rf co sc).event? id=some (outputEvent p thread write)))) ∨
    (∃ site ∈ e.domain.sites,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (e.toGraph rf co sc).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) := by
  cases he : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    have hmem : event ∈ e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hmem
    rcases hmem with ((hstart | hraw) | hend) | hobs
    · subst event;cases hm
    · obtain ⟨thread,ht⟩:=(e.execution.event_mem event).mp hraw
      obtain ⟨d,hd,ha,hfinal⟩:=complete_thread_data p profile thread
        (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
      have hf : e.execution.finalState thread=d.final p thread := hfinal
      change event ∈ (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events at ht
      rw [hfinal,final_events p thread d hd] at ht
      simp only [ThreadData.events,List.mem_append,List.mem_singleton] at ht
      rcases ht with ((hstart | hparam)|hactive)|hexit
      · subst event;cases hm
      · obtain ⟨slot,hs,heq⟩:=List.mem_map.mp hparam
        subst event
        exact Or.inl ⟨thread,slot,d.answers slot,(Option.some.inj hm).symm⟩
      · cases ho : d.outcome with
        | inactive=>simp [ho] at hactive
        | active x read write=>
          simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hactive
          rcases hactive with hread | hwrite
          · subst event
            exact Or.inr (Or.inl ⟨thread,d,hd,ha,hf,x,read,write,ho,
              Or.inl ⟨(Option.some.inj hm).symm,rfl⟩⟩)
          · subst event
            exact Or.inr (Or.inl ⟨thread,d,hd,ha,hf,x,read,write,ho,
              Or.inr ⟨(Option.some.inj hm).symm,rfl⟩⟩)
      · subst event;cases hm
    · subst event;cases hm
    · obtain ⟨site,hs,heq⟩:=List.mem_map.mp hobs
      subst event
      exact Or.inr (Or.inr ⟨site,hs,(Option.some.inj hm).symm,rfl⟩)

theorem global_byte_not_parameter (p : Params) (address : ByteAddress) (byte : PhysicalByte)
    (hspace : address.space=.global p.launch.device)
    (h : (memory p).layout address=some byte) : byte.allocation≠2 := by
  simp only [memory,hspace] at h
  split at h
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

theorem complete_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (d : ThreadData) (x : ℝ)
      (read write : MemoryAccess SymbolicByte),d.valid p thread ∧ d.oracleAnswers (e.execution.oracle thread) ∧ d.outcome=.active x read write ∧
      e.execution.finalState thread=d.final p thread ∧
      (e.toGraph rf co sc).event? id=some (outputEvent p thread write) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (d.yptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        ⟨4,by decide,realBytes .f32 (d.alpha*x+d.beta)⟩ 4=.ok write ∧
      write.atPhysical (memory p).layout byte value := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at hphysical
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op hm with
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,d,hd,ha,hfinal,x,read,write,ho,hkind⟩ | ⟨site,hs,rfl,he⟩
  · cases hw
  · rcases hkind with ⟨rfl,he⟩ | ⟨rfl,he⟩
    · cases hw
    · have heq : access=write := (Option.some.inj hw).symm
      subst access
      have hv:=hd.2.2.2.2.2
      rw [ho] at hv
      exact ⟨thread,d,x,read,write,hd,ha,ho,hfinal,he,hv.2.2,hphysical⟩
  · cases hw

theorem complete_parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨2,offset⟩ value := by
  intro hw
  obtain ⟨thread,d,x,read,write,hd,ha,ho,hfinal,he,hwrite,hphysical⟩ :=
    complete_write_global_access p profile initial e complete rf co sc id ⟨2,offset⟩ value hw
  have hshape:=actual_global4_shape p thread _ (d.alpha*x+d.beta) write hwrite
  obtain ⟨address,hvalue,hlayout⟩:=hphysical
  have hc : write.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have hs : address.space=.global p.launch.device := hc.1.trans hshape.1
  exact global_byte_not_parameter p address ⟨2,offset⟩ hs hlayout rfl

theorem complete_parameter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨2,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact complete_parameter_unwritten p profile initial e complete rf co sc offset w v hw
  · exact complete_parameter_unwritten p profile initial e complete rf co sc offset w v hw

#print axioms complete_event_memory_cases
#print axioms complete_write_global_access
#print axioms complete_parameter_unwritten
#print axioms complete_parameter_untainted


theorem raw_event_in_observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (event : Event SymbolicByte)
    (h : event ∈ e.execution.events) : event ∈ e.events := by
  simp only [ObservedExecution.events]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem complete_exit_event_for_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (hd : d.valid p thread)
    (hfinal : e.execution.finalState thread=d.final p thread) :
    ∃ id,(e.toGraph rf co sc).event? id=some (exitEvent p thread d.exitInstruction) := by
  have ht : exitEvent p thread d.exitInstruction ∈ e.execution.threadEvents thread := by
    change _ ∈ (e.execution.finalState thread).events
    rw [hfinal,final_events p thread d hd]
    simp [ThreadData.events]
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
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,d,hd,ha,hfinal,x,read,write,ho,hkind⟩ | ⟨site,hs,rfl,he⟩
  · rfl
  · rcases hkind with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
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
  obtain ⟨thread,d,x,input,output,hd,ha,ho,hfinal,hout,haccess,hphysical⟩ :=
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
    refine ⟨⟨(geometry p).threadId thread,17,0,0⟩,
      ⟨(geometry p).threadId thread,d.exitInstruction,0,0⟩,?_,?_,rfl,Or.inl ?_⟩
    · simp [g,ExecutionGraph.programPoint,hout,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [g,ExecutionGraph.programPoint,hexit,exitEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ThreadData.exitInstruction,ho]
  have hdone : g.completionSW exit finish :=
    Or.inl ⟨_,_,⟨(geometry p).threadId thread,d.exitInstruction,0,0⟩,(geometry p).launch,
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
    byte.allocation=2 := by
  obtain ⟨i,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have hr:=parameter_byte_resolves p slot answer.encoded answer.size i
  exact congrArg PhysicalByte.allocation (Option.some.inj (hl.symm.trans hr))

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
    change allocation=2 at hb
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
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,d,hd,ha,hf,x,read,write,ho,hkind⟩ | ⟨site,hs,rfl,he⟩
  · exact Or.inl (parameter_operation_no_race p profile initial e complete rf co sc barriers mbarriers
      id thread slot answer hm)
  · right
    have hvalid:=hd.2.2.2.2.2
    rw [ho] at hvalid
    rcases hkind with ⟨rfl,he⟩ | ⟨rfl,he⟩
    · have hshape:=actual_global4_shape p thread _ x read hvalid.2.1
      constructor
      · simp [inputOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · have heq : access=read := (Option.some.inj hr).symm
          subst access;exact hshape.2
        · cases hw
    · have hshape:=actual_global4_shape p thread _ (d.alpha*x+d.beta) write hvalid.2.2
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


theorem consistent_parameter_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      e.execution.oracle thread slot.val=.scalar value ∧
      (slotType slot).accepts value ∧ encodeMemoryValue (slotType slot) value=some encoded ∧
      ∀ i : Fin encoded.size,encoded.bytes i=initial ⟨2,slotOffset slot+i.val⟩ := by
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
    laws.sources laws.values id ⟨2,slotOffset slot+i.val⟩ (encoded.bytes i) (hreads i) huntainted
    (fun write written=>complete_parameter_unwritten p profile initial e complete w.rf w.co w.sc
      (slotOffset slot+i.val) write written)

theorem pre_parameter_x (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (i : Fin 8) :
    initial ⟨2,i.val⟩=integerBytes 8 p.x i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨i.val,by omega⟩
  simpa [parameterByte,hi] using h

theorem pre_parameter_y (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (i : Fin 8) :
    initial ⟨2,8+i.val⟩=integerBytes 8 p.y i := by
  have hi:=i.isLt
  have h8 : ¬8+i.val<8:=by omega
  have h16 : 8+i.val<16:=by omega
  have h:=pre.parameterBytes ⟨8+i.val,by omega⟩
  simpa [parameterByte,h8,h16] using h

theorem pre_parameter_n (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (i : Fin 4) :
    initial ⟨2,16+i.val⟩=integerBytes 4 p.n i := by
  have hi:=i.isLt
  have h8 : ¬16+i.val<8:=by omega
  have h16 : ¬16+i.val<16:=by omega
  have h20 : 16+i.val<20:=by omega
  have h:=pre.parameterBytes ⟨16+i.val,by omega⟩
  simpa [parameterByte,h8,h16,h20] using h

theorem pre_parameter_alpha (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (i : Fin 4) :
    initial ⟨2,20+i.val⟩=realBytes .f32 alpha i := by
  have hi:=i.isLt
  have h8 : ¬20+i.val<8:=by omega
  have h16 : ¬20+i.val<16:=by omega
  have h20 : ¬20+i.val<20:=by omega
  have h24 : 20+i.val<24:=by omega
  have h:=pre.parameterBytes ⟨20+i.val,by omega⟩
  have heq : initial ⟨2,20+i.val⟩=realBytes .f32 alpha ⟨i.val,by change i.val<4;exact i.isLt⟩ := by
    simpa [parameterByte,h8,h16,h20,h24] using h
  exact heq.trans (congrArg (realBytes .f32 alpha) (Fin.ext rfl))

theorem pre_parameter_beta (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (i : Fin 4) :
    initial ⟨2,24+i.val⟩=realBytes .f32 beta i := by
  have hi:=i.isLt
  have h8 : ¬24+i.val<8:=by omega
  have h16 : ¬24+i.val<16:=by omega
  have h20 : ¬24+i.val<20:=by omega
  have h24 : ¬24+i.val<24:=by omega
  have h:=pre.parameterBytes ⟨24+i.val,by omega⟩
  have heq : initial ⟨2,24+i.val⟩=realBytes .f32 beta ⟨i.val,by change i.val<4;exact i.isLt⟩ := by
    simpa [parameterByte,h8,h16,h20,h24] using h
  exact heq.trans (congrArg (realBytes .f32 beta) (Fin.ext rfl))

theorem consistent_parameter_x (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 0=.scalar (.bits 64 p.x) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 0
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.x := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨2,i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_x p initial xs alpha beta pre i)
  simpa [hvalue] using ho

theorem consistent_parameter_y (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 1=.scalar (.bits 64 p.y) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 1
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.y := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨2,8+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_y p initial xs alpha beta pre i)
  simpa [hvalue] using ho

theorem consistent_parameter_n (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 2=.scalar (.bits 32 p.n) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 2
  obtain ⟨bits,rfl⟩:=unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.n := by
    apply integerBytes_injective 4
    intro i
    have h : integerBytes 4 bits i=initial ⟨2,16+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_n p initial xs alpha beta pre i)
  simpa [hvalue] using ho

theorem consistent_parameter_alpha (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 3=.scalar (.real .f32 alpha) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 3
  obtain ⟨x,rfl⟩:=real32_shape value ht
  change some (⟨4,by decide,realBytes .f32 x⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : x=alpha := by
    apply represented_real_unique .f32 (realBytes .f32 x) x alpha
    · exact realBytes_represents _ _
    · intro i
      have h : realBytes .f32 x i=initial ⟨2,20+i.val⟩ := by simpa [slotOffset] using hbytes i
      exact h.trans (pre_parameter_alpha p initial xs alpha beta pre i)
  simpa [hvalue] using ho

theorem consistent_parameter_beta (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 4=.scalar (.real .f32 beta) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 4
  obtain ⟨x,rfl⟩:=real32_shape value ht
  change some (⟨4,by decide,realBytes .f32 x⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : x=beta := by
    apply represented_real_unique .f32 (realBytes .f32 x) x beta
    · exact realBytes_represents _ _
    · intro i
      have h : realBytes .f32 x i=initial ⟨2,24+i.val⟩ := by simpa [slotOffset] using hbytes i
      exact h.trans (pre_parameter_beta p initial xs alpha beta pre i)
  simpa [hvalue] using ho
#print axioms consistent_parameter_bytes
#print axioms consistent_parameter_x
#print axioms consistent_parameter_y
#print axioms consistent_parameter_n
#print axioms consistent_parameter_alpha
#print axioms consistent_parameter_beta


theorem scalar_bits_injective (width : Nat) : Function.Injective (Scalar.bits width) := by
  intro a b h
  cases h
  rfl
theorem scalar_real_injective (format : FloatFormat) : Function.Injective (Scalar.real format) := by
  intro a b h
  cases h
  rfl

theorem consistent_data_parameters (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (d : ThreadData) (hd : d.valid p thread) (ha : d.oracleAnswers (e.execution.oracle thread)) :
    d.xptr=p.x ∧ d.yptr=p.y ∧ d.n=p.n ∧ d.alpha=alpha ∧ d.beta=beta := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply scalar_bits_injective 64
    apply OracleValue.scalar.inj
    exact ((ha.1 0).trans (congrArg OracleValue.scalar hd.1)).symm.trans
      (consistent_parameter_x p profile initial xs alpha beta pre e consistent complete thread)
  · apply scalar_bits_injective 64
    apply OracleValue.scalar.inj
    exact ((ha.1 1).trans (congrArg OracleValue.scalar hd.2.1)).symm.trans
      (consistent_parameter_y p profile initial xs alpha beta pre e consistent complete thread)
  · apply scalar_bits_injective 32
    apply OracleValue.scalar.inj
    exact ((ha.1 2).trans (congrArg OracleValue.scalar hd.2.2.1)).symm.trans
      (consistent_parameter_n p profile initial xs alpha beta pre e consistent complete thread)
  · apply scalar_real_injective .f32
    apply OracleValue.scalar.inj
    exact ((ha.1 3).trans (congrArg OracleValue.scalar hd.2.2.2.1)).symm.trans
      (consistent_parameter_alpha p profile initial xs alpha beta pre e consistent complete thread)
  · apply scalar_real_injective .f32
    apply OracleValue.scalar.inj
    exact ((ha.1 4).trans (congrArg OracleValue.scalar hd.2.2.2.2.1)).symm.trans
      (consistent_parameter_beta p profile initial xs alpha beta pre e consistent complete thread)

def elementAddress (p : Params) (buffer : Buffer) (i : Nat) : BitVec 64 :=
  p.pointer buffer+BitVec.ofNat 64 (4*i)
theorem element_address_nat (p : Params) (buffer : Buffer) (i : Fin p.n.toNat)
    (hw : (p.pointer buffer).toNat+4*p.n.toNat≤2^64) :
    (elementAddress p buffer i.val).toNat=(p.pointer buffer).toNat+4*i.val := by
  have hi:=i.isLt
  have hn:=p.n.isLt
  have hoff : 4*i.val<2^64:=by omega
  have hbound : (p.pointer buffer).toNat+4*i.val<2^64:=by omega
  simp only [elementAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hoff,Nat.mod_eq_of_lt hbound]

noncomputable def bufferAccess (p : Params) (buffer : Buffer) (i : Fin p.n.toNat) (value : ℝ)
    (hw : (p.pointer buffer).toNat+4*p.n.toNat≤2^64) : MemoryAccess SymbolicByte :=
  ⟨⟨.global p.launch.device,elementAddress p buffer i.val,4,by decide,by
      rw [element_address_nat p buffer i hw];have hi:=i.isLt;omega⟩,realBytes .f32 value⟩
theorem buffer_byte_address (p : Params) (buffer : Buffer) (i : Fin p.n.toNat) (value : ℝ)
    (hw : (p.pointer buffer).toNat+4*p.n.toNat≤2^64) (j : Fin 4) :
    (bufferAccess p buffer i value hw).footprint.byteAt j=
      ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+4*i.val+j.val)⟩ := by
  simp only [bufferAccess,Footprint.byteAt,element_address_nat p buffer i hw]

theorem pre_buffer_layout (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (buffer : Buffer)
    (delta : Nat) (hdelta : delta<4*p.n.toNat) :
    (memory p).layout ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+delta)⟩=
      some ⟨allocation buffer,delta⟩ := by
  have hn:=pre.noWrap buffer
  have hmod : ((p.pointer buffer).toNat+delta)%18446744073709551616=(p.pointer buffer).toNat+delta :=
    Nat.mod_eq_of_lt (by omega)
  have hmem : (p.pointer buffer).toNat≤(p.pointer buffer).toNat+delta ∧
      (p.pointer buffer).toNat+delta<(p.pointer buffer).toNat+4*p.n.toNat := by omega
  cases buffer with
  | x=>
    simp only [Params.pointer] at hmod hmem
    simp [memory,Params.pointer,allocation,BitVec.toNat_ofNat,hmod,hmem]
  | y=>
    have hnot : ¬(p.x.toNat≤p.y.toNat+delta ∧ p.y.toNat+delta<p.x.toNat+4*p.n.toNat) := by
      rcases pre.disjoint with h | h <;> omega
    simp only [Params.pointer] at hmod hmem
    simp [memory,Params.pointer,allocation,BitVec.toNat_ofNat,hmod,hmem,hnot]

theorem buffer_byte_resolves (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (buffer : Buffer)
    (i : Fin p.n.toNat) (value : ℝ) (j : Fin 4) :
    (memory p).layout ((bufferAccess p buffer i value (pre.noWrap buffer)).footprint.byteAt j)=
      some ⟨allocation buffer,4*i.val+j.val⟩ := by
  rw [buffer_byte_address]
  simpa only [Nat.add_assoc] using pre_buffer_layout p initial xs alpha beta pre buffer (4*i.val+j.val)
    (by have hi:=i.isLt;have hj:=j.isLt;omega)
#print axioms consistent_data_parameters
#print axioms element_address_nat
#print axioms pre_buffer_layout
#print axioms buffer_byte_resolves


theorem buffer_access_valid (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (thread : ThreadCoord (geometry p))
    (buffer : Buffer) (i : Fin p.n.toNat) (value : ℝ) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (elementAddress p buffer i.val) ⟨4,by decide,realBytes .f32 value⟩ 4=
      .ok (bufferAccess p buffer i value (pre.noWrap buffer)) := by
  apply MachineState.makeMemoryAccess_of_valid (memory p) ((geometry p).threadId thread) .global
    (elementAddress p buffer i.val) _ 4 ⟨.global p.launch.device,elementAddress p buffer i.val⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncate64,
      geometry,LaunchGeometry.threadId]
  · decide
  · rw [element_address_nat p buffer i (pre.noWrap buffer)]
    simp [Nat.add_mod,pre.aligned buffer]
  · change (elementAddress p buffer i.val).toNat%4=0
    rw [element_address_nat p buffer i (pre.noWrap buffer)]
    simp [Nat.add_mod,pre.aligned buffer]
  · intro j
    have hj : j.val<4:=j.isLt
    have hj64 : j.val%18446744073709551616=j.val:=Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,
      BitVec.add_def,hj64]
  · intro j
    change ((memory p).layout ((bufferAccess p buffer i value (pre.noWrap buffer)).footprint.byteAt j)).isSome=true
    rw [buffer_byte_resolves p initial xs alpha beta pre buffer i value j];rfl

theorem active_index_lt (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.grid*p.block≤2^32) (hi : inactive p thread p.n=false) :
    index p thread<p.n.toNat := by
  have hword : (indexWord p thread).toNat=index p thread :=
    index_word_no_wrap p thread hbound
  change decide (p.n.toNat≤(indexWord p thread).toNat)=false at hi
  have hn : ¬p.n.toNat≤(indexWord p thread).toNat := of_decide_eq_false hi
  omega

theorem consistent_active_accesses (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.valid p thread) (ha : d.oracleAnswers (e.execution.oracle thread))
    (x : ℝ) (read write : MemoryAccess SymbolicByte) (ho : d.outcome=.active x read write) :
    ∃ hi : index p thread<p.n.toNat,
      read=bufferAccess p .x ⟨index p thread,hi⟩ x (pre.noWrap .x) ∧
      write=bufferAccess p .y ⟨index p thread,hi⟩ (alpha*x+beta) (pre.noWrap .y) := by
  obtain ⟨hx,hy,hn,halpha,hbeta⟩:=
    consistent_data_parameters p profile initial xs alpha beta pre e consistent complete thread d hd ha
  have hv:=hd.2.2.2.2.2
  rw [ho] at hv
  have hindex : index p thread<p.n.toNat :=
    active_index_lt p thread pre.indexNoWrap (by simpa only [hn] using hv.1)
  have hword : (indexWord p thread).toNat=index p thread :=
    index_word_no_wrap p thread pre.indexNoWrap
  refine ⟨hindex,?_,?_⟩
  · have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .x (index p thread)) ⟨4,by decide,realBytes .f32 x⟩ 4=.ok read := by
      simpa only [hx,hword,elementAddress,Params.pointer,Nat.mul_comm] using hv.2.1
    exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial xs alpha beta pre thread
      .x ⟨index p thread,hindex⟩ x))
  · have hwrite:=hv.2.2
    rw [halpha,hbeta] at hwrite
    have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .y (index p thread)) ⟨4,by decide,realBytes .f32 (alpha*x+beta)⟩ 4=.ok write := by
      simpa only [hy,hword,halpha,hbeta,elementAddress,Params.pointer,Nat.mul_comm] using hwrite
    exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial xs alpha beta pre thread
      .y ⟨index p thread,hindex⟩ (alpha*x+beta)))
#print axioms buffer_access_valid
#print axioms active_index_lt
#print axioms consistent_active_accesses


theorem buffer_access_physical (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (buffer : Buffer)
    (i : Fin p.n.toNat) (x : ℝ) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (bufferAccess p buffer i x (pre.noWrap buffer)).atPhysical (memory p).layout byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=realBytes .f32 x j := by
  obtain ⟨j,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have hr:=buffer_byte_resolves p initial xs alpha beta pre buffer i x j
  exact ⟨j,Option.some.inj (hl.symm.trans hr),hv.symm⟩

theorem consistent_write_allocation (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=1 := by
  obtain ⟨thread,d,x,read,write,hd,ha,ho,hfinal,he,hwrite,hphysical⟩ :=
    complete_write_global_access p profile initial e complete rf co sc id byte value h
  obtain ⟨hi,hr,hw⟩:=consistent_active_accesses p profile initial xs alpha beta pre e consistent complete
    thread d hd ha x read write ho
  rw [hw] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial xs alpha beta pre .y
    ⟨index p thread,hi⟩ (alpha*x+beta) byte value hphysical
  exact congrArg PhysicalByte.allocation hbyte

theorem consistent_input_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨0,offset⟩ value := by
  intro h
  have hb:=consistent_write_allocation p profile initial xs alpha beta pre e consistent complete
    rf co sc id ⟨0,offset⟩ value h
  cases hb

theorem consistent_input_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨0,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact consistent_input_unwritten p profile initial xs alpha beta pre e consistent complete rf co sc offset w v hw
  · exact consistent_input_unwritten p profile initial xs alpha beta pre e consistent complete rf co sc offset w v hw

theorem complete_input_event_for_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (hd : d.valid p thread)
    (hfinal : e.execution.finalState thread=d.final p thread)
    (x : ℝ) (read write : MemoryAccess SymbolicByte) (ho : d.outcome=.active x read write) :
    ∃ id,(e.toGraph rf co sc).event? id=some (inputEvent p thread read) := by
  have ht : inputEvent p thread read ∈ e.execution.threadEvents thread := by
    change _ ∈ (e.execution.finalState thread).events
    rw [hfinal,final_events p thread d hd]
    simp [ThreadData.events,ho]
  have he:=raw_event_in_observed p profile initial e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  exact List.mem_iff_getElem?.mp he

theorem consistent_input_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.valid p thread) (ha : d.oracleAnswers (e.execution.oracle thread))
    (hfinal : e.execution.finalState thread=d.final p thread)
    (x : ℝ) (read write : MemoryAccess SymbolicByte) (ho : d.outcome=.active x read write) :
    ∃ hi : index p thread<p.n.toNat,x=xs ⟨index p thread,hi⟩ := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  obtain ⟨hi,hr,hwrite⟩:=consistent_active_accesses p profile initial xs alpha beta pre e consistent complete
    thread d hd ha x read write ho
  obtain ⟨id,hid⟩:=complete_input_event_for_data p profile initial e w.rf w.co w.sc thread d hd hfinal x read write ho
  rw [hr] at hid
  change e.events[id]?=some (inputEvent p thread (bufferAccess p .x ⟨index p thread,hi⟩ x (pre.noWrap .x))) at hid
  have hreads (j : Fin 4) : (w.graph e).toByteGraph.reads id
      ⟨0,4*index p thread+j.val⟩ (realBytes .f32 x j) := by
    let access:=bufferAccess p .x ⟨index p thread,hi⟩ x (pre.noWrap .x)
    refine ⟨inputOperation p thread access,?_,access,rfl,
      access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
      buffer_byte_resolves p initial xs alpha beta pre .x ⟨index p thread,hi⟩ x j⟩
    change e.events[id]?.bind Event.memory?=_
    rw [hid];rfl
  refine ⟨hi,?_⟩
  apply represented_real_unique .f32 (realBytes .f32 x) x (xs ⟨index p thread,hi⟩)
  · exact realBytes_represents _ _
  · intro j
    have huntainted:=consistent_input_untainted p profile initial xs alpha beta pre e consistent complete
      w.rf w.co w.sc (w.cause e) (4*index p thread+j.val) id
    have hvalue:=ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
      laws.sources laws.values id ⟨0,4*index p thread+j.val⟩ (realBytes .f32 x j)
      (hreads j) huntainted
      (fun write written=>consistent_input_unwritten p profile initial xs alpha beta pre e consistent complete
        w.rf w.co w.sc (4*index p thread+j.val) write written)
    exact hvalue.trans (pre.inputX ⟨index p thread,hi⟩ j)
#print axioms consistent_write_allocation
#print axioms consistent_input_value


theorem consistent_thread_active_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) :
    ∃ (d : ThreadData) (x : ℝ) (read write : MemoryAccess SymbolicByte),
      d.valid p thread ∧ d.oracleAnswers (e.execution.oracle thread) ∧
      e.execution.finalState thread=d.final p thread ∧ d.outcome=.active x read write := by
  obtain ⟨d,hd,ha,hfinal⟩:=complete_thread_data p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  obtain ⟨_,_,hn,_,_⟩:=consistent_data_parameters p profile initial xs alpha beta pre e consistent complete thread d hd ha
  cases ho : d.outcome with
  | inactive=>
    have hv:=hd.2.2.2.2.2
    rw [ho] at hv
    rw [hn] at hv
    change decide (p.n.toNat≤(indexWord p thread).toNat)=true at hv
    have hle:=of_decide_eq_true hv
    have hword : (indexWord p thread).toNat=index p thread:=index_word_no_wrap p thread pre.indexNoWrap
    omega
  | active x read write=>exact ⟨d,x,read,write,hd,ha,hfinal,ho⟩

theorem consistent_output_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) :
    ∃ id,(e.toGraph rf co sc).event? id=some (outputEvent p thread
      (bufferAccess p .y ⟨index p thread,hi⟩ (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y))) ∧
      ∀ j : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨1,4*index p thread+j.val⟩
        (realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j) := by
  obtain ⟨d,x,read,write,hd,ha,hfinal,ho⟩ :=
    consistent_thread_active_data p profile initial xs alpha beta pre e consistent complete thread hi
  obtain ⟨hindex,hread,hwrite⟩:=consistent_active_accesses p profile initial xs alpha beta pre e consistent complete
    thread d hd ha x read write ho
  obtain ⟨hindex2,hinput⟩:=consistent_input_value p profile initial xs alpha beta pre e consistent complete
    thread d hd ha hfinal x read write ho
  have hcanonical : write=bufferAccess p .y ⟨index p thread,hi⟩
      (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y) := by
    simpa only [hinput] using hwrite
  have ht : outputEvent p thread write ∈ e.execution.threadEvents thread := by
    change _ ∈ (e.execution.finalState thread).events
    rw [hfinal,final_events p thread d hd]
    simp [ThreadData.events,ho]
  rw [hcanonical] at ht
  have he:=raw_event_in_observed p profile initial e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro j
  let access:=bufferAccess p .y ⟨index p thread,hi⟩
    (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y)
  refine ⟨outputOperation p thread access,?_,access,rfl,
    access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
    buffer_byte_resolves p initial xs alpha beta pre .y ⟨index p thread,hi⟩
      (alpha*xs ⟨index p thread,hi⟩+beta) j⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid];rfl

theorem consistent_output_write_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4) (id : Nat)
    (hid : (w.graph e).event? id=some (outputEvent p thread
      (bufferAccess p .y ⟨index p thread,hi⟩ (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y))))
    (other : Nat) (value : SymbolicByte)
    (hwrite : (w.graph e).toByteGraph.writes other ⟨1,4*index p thread+j.val⟩ value) :
    other=id ∧ value=realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j := by
  obtain ⟨actual,d,x,read,write,hd,ha,ho,hfinal,hevent,haccess,hphysical⟩ :=
    complete_write_global_access p profile initial e complete w.rf w.co w.sc
      other ⟨1,4*index p thread+j.val⟩ value hwrite
  obtain ⟨hindex,hread,houtput⟩:=consistent_active_accesses p profile initial xs alpha beta pre e consistent complete
    actual d hd ha x read write ho
  obtain ⟨hindex2,hinput⟩:=consistent_input_value p profile initial xs alpha beta pre e consistent complete
    actual d hd ha hfinal x read write ho
  rw [houtput] at hphysical
  obtain ⟨k,hbyte,hvalue⟩:=buffer_access_physical p initial xs alpha beta pre .y
    ⟨index p actual,hindex⟩ (alpha*x+beta) ⟨1,4*index p thread+j.val⟩ value hphysical
  have hoff:=congrArg PhysicalByte.offset hbyte
  have hactual : actual=thread := by
    apply index_injective p
    have hj:=j.isLt
    have hk:=k.isLt
    change 4*index p thread+j.val=4*index p actual+k.val at hoff
    omega
  subst actual
  have hkj : k=j := by
    apply Fin.ext
    change 4*index p thread+j.val=4*index p thread+k.val at hoff
    omega
  subst k
  constructor
  · apply hw.programPoints other id ⟨(geometry p).threadId thread,17,0,0⟩
    · change (w.graph e).programPoint other=_
      simp [ConsistencyWitness.graph,ExecutionGraph.programPoint,hevent,outputEvent,
        Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hid,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · simpa only [hinput] using hvalue
#print axioms consistent_output_event
#print axioms consistent_output_write_unique


theorem output_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4) :
    ∃ site ∈ e.domain.sites,site.physical=⟨1,4*index p thread+j.val⟩ ∧
      ∃ id,(e.toGraph rf co sc).event? id=some
        (observerEvent (geometry p).launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id ⟨1,4*index p thread+j.val⟩
        (e.observed ⟨1,4*index p thread+j.val⟩) := by
  have hlayout:=pre_buffer_layout p initial xs alpha beta pre .y (4*index p thread+j.val)
    (by have hj:=j.isLt;omega)
  have hcover:=e.domain.covers p.launch.device
    (BitVec.ofNat 64 (p.y.toNat+(4*index p thread+j.val))) ⟨1,4*index p thread+j.val⟩ hlayout
  obtain ⟨site,hs,hphysical⟩:=List.mem_map.mp hcover
  have hmem : observerEvent (geometry p).launch site (e.observed site.physical) ∈ e.observerEvents :=
    List.mem_map.mpr ⟨site,hs,rfl⟩
  have hglobal : observerEvent (geometry p).launch site (e.observed site.physical) ∈ e.events :=
    List.mem_append_right _ hmem
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hglobal
  refine ⟨site,hs,hphysical,id,hid,?_⟩
  obtain ⟨op,access,hm,hr,hphysicalRead⟩:=e.observer_reads_site site hs
  refine ⟨op,?_,access,hr,?_⟩
  · change e.events[id]?.bind Event.memory?=some op
    rw [hid];exact hm
  · change access.atPhysical (memory p).layout ⟨1,4*index p thread+j.val⟩ (e.observed ⟨1,4*index p thread+j.val⟩)
    change access.atPhysical (memory p).layout site.physical (e.observed site.physical) at hphysicalRead
    simpa only [hphysical] using hphysicalRead

theorem consistent_output_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4) :
    e.observe ⟨1,4*index p thread+j.val⟩=
      realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  let byte : PhysicalByte:=⟨1,4*index p thread+j.val⟩
  let value:=realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j
  obtain ⟨write,hwriteEvent,hwriteBytes⟩ :=
    consistent_output_event p profile initial xs alpha beta pre e consistent complete w.rf w.co w.sc thread hi
  have hwrite : (w.graph e).toByteGraph.writes write byte value:=hwriteBytes j
  have hunique:=consistent_output_write_unique p profile initial xs alpha beta pre e consistent complete
    w hw thread hi j write hwriteEvent
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩ :=
    output_observer_read p profile initial xs alpha beta pre e w.rf w.co w.sc thread hi j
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
      ⟨1,4*index p thread+j.val⟩ write read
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
  have hlayout:=pre_buffer_layout p initial xs alpha beta pre .y (4*index p thread+j.val)
    (by have hj:=j.isLt;omega)
  exact (e.observe_allocated p.launch.device
    (BitVec.ofNat 64 (p.y.toNat+(4*index p thread+j.val))) byte hlayout).trans hv

theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) : Post p xs alpha beta e.observe := by
  intro i j
  have hblock : 0<p.block:=pre.geometry.2.2.2.1
  let thread:=outputThread p hblock pre.coverage i
  have hindex : index p thread=i.val := output_thread_index p hblock pre.coverage i
  have hi : index p thread<p.n.toNat := by rw [hindex];exact i.isLt
  have hvalue:=consistent_output_bytes p profile initial xs alpha beta pre e consistent complete thread hi j
  have hfin : (⟨index p thread,hi⟩ : Fin p.n.toNat)=i:=Fin.ext hindex
  rw [hfin] at hvalue
  simpa only [hindex] using hvalue
#print axioms output_observer_read
#print axioms consistent_output_bytes
#print axioms universal_correctness


#print axioms global_byte_not_parameter
#print axioms actual_global4_shape
#print axioms raw_event_in_observed
#print axioms complete_exit_event_for_data
#print axioms end_event_exists
#print axioms complete_memory_proxy_generic
#print axioms parameter_access_allocation
#print axioms parameter_operation_no_race
#print axioms observer_operation_no_race
#print axioms complete_operation_memory_regime
#print axioms pre_parameter_x
#print axioms pre_parameter_y
#print axioms pre_parameter_n
#print axioms pre_parameter_alpha
#print axioms pre_parameter_beta
#print axioms scalar_bits_injective
#print axioms scalar_real_injective
#print axioms buffer_byte_address
#print axioms buffer_access_physical
#print axioms consistent_input_unwritten
#print axioms consistent_input_untainted
#print axioms complete_input_event_for_data
#print axioms consistent_thread_active_data
end Elementwise
