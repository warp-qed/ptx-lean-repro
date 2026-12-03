import Kernels.MoERouting.ThreadDataProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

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
      ∃ (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte),
        d.outcome=.active left right read0 read1 write ∧
        ((op=inputOperation p thread read0 ∧
            (e.toGraph rf co sc).event? id=some (inputEvent p thread 13 read0)) ∨
         (op=inputOperation p thread read1 ∧
            (e.toGraph rf co sc).event? id=some (inputEvent p thread 15 read1)) ∨
         (op=outputOperation p thread write ∧
            (e.toGraph rf co sc).event? id=some (outputEvent p thread write)))) ∨
    (∃ site ∈ e.domain.sites,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (e.toGraph rf co sc).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) := by
  cases he : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    have member : event∈e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
    rcases member with ((hstart | hraw) | hend) | hobs
    · subst event;cases hm
    · obtain ⟨thread,ht⟩:=(e.execution.event_mem event).mp hraw
      obtain ⟨d,hd,ha,hfinal⟩:=complete_thread_data p profile thread
        (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
      have hf : e.execution.finalState thread=d.final p thread := hfinal
      change event∈(runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events at ht
      rw [hfinal,final_events p thread d hd] at ht
      simp only [ThreadData.events,List.mem_append,List.mem_singleton] at ht
      rcases ht with ((hstart | hparam) | hactive) | hexit
      · subst event;cases hm
      · obtain ⟨slot,_,eq⟩:=List.mem_map.mp hparam
        subst event
        exact Or.inl ⟨thread,slot,d.answers slot,(Option.some.inj hm).symm⟩
      · cases kind : d.outcome with
        | inactive=>simp [kind] at hactive
        | active left right read0 read1 write=>
          simp only [kind,List.mem_cons,List.not_mem_nil,or_false] at hactive
          rcases hactive with readZero | readOne | written
          · subst event
            exact Or.inr (Or.inl ⟨thread,d,hd,ha,hf,left,right,read0,read1,write,kind,
              Or.inl ⟨(Option.some.inj hm).symm,rfl⟩⟩)
          · subst event
            exact Or.inr (Or.inl ⟨thread,d,hd,ha,hf,left,right,read0,read1,write,kind,
              Or.inr (Or.inl ⟨(Option.some.inj hm).symm,rfl⟩)⟩)
          · subst event
            exact Or.inr (Or.inl ⟨thread,d,hd,ha,hf,left,right,read0,read1,write,kind,
              Or.inr (Or.inr ⟨(Option.some.inj hm).symm,rfl⟩)⟩)
      · subst event;cases hm
    · subst event;cases hm
    · obtain ⟨site,hs,eq⟩:=List.mem_map.mp hobs
      subst event
      exact Or.inr (Or.inr ⟨site,hs,(Option.some.inj hm).symm,rfl⟩)

theorem actual_global4_shape (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (encoded : EncodedScalar) (size : encoded.size=4)
    (access : MemoryAccess SymbolicByte)
    (h : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
      encoded 4=.ok access) :
    access.footprint.space=.global p.launch.device ∧ access.footprint.size=4 ∧
      access.footprint.base.toNat%4=0 := by
  obtain ⟨address,hr,hs,hbase,hsize,_,_,_,halign,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId thread) .global raw
      encoded 4 access h
  have spaceEq:=congrArg (Option.map ByteAddress.space) hr
  change some (MemorySpace.global p.launch.device)=some address.space at spaceEq
  exact ⟨hs.trans (Option.some.inj spaceEq).symm,hsize.trans size,by simpa [hbase] using halign⟩

theorem complete_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (d : ThreadData) (left right : ℝ)
      (read0 read1 write : MemoryAccess SymbolicByte),
      d.valid p thread ∧ d.oracleAnswers (e.execution.oracle thread) ∧
      d.outcome=.active left right read0 read1 write ∧
      e.execution.finalState thread=d.final p thread ∧
      (e.toGraph rf co sc).event? id=some (outputEvent p thread write) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (d.outputPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        (encodeInteger .w32 (routeWord left right)) 4=.ok write ∧
      write.atPhysical (memory p).layout byte value := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at hphysical
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op hm with
    ⟨thread,slot,answer,rfl⟩ |
      ⟨thread,d,hd,ha,hfinal,left,right,read0,read1,write,kind,kinds⟩ |
      ⟨site,hs,rfl,he⟩
  · cases hw
  · rcases kinds with ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
    · cases hw
    · cases hw
    · have same : access=write := (Option.some.inj hw).symm
      subst access
      have valid:=hd.2.2.2.2
      rw [kind] at valid
      exact ⟨thread,d,left,right,read0,read1,write,hd,ha,kind,hfinal,he,valid.2.2.2,hphysical⟩
  · cases hw

theorem global_byte_not_parameter (p : Params) (address : ByteAddress) (byte : PhysicalByte)
    (space : address.space=.global p.launch.device)
    (resolved : (memory p).layout address=some byte) : byte.allocation≠3 := by
  simp only [memory,space] at resolved
  split at resolved
  · split at resolved
    · cases resolved;simp
    · split at resolved
      · cases resolved;simp
      · split at resolved
        · cases resolved;simp
        · cases resolved
  · cases resolved

theorem complete_parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨3,offset⟩ value := by
  intro hw
  obtain ⟨thread,d,left,right,read0,read1,write,hd,ha,kind,hfinal,he,haccess,hphysical⟩:=
    complete_write_global_access p profile initial e complete rf co sc id ⟨3,offset⟩ value hw
  have shape:=actual_global4_shape p thread _ _ rfl write haccess
  obtain ⟨address,hvalue,layout⟩:=hphysical
  have contains : write.footprint.contains address := by
    by_contra notContains
    simp [MemoryAccess.atAddress,notContains] at hvalue
  have space : address.space=.global p.launch.device := contains.1.trans shape.1
  exact global_byte_not_parameter p address ⟨3,offset⟩ space layout rfl

theorem complete_parameter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨3,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact complete_parameter_unwritten p profile initial e complete rf co sc offset w v hw
  · exact complete_parameter_unwritten p profile initial e complete rf co sc offset w v hw

#print axioms complete_event_memory_cases
#print axioms actual_global4_shape
#print axioms complete_write_global_access
#print axioms global_byte_not_parameter
#print axioms complete_parameter_unwritten
#print axioms complete_parameter_untainted
end MoERouting
