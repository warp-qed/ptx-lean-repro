import Kernels.MoECombine.ThreadDataProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
def parameterOperation (p : Params) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (answer : ParameterArgument slot) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
    some (parameterAccess p slot answer.encoded answer.size),none⟩

theorem complete_event_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) (answer : ParameterArgument slot),
      op=parameterOperation p thread slot answer) ∨
    (∃ (thread : ThreadCoord (geometry p)) (d : ThreadData),d.valid p thread ∧
      d.launchAndQueries p (e.execution.oracle thread) ∧ e.execution.finalState thread=d.final p thread ∧
      ∃ (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte),
        d.outcome=.active left right read0 read1 write ∧
        ((op=inputOperation p thread read0 ∧
            (e.toGraph rf co sc).event? id=some (inputEvent p thread 25 read0)) ∨
         (op=inputOperation p thread read1 ∧
            (e.toGraph rf co sc).event? id=some (inputEvent p thread 26 read1)) ∨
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
      obtain ⟨d,hd,ha,hfinal⟩:=consistent_thread_data p profile initial first second pre e consistent complete thread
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
        | rowInactive=>simp [kind] at hactive
        | colInactive=>simp [kind] at hactive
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

theorem complete_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (d : ThreadData) (left right : ℝ)
      (read0 read1 write : MemoryAccess SymbolicByte),
      d.valid p thread ∧ d.launchAndQueries p (e.execution.oracle thread) ∧
      d.outcome=.active left right read0 read1 write ∧
      e.execution.finalState thread=d.final p thread ∧
      (e.toGraph rf co sc).event? id=some (outputEvent p thread write) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (p.arena.pointer 8+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
        ⟨4,by decide,realBytes .f32 (left+right)⟩ 4=.ok write ∧
      write.atPhysical (memory p).layout byte value := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at hphysical
  rcases complete_event_memory_cases p profile initial first second pre e consistent complete rf co sc id op hm with
    ⟨thread,slot,answer,rfl⟩ |
      ⟨thread,d,hd,ha,hfinal,left,right,read0,read1,write,kind,kinds⟩ |
      ⟨site,hs,rfl,he⟩
  · cases hw
  · rcases kinds with ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
    · cases hw
    · cases hw
    · have same : access=write := (Option.some.inj hw).symm
      subst access
      have valid:=hd.2
      rw [kind] at valid
      exact ⟨thread,d,left,right,read0,read1,write,hd,ha,kind,hfinal,he,valid.2.2.2.2,hphysical⟩
  · cases hw


#print axioms complete_event_memory_cases
#print axioms complete_write_global_access
end MoECombine
