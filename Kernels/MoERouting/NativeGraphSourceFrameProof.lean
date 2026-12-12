import Kernels.MoERouting.NativeCandidateFrameProof

namespace MoERouting.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Classify all actual memory records in the enlarged full graph. Program
reads retain their real payloads; every extra Observer remains represented. -/
theorem complete_event_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) (answer : ParameterArgument slot),
      op=parameterOperation p thread slot answer) ∨
    (∃ (thread : ThreadCoord (geometry p)) (d : ThreadData),d.valid p thread ∧
      d.launchAndQueries p (e.execution.oracle thread) ∧ e.execution.finalState thread=d.final p thread ∧
      ∃ (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte),d.outcome=.active left right read0 read1 write ∧
        ((op=inputOperation p thread read0 ∧ (e.toGraph rf co sc).event? id=some (inputEvent p thread 13 read0)) ∨
         (op=inputOperation p thread read1 ∧ (e.toGraph rf co sc).event? id=some (inputEvent p thread 15 read1)) ∨
         (op=outputOperation p thread write ∧ (e.toGraph rf co sc).event? id=some (outputEvent p thread write)))) ∨
    (∃ site ∈ e.domain.sites,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (e.toGraph rf co sc).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) := by
  cases he : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op:=by simpa [ExecutionGraph.memory?,he] using h
    have member : event∈e.events:=List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
    rcases member with ((start|program)|finish)|observer
    · subst event;cases hm
    · obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp program
      obtain ⟨d,valid,answers,final⟩:=complete_data p profile initial score0 score1 pre larger extension e complete thread
      change event∈(e.execution.finalState thread).events at inThread
      rw [final,final_events p thread d valid] at inThread
      simp only [ThreadData.events,List.mem_append,List.mem_singleton] at inThread
      rcases inThread with ((start|parameter)|active)|exited
      · subst event;cases hm
      · obtain ⟨slot,_,same⟩:=List.mem_map.mp parameter
        subst event
        exact Or.inl ⟨thread,slot,d.answers slot,(Option.some.inj hm).symm⟩
      · cases outcome : d.outcome with
        | inactive=>simp [outcome] at active
        | active left right read0 read1 write=>
          simp only [outcome,List.mem_cons,List.not_mem_nil,or_false] at active
          rcases active with first|second|stored
          · subst event
            exact Or.inr (Or.inl ⟨thread,d,valid,answers,final,left,right,read0,read1,write,outcome,
              Or.inl ⟨(Option.some.inj hm).symm,rfl⟩⟩)
          · subst event
            exact Or.inr (Or.inl ⟨thread,d,valid,answers,final,left,right,read0,read1,write,outcome,
              Or.inr (Or.inl ⟨(Option.some.inj hm).symm,rfl⟩)⟩)
          · subst event
            exact Or.inr (Or.inl ⟨thread,d,valid,answers,final,left,right,read0,read1,write,outcome,
              Or.inr (Or.inr ⟨(Option.some.inj hm).symm,rfl⟩)⟩)
      · subst event;cases hm
    · subst event;cases hm
    · obtain ⟨site,inside,same⟩:=List.mem_map.mp observer
      subst event
      exact Or.inr (Or.inr ⟨site,inside,(Option.some.inj hm).symm,rfl⟩)

#print axioms complete_event_memory_cases
end MoERouting.NativeFrame
