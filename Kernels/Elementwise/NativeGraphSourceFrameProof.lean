import Kernels.Elementwise.NativeCandidateFrameProof

namespace Elementwise.NativeFrame
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- All actual enlarged Observer reads are retained, including global aliases
of parameter storage. Program access provenance is recovered from the source. -/
theorem complete_event_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) (answer : ParameterArgument slot),
      op=parameterOperation p thread slot answer) ∨
    (∃ (thread : ThreadCoord (geometry p)) (d : ThreadData),d.valid (initial:=initial) p thread ∧
      d.launchAndQueries (initial:=initial) p (e.execution.oracle thread) ∧ e.execution.finalState thread=d.final p thread ∧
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
      obtain ⟨d,hd,ha,hfinal⟩:=complete_data p profile initial xs alpha beta pre larger extension e complete thread
      have hf : e.execution.finalState thread=d.final p thread := hfinal
      change event ∈ (e.execution.finalState thread).events at ht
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

#print axioms complete_event_memory_cases
end Elementwise.NativeFrame
