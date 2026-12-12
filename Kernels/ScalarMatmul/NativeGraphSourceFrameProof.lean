import Kernels.ScalarMatmul.NativeCandidateFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- Source-derived memory inventory in the actual enlarged candidate graph.
All Observer sites are retained; original input access provenance is reused
only after proving equality of the actual complete source executions. -/
theorem complete_event_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) (answer : ParameterArgument slot),
      op=parameterOperation p thread slot answer) ∨
    (∃ (thread : ThreadCoord (geometry p)) (data : ThreadData),
      data.Valid p thread (e.execution.oracle thread) ∧
      data.LaunchArguments p ∧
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
      obtain ⟨data,hd,ho,hfinal⟩:=complete_data p profile initial a b pre larger extension e complete thread
      have hf : e.execution.finalState thread=data.finalState p thread := hfinal
      change event∈(e.execution.finalState thread).events at ht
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

#print axioms complete_event_memory_cases
end
end ScalarMatmul.NativeFrame
