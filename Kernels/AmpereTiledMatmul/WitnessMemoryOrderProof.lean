import Kernels.AmpereTiledMatmul.WitnessMemoryRelationsProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem memory_event_id_bound (g : ExecutionGraph SymbolicByte) (id : Nat)
    (operation : MemoryOperation SymbolicByte) (found : g.memory? id=some operation) :
    id<g.events.length := by
  change (g.event? id).bind Event.memory?=some operation at found
  cases eventHere : g.event? id with
  | none=>simp [eventHere] at found
  | some event=>exact (List.getElem?_eq_some_iff.mp eventHere).1

theorem write_event_id_bound (g : ExecutionGraph SymbolicByte) (id : Nat)
    (byte : PhysicalByte) (value : SymbolicByte) (written : g.toByteGraph.writes id byte value) :
    id<g.events.length := by
  obtain ⟨operation,actual,_⟩:=written
  exact memory_event_id_bound g id operation actual

theorem witness_key_mod {launch : KernelLaunch} (p : Params) (e : ObservedExecution launch)
    (id : Nat) (bound : id<e.events.length) :
    witnessEventKey p e id%(e.events.length+1)=id := by
  have within : id<e.events.length+1:=by omega
  simp only [witnessEventKey,Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.mul_zero,
    Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt within]

theorem witness_key_injective {launch : KernelLaunch} (p : Params) (e : ObservedExecution launch)
    (first second : Nat) (firstBound : first<e.events.length) (secondBound : second<e.events.length)
    (same : witnessEventKey p e first=witnessEventKey p e second) : first=second := by
  have reduced:=congrArg (fun key=>key%(e.events.length+1)) same
  rw [witness_key_mod p e first firstBound,witness_key_mod p e second secondBound] at reduced
  exact reduced

theorem ranked_selected_event_latest {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (read write other : Nat)
    (same : rankedSelectedSource p e byte read=.event write)
    (eligible : other∈eligibleWrites p e byte read) :
    witnessEventKey p e other≤witnessEventKey p e write := by
  classical
  unfold rankedSelectedSource at same
  split at same
  · rename_i present
    have selected:=Classical.choose_spec (Finset.exists_max_image (eligibleWrites p e byte read)
      (witnessEventKey p e) present)
    have idEq:=WriteSource.event.inj same
    simpa only [idEq] using selected.2 other eligible
  · cases same

theorem ranked_initial_no_eligible {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (read : Nat)
    (same : rankedSelectedSource p e byte read=.initial) :
    ∀ write,write∉eligibleWrites p e byte read := by
  classical
  unfold rankedSelectedSource at same
  split at same
  · cases same
  · rename_i absent
    intro write member
    exact absent ⟨write,member⟩

theorem ranked_coherence_comparability {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (po : Rel Nat) :
    (rankedGraph p e).toByteGraph.CoherenceComparability po := by
  intro byte first second firstValue secondValue different firstWrite secondWrite _
  have firstBound:=write_event_id_bound (rankedGraph p e) first byte firstValue firstWrite
  have secondBound:=write_event_id_bound (rankedGraph p e) second byte secondValue secondWrite
  have keyDifferent : witnessEventKey p e first≠witnessEventKey p e second:=by
    intro same
    exact different (witness_key_injective p e first second firstBound secondBound same)
  rcases Nat.lt_or_gt_of_ne keyDifferent with less|greater
  · exact Or.inl ⟨⟨firstValue,firstWrite⟩,⟨secondValue,secondWrite⟩,less⟩
  · exact Or.inr ⟨⟨secondValue,secondWrite⟩,⟨firstValue,firstWrite⟩,greater⟩

theorem SourceGraphForms.no_rmw (g : ExecutionGraph SymbolicByte) (forms : SourceGraphForms g)
    (id : Nat) : ¬g.toByteGraph.rmw id := by
  rintro ⟨operation,found,_,read,write,hasRead,hasWrite,_⟩
  have shape:=SourceGraphForms.memory_shape g forms id operation found
  rcases shape.2 with load|store
  · rw [load.2] at hasWrite
    cases hasWrite
  · rw [store.2] at hasRead
    cases hasRead

theorem ranked_rmw_atomicity (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    let e:=observed p profile initial a b pre
    (rankedGraph p e).toByteGraph.RMWAtomicity (rankedGraph p e).po := by
  dsimp only
  let e:=observed p profile initial a b pre
  have forms : SourceGraphForms (rankedGraph p e):=
    observed_graph_forms p profile initial a b pre (rankedRf p e) (rankedCo p e) (fun _ _=>False)
  intro atom write byte other source actual
  exact False.elim (SourceGraphForms.no_rmw (rankedGraph p e) forms atom actual)

/-- On the fixed actual RF/co witness all TWENTY-ONE non-memory fields are
discharged. The full ORIGINAL enabled memory-law record is the one remaining
premise, not a new Pre or an asserted existence certificate. -/
theorem ranked_consistent_of_enabled (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    let e:=observed p profile initial a b pre
    (rankedGraph p e).toByteGraph.EnabledMemoryLaws (rankedGraph p e).po ((rankedWitness p e).cause e) →
      Consistent e := by
  dsimp only
  let e:=observed p profile initial a b pre
  intro laws
  exact source_witness_consistent_of_enabled p profile initial a b pre
    (rankedRf p e) (rankedCo p e) (ranked_rf_endpoints p e) (ranked_co_endpoints p e) laws

#print axioms witness_key_injective
#print axioms ranked_selected_event_latest
#print axioms ranked_coherence_comparability
#print axioms ranked_rmw_atomicity
#print axioms ranked_consistent_of_enabled
end AmpereTiledMatmul.Witness
