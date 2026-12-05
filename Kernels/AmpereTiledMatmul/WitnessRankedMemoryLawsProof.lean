import Kernels.AmpereTiledMatmul.WitnessProxyRankProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem ranked_write_eligible {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (read write : Nat)
    (written : ∃ value,(rankedGraph p e).toByteGraph.writes write byte value)
    (before : witnessEventKey p e write<witnessEventKey p e read) :
    write∈eligibleWrites p e byte read := by
  obtain ⟨value,written⟩:=written
  exact (eligible_writes_spec p e byte read write).mpr
    ⟨write_event_id_bound (rankedGraph p e) write byte value written,⟨value,written⟩,before⟩

/-- A real preceding write rules out every coherence-earlier RF source.
This uses only max-selection of actual writes, with no read-value premise. -/
theorem ranked_no_earlier_source {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (read write : Nat) (source : WriteSource)
    (written : ∃ value,(rankedGraph p e).toByteGraph.writes write byte value)
    (before : witnessEventKey p e write<witnessEventKey p e read)
    (earlier : (rankedGraph p e).co byte source (.event write)) :
    ¬(rankedGraph p e).rf byte source read := by
  intro selected
  have eligible:=ranked_write_eligible p e byte read write written before
  cases source with
  | initial=>
    exact ranked_initial_no_eligible p e byte read selected.1.symm write eligible
  | event old=>
    have latest:=ranked_selected_event_latest p e byte read old write selected.1.symm eligible
    exact (Nat.not_lt_of_ge latest) earlier.2.2

theorem ranked_single_copy {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (po : Rel Nat) :
    (rankedGraph p e).toByteGraph.SingleCopyAtomicity po := by
  intro read write firstByte secondByte source _ _ secondWrite selected earlier
  exact ranked_no_earlier_source p e secondByte read write source secondWrite
    (ranked_rf_key_forward p e firstByte write read selected) earlier

theorem ranked_fr_key_forward {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (read write : Nat)
    (different : read≠write)
    (edge : (rankedGraph p e).toByteGraph.fr byte read write) :
    witnessEventKey p e read<witnessEventKey p e write := by
  obtain ⟨source,selected,earlier⟩:=edge
  have written : ∃ value,(rankedGraph p e).toByteGraph.writes write byte value:=
    (ranked_co_endpoints p e byte source (.event write) earlier).2
  have nonStrict : witnessEventKey p e read≤witnessEventKey p e write:=by
    by_contra greater
    have before : witnessEventKey p e write<witnessEventKey p e read:=by omega
    exact ranked_no_earlier_source p e byte read write source written before earlier selected
  have readBound : read<e.events.length:=by
    obtain ⟨value,operation,found,_⟩:=selected.2
    exact memory_event_id_bound (rankedGraph p e) read operation found
  have writeBound : write<e.events.length:=by
    obtain ⟨value,written⟩:=written
    exact write_event_id_bound (rankedGraph p e) write byte value written
  have distinctKey : witnessEventKey p e read≠witnessEventKey p e write:=by
    intro same
    exact different (witness_key_injective p e read write readBound writeBound same)
  omega

theorem ranked_communication_key_forward {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (first second : Nat)
    (edge : (rankedGraph p e).toByteGraph.communication first second) :
    witnessEventKey p e first<witnessEventKey p e second := by
  obtain ⟨byte,rf|co|⟨different,fr⟩⟩:=edge
  · exact ranked_rf_key_forward p e byte first second rf
  · exact co.2.2
  · exact ranked_fr_key_forward p e byte first second different fr

theorem ranked_sc_per_location (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    let e:=observed p profile initial a b pre
    (rankedGraph p e).toByteGraph.SCPerLocation (rankedGraph p e).po := by
  dsimp only
  let e:=observed p profile initial a b pre
  let g:=rankedGraph p e
  intro slice _ id cycle
  have step : ∀ x y,Rel.restrict
      (Rel.union g.po (Rel.inter (g.toByteGraph.strong g.po) g.toByteGraph.communication)) slice x y →
      witnessEventKey p e x<witnessEventKey p e y:=by
    intro x y edge
    rcases edge.2.1 with po|⟨_,communication⟩
    · exact observed_po_key_forward p profile initial a b pre
        (rankedRf p e) (rankedCo p e) (fun _ _=>False) x y po
    · exact ranked_communication_key_forward p e x y communication
  have pathForward (x y : Nat) (path : Rel.TC (Rel.restrict
      (Rel.union g.po (Rel.inter (g.toByteGraph.strong g.po) g.toByteGraph.communication)) slice) x y) :
      witnessEventKey p e x<witnessEventKey p e y:=by
    induction path with
    | edge edge=>exact step _ _ edge
    | tail _ edge ih=>exact Nat.lt_trans ih (step _ _ edge)
  exact Nat.lt_irrefl _ (pathForward id id cycle)

theorem ranked_coherence (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    let e:=observed p profile initial a b pre
    (rankedGraph p e).toByteGraph.CoherenceAxiom ((rankedWitness p e).cause e) := by
  dsimp only
  intro first second byte firstValue secondValue firstWrite secondWrite cause
  exact ⟨⟨firstValue,firstWrite⟩,⟨secondValue,secondWrite⟩,
    ranked_cause_key_forward p profile initial a b pre byte first second cause⟩

theorem ranked_read_before_write (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    let e:=observed p profile initial a b pre
    (rankedGraph p e).toByteGraph.CausalityReadBeforeWrite ((rankedWitness p e).cause e) := by
  dsimp only
  intro read write byte _ _ cause selected
  have before:=ranked_cause_key_forward p profile initial a b pre byte read write cause
  have after:=ranked_rf_key_forward p (observed p profile initial a b pre) byte write read selected
  omega

theorem ranked_write_before_read (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    let e:=observed p profile initial a b pre
    (rankedGraph p e).toByteGraph.CausalityWriteBeforeRead ((rankedWitness p e).cause e) := by
  dsimp only
  intro write read byte source value written _ cause earlier
  exact ranked_no_earlier_source p (observed p profile initial a b pre) byte read write source
    ⟨value,written⟩ (ranked_cause_key_forward p profile initial a b pre byte write read cause) earlier

#print axioms ranked_single_copy
#print axioms ranked_sc_per_location
#print axioms ranked_coherence
#print axioms ranked_read_before_write
#print axioms ranked_write_before_read
end AmpereTiledMatmul.Witness
