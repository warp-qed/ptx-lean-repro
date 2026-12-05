import Kernels.AmpereTiledMatmul.WitnessAssemblyProof
import Mathlib.Data.Finset.Max

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Proof ranks for constructing ONE candidate memory witness. They do not
replace PTX weak causality or schedule the interpreter. Every original
memory law must still be checked on the resulting graph. -/
def witnessEventRank (p : Params) (event : Event SymbolicByte) : Nat:=
  match event.origin with
  | .program point=>16*(point.instruction+1)+point.phase
  | .asynchronous _ clock _ slot=>16*(clock+1)+slot+1
  | .observer _ _=>16*(99+15*(p.k.toNat/16))
  | .boundary _=>match event.kind with
    | .boundary .kernelStart=>0
    | _=>16*(98+15*(p.k.toNat/16))

noncomputable def witnessEventKey {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (id : Nat) : Nat:=
  (match e.events[id]? with | some event=>witnessEventRank p event | none=>0)*(e.events.length+1)+id

noncomputable def witnessBaseGraph {launch : KernelLaunch} (e : ObservedExecution launch) :
    ExecutionGraph SymbolicByte:=e.toGraph (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)

/-- Eligible sources are ACTUAL writes of this physical byte before the
read's chosen rank. This set never refers to a Post or expected read value. -/
noncomputable def eligibleWrites {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (read : Nat) : Finset Nat:=by
  classical
  exact (Finset.range e.events.length).filter (fun write=>
    (∃ value,(witnessBaseGraph e).toByteGraph.writes write byte value) ∧
      witnessEventKey p e write<witnessEventKey p e read)

theorem eligible_writes_spec {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (read write : Nat) :
    write∈eligibleWrites p e byte read ↔ write<e.events.length ∧
      (∃ value,(witnessBaseGraph e).toByteGraph.writes write byte value) ∧
        witnessEventKey p e write<witnessEventKey p e read := by
  classical
  simp only [eligibleWrites,Finset.mem_filter,Finset.mem_range]

noncomputable def rankedSelectedSource {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (read : Nat) : WriteSource:=by
  classical
  exact if present : (eligibleWrites p e byte read).Nonempty then
    .event (Classical.choose (Finset.exists_max_image (eligibleWrites p e byte read)
      (witnessEventKey p e) present))
  else .initial

noncomputable def rankedRf {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (source : WriteSource) (read : Nat) : Prop:=
  source=rankedSelectedSource p e byte read ∧ (witnessBaseGraph e).toByteGraph.readsByte read byte

noncomputable def rankedCo {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) : WriteSource → WriteSource → Prop
  | .initial,.event write=>(witnessBaseGraph e).toByteGraph.sourceExists byte (.event write)
  | .event first,.event second=>
    (witnessBaseGraph e).toByteGraph.sourceExists byte (.event first) ∧
    (witnessBaseGraph e).toByteGraph.sourceExists byte (.event second) ∧
      witnessEventKey p e first<witnessEventKey p e second
  | _,_=>False

noncomputable def rankedWitness {launch : KernelLaunch} (p : Params) (e : ObservedExecution launch) :
    ConsistencyWitness:=sourceWitness e (rankedRf p e) (rankedCo p e)
noncomputable def rankedGraph {launch : KernelLaunch} (p : Params) (e : ObservedExecution launch) :
    ExecutionGraph SymbolicByte:=(rankedWitness p e).graph e

theorem ranked_selected_source_exists {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (read : Nat) :
    (witnessBaseGraph e).toByteGraph.sourceExists byte (rankedSelectedSource p e byte read) := by
  classical
  unfold rankedSelectedSource
  split
  · rename_i present
    have selected:=Classical.choose_spec (Finset.exists_max_image (eligibleWrites p e byte read)
      (witnessEventKey p e) present)
    exact (eligible_writes_spec p e byte read _).mp selected.1 |>.2.1
  · exact ⟨launch.initial byte,rfl⟩

theorem ranked_selected_event_eligible {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (read write : Nat)
    (same : rankedSelectedSource p e byte read=.event write) :
    write∈eligibleWrites p e byte read := by
  classical
  unfold rankedSelectedSource at same
  split at same
  · rename_i present
    have selected:=Classical.choose_spec (Finset.exists_max_image (eligibleWrites p e byte read)
      (witnessEventKey p e) present)
    have idEq:=WriteSource.event.inj same
    simpa only [idEq] using selected.1
  · cases same

theorem ranked_rf_endpoints {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) : (rankedGraph p e).rfEndpoints := by
  intro byte source read edge
  refine ⟨edge.2,?_⟩
  rw [edge.1]
  exact ranked_selected_source_exists p e byte read

theorem ranked_co_endpoints {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) : (rankedGraph p e).coEndpoints := by
  intro byte source target edge
  change rankedCo p e byte source target at edge
  cases source with
  | initial=>
    cases target with
    | initial=>cases edge
    | event write=>exact ⟨⟨launch.initial byte,rfl⟩,edge⟩
  | event first=>
    cases target with
    | initial=>cases edge
    | event second=>exact ⟨edge.1,edge.2.1⟩

theorem ranked_read_source_law {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (rankedGraph p e).toByteGraph.ReadSourceLaw po cause := by
  intro read byte actual _
  refine ⟨rankedSelectedSource p e byte read,ranked_selected_source_exists p e byte read,⟨rfl,actual⟩,?_⟩
  intro other edge
  exact edge.1

theorem ranked_rf_key_forward {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (write read : Nat)
    (edge : (rankedGraph p e).rf byte (.event write) read) :
    witnessEventKey p e write<witnessEventKey p e read := by
  have eligible:=ranked_selected_event_eligible p e byte read write edge.1.symm
  exact ((eligible_writes_spec p e byte read write).mp eligible).2.2

theorem ranked_coherence_structure {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) : (rankedGraph p e).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,ranked_co_endpoints p e,?_⟩
  · intro byte source edge
    cases source with
    | initial=>cases edge
    | event write=>exact Nat.lt_irrefl _ edge.2.2
  · intro byte source middle target first second
    change rankedCo p e byte source middle at first
    change rankedCo p e byte middle target at second
    change rankedCo p e byte source target
    cases source with
    | initial=>
      cases middle with
      | initial=>cases first
      | event mid=>
        cases target with
        | initial=>cases second
        | event last=>exact second.2.1
    | event start=>
      cases middle with
      | initial=>cases first
      | event mid=>
        cases target with
        | initial=>cases second
        | event last=>exact ⟨first.1,second.2.1,Nat.lt_trans first.2.2 second.2.2⟩
  · intro byte write value written
    exact ⟨value,written⟩

#print axioms ranked_selected_source_exists
#print axioms ranked_rf_endpoints
#print axioms ranked_co_endpoints
#print axioms ranked_read_source_law
#print axioms ranked_coherence_structure
end AmpereTiledMatmul.Witness
