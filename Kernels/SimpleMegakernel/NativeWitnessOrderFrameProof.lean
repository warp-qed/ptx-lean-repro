import Kernels.SimpleMegakernel.NativeWitnessMemoryFrameProof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

section WitnessCommunicationMore
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (domain : GlobalObservationDomain larger.layout)
    (extension : Source.NativeMemoryExtends (memory p) larger)
include extension
local notation "rwitness" => relationWitness p profile initial pre larger domain
local notation "observation" => witnessObserved p profile initial larger domain
local notation "graph" => witnessGraph p profile initial pre larger domain

theorem witness_rf_event_forward (byte : PhysicalByte) (write read : Nat)
    (h : (graph).rf byte (.event write) read) : write<read := by
  obtain ⟨value,reading⟩ := h.2
  have chosen : WriteSource.event write=selectedSource byte read := h.1
  have bounded : byte.offset<4 := by
    by_contra outside
    simp [selectedSource,outside] at chosen
  have oldChoice : WriteSource.event write=SimpleMegakernel.Unified.selectedSource byte read := by
    simpa only [selectedSource,ite_eq_left bounded] using chosen
  rcases witness_read_position p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc
      read byte value reading with parameter | ⟨allocation,rfl⟩ | ⟨allocation,rfl⟩ | observer
  · simp [SimpleMegakernel.Unified.selectedSource,parameter] at oldChoice
  · simp [SimpleMegakernel.Unified.selectedSource,allocation] at oldChoice
  · simp [SimpleMegakernel.Unified.selectedSource,allocation] at oldChoice
    omega
  · have not5 : read≠5 := by omega
    have not12 : read≠12 := by omega
    by_cases allocation0 : byte.allocation=0
    · simp [SimpleMegakernel.Unified.selectedSource,allocation0,not5,not12] at oldChoice
      omega
    · by_cases allocation1 : byte.allocation=1
      · simp [SimpleMegakernel.Unified.selectedSource,allocation0,allocation1] at oldChoice
        omega
      · by_cases allocation2 : byte.allocation=2
        · simp [SimpleMegakernel.Unified.selectedSource,allocation0,allocation1,allocation2] at oldChoice
          omega
        · simp [SimpleMegakernel.Unified.selectedSource,allocation0,allocation1,allocation2] at oldChoice

theorem witness_co_event_forward (byte : PhysicalByte) (x y : Nat)
    (h : (graph).co byte (.event x) (.event y)) : x<y := by
  obtain ⟨_,rfl,rfl⟩ := witness_co_event_cases byte x y h
  decide

theorem witness_fr_forward (byte : PhysicalByte) (read write : Nat) (different : read≠write)
    (h : (graph).toByteGraph.fr byte read write) : read<write := by
  obtain ⟨source,fromRead,coherence⟩ := h
  obtain ⟨value,reading⟩ := fromRead.2
  obtain ⟨_,written,writing⟩ := witness_co_endpoints p profile initial pre larger domain extension
    byte source (.event write) coherence
  have chosen : source=selectedSource byte read := fromRead.1
  rw [chosen] at coherence
  change witnessCo byte (selectedSource byte read) (.event write) at coherence
  obtain ⟨i,index,writes⟩ := witness_write_cases p profile initial pre larger extension domain
    (rwitness).rf (rwitness).co (rwitness).sc write byte written writing
  have bounded : byte.offset<4 := by rw [index];exact i.isLt
  have ordered : witnessCo byte (SimpleMegakernel.Unified.selectedSource byte read) (.event write) := by
    simpa only [selectedSource,ite_eq_left bounded] using coherence
  rcases witness_read_position p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc
      read byte value reading with parameter | ⟨allocation,rfl⟩ | ⟨allocation,rfl⟩ | observer
  · rcases writes with ⟨other,_,_⟩ | ⟨other,_,_⟩ | ⟨other,_,_⟩ | ⟨other,_,_⟩ <;> omega
  · rcases writes with ⟨other,rfl,_⟩ | ⟨other,rfl,_⟩ | ⟨other,rfl,_⟩ | ⟨other,rfl,_⟩ <;> omega
  · have actual : witnessCo byte (.event 5) (.event write) := by
      simpa [SimpleMegakernel.Unified.selectedSource,allocation] using ordered
    obtain ⟨_,_,last⟩ := witness_co_event_cases byte 5 write actual
    omega
  · have not5 : read≠5 := by omega
    have not12 : read≠12 := by omega
    rcases writes with ⟨allocation,rfl,_⟩ | ⟨allocation,rfl,_⟩ | ⟨allocation,rfl,_⟩ | ⟨allocation,rfl,_⟩
    all_goals simp [SimpleMegakernel.Unified.selectedSource,allocation,not5,not12,
      witnessCo,witnessSourceRank] at ordered

theorem witness_communication_forward (x y : Nat) (h : (graph).toByteGraph.communication x y) : x<y := by
  obtain ⟨byte,hr | hc | ⟨hne,hf⟩⟩:=h
  · exact witness_rf_event_forward p profile initial pre larger domain extension byte x y hr
  · exact witness_co_event_forward p profile initial pre larger domain extension byte x y hc
  · exact witness_fr_forward p profile initial pre larger domain extension byte x y hne hf

theorem witness_sc_per_location : (graph).toByteGraph.SCPerLocation (graph).po := by
  intro slice _ id hpath
  apply Nat.lt_irrefl id
  apply Rel.tc_of_transitive (r:=fun x y : Nat=>x<y) (fun {_ _ _} h k=>Nat.lt_trans h k)
  apply Rel.tc_mono (s:=fun x y : Nat=>x<y) _ hpath
  rintro x y ⟨_,h,_⟩
  rcases h with hpo | ⟨_,hc⟩
  · exact witness_po_forward p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc x y hpo
  · exact witness_communication_forward p profile initial pre larger domain extension x y hc

theorem witness_cause_forward (byte : PhysicalByte) (x y : Nat)
    (h : (graph).wgmmaAwareCause (rwitness).barriers (rwitness).mbarriers byte x y) : x<y := by
  exact ExecutionGraph.PlainEvents.cause_forward (graph)
    (witness_plain_events p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_no_release p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc)
    (fun _ _ h=>h)
    (witness_po_forward p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_completion_forward p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_rf_event_forward p profile initial pre larger domain extension) (rwitness).barriers (rwitness).mbarriers byte x y h

theorem witness_coherence_axiom :
    (graph).toByteGraph.CoherenceAxiom ((rwitness).cause (observation)) := by
  intro x y byte vx vy hx hy hc
  exact witness_co_of_writes_forward p profile initial pre larger domain extension x y byte vx vy hx hy
    (witness_cause_forward p profile initial pre larger domain extension byte x y hc)

theorem witness_read_before_write :
    (graph).toByteGraph.CausalityReadBeforeWrite ((rwitness).cause (observation)) := by
  intro read write byte _ _ hc hrf
  have hf:=witness_cause_forward p profile initial pre larger domain extension byte read write hc
  have hb:=witness_rf_event_forward p profile initial pre larger domain extension byte write read hrf
  omega

theorem witness_write_before_read :
    (graph).toByteGraph.CausalityWriteBeforeRead ((rwitness).cause (observation)) := by
  intro write read byte source value _ _ hc hco hrf
  have hw:=witness_cause_forward p profile initial pre larger domain extension byte write read hc
  have hr:=witness_fr_forward p profile initial pre larger domain extension byte read write (by omega) ⟨source,hrf,hco⟩
  omega

end WitnessCommunicationMore
#print axioms witness_fr_forward
#print axioms witness_sc_per_location
#print axioms witness_cause_forward
#print axioms witness_write_before_read
end SimpleMegakernel.Unified.NativeFrame
