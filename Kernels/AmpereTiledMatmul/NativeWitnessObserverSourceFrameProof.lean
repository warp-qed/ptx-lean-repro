import Kernels.AmpereTiledMatmul.NativeWitnessFinalByteFrameProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (domain : GlobalObservationDomain larger.layout)
    (bytes : PhysicalByte → SymbolicByte)

/-- The selected actual source/value is still a source/value in the FULL
enlarged graph, independently of the explicit Observer payload choice. -/
theorem final_byte_full_source_value (byte : PhysicalByte) :
    (witnessBaseGraph (observed p profile initial a b pre larger domain bytes)).toByteGraph.sourceValue byte
      (selectedProgramSource p profile initial a b pre larger byte)
      (finalByte p profile initial a b pre larger byte) := by
  have source:=final_byte_source_value p profile initial a b pre larger byte
  cases selected : selectedProgramSource p profile initial a b pre larger byte with
  | initial=>
    rw [selected] at source
    exact source
  | event id=>
    rw [selected] at source
    have chosen:=selected_program_write_max p profile initial a b pre larger byte id selected
    have bound:=((written_ids_spec p profile initial a b pre larger byte id).mp chosen.1).1
    exact (core_written_iff p profile initial a b pre larger domain bytes id bound byte _).mp source

/-- If actual prefix writes precede this read's constructive key, the full
ranked rf construction chooses exactly the prefix's selected maximal write.
The key-order premise is proved separately from actual source event ranks;
it is not a Kernel Pre or a substitute consistency rule. -/
theorem ranked_selected_program_source (byte : PhysicalByte) (read : Nat)
    (before : ∀ write∈writtenIds p profile initial a b pre larger byte,
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) write<
        witnessEventKey p (observed p profile initial a b pre larger domain bytes) read) :
    rankedSelectedSource p (observed p profile initial a b pre larger domain bytes) byte read=
      selectedProgramSource p profile initial a b pre larger byte := by
  classical
  let e:=observed p profile initial a b pre larger domain bytes
  have lengthBound : (coreEvents p profile initial a b pre larger).length≤e.events.length:=
    core_length_le_observed p profile initial a b pre larger domain bytes
  cases selected : selectedProgramSource p profile initial a b pre larger byte with
  | initial=>
    apply ranked_selected_initial_of_unwritten p e byte read
    intro id value written
    have actual:=observed_write_in_core p profile initial a b pre larger domain bytes id byte value written
    exact selected_program_initial_no_write p profile initial a b pre larger byte selected id value actual.2
  | event last=>
    obtain ⟨lastMember,maximal⟩:=selected_program_write_max p profile initial a b pre larger byte last selected
    obtain ⟨lastBound,value,lastWritten⟩:=(written_ids_spec p profile initial a b pre larger byte last).mp lastMember
    have lastEligible : last∈eligibleWrites p e byte read:=by
      apply (eligible_writes_spec p e byte read last).mpr
      exact ⟨by omega,⟨value,(core_written_iff p profile initial a b pre larger domain bytes last lastBound byte value).mp lastWritten⟩,
        before last lastMember⟩
    cases actual : rankedSelectedSource p e byte read with
    | initial=>
      exact False.elim (ranked_initial_no_eligible p e byte read actual last lastEligible)
    | event other=>
      have eligible:=ranked_selected_event_eligible p e byte read other actual
      obtain ⟨otherFullBound,⟨otherValue,otherWritten⟩,_⟩:=(eligible_writes_spec p e byte read other).mp eligible
      obtain ⟨otherBound,otherCore⟩:=observed_write_in_core p profile initial a b pre larger domain bytes other byte otherValue otherWritten
      have otherMember : other∈writtenIds p profile initial a b pre larger byte:=
        (written_ids_spec p profile initial a b pre larger byte other).mpr ⟨otherBound,⟨otherValue,otherCore⟩⟩
      have less:=(core_key_le_iff p profile initial a b pre larger domain bytes other last otherBound lastBound).mp
        (maximal other otherMember)
      have reverse:=ranked_selected_event_latest p e byte read other last actual lastEligible
      have same:=witness_key_injective p e other last otherFullBound (by omega) (Nat.le_antisymm less reverse)
      exact congrArg WriteSource.event same

end

/-- Actual selected values for the explicitly constructed full observation
candidate. This is the source/value part of its Observer proof; the complete
memory/protocol conjunction remains to be assembled. -/
theorem ranked_observer_source_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (domain : GlobalObservationDomain larger.layout)
    (byte : PhysicalByte) (read : Nat) (source : WriteSource)
    (before : ∀ write∈writtenIds p profile initial a b pre larger byte,
      witnessEventKey p (observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger)) write<
        witnessEventKey p (observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger)) read)
    (selected : (rankedGraph p (observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger))).rf byte source read) :
    (rankedGraph p (observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger))).toByteGraph.sourceValue
      byte source (finalByte p profile initial a b pre larger byte) := by
  have sourceEq:=selected.1.trans (ranked_selected_program_source p profile initial a b pre larger domain
    (finalByte p profile initial a b pre larger) byte read before)
  rw [sourceEq]
  exact final_byte_full_source_value p profile initial a b pre larger domain (finalByte p profile initial a b pre larger) byte

#print axioms final_byte_full_source_value
#print axioms ranked_selected_program_source
#print axioms ranked_observer_source_value
end AmpereTiledMatmul.NativeWitness
