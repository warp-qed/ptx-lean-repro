import Kernels.AmpereTiledMatmul.NativeWitnessProgramMemoryFrameProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
include extension

theorem original_core_length_le :
    (coreEvents p profile initial a b pre larger).length≤(Witness.observed p profile initial a b pre).events.length := by
  rw [original_and_current_core_eq p profile initial a b pre larger extension]
  exact core_length_le_observed p profile initial a b pre (memory p)
    (observationDomain p initial a b pre) (Witness.finalByte p initial a b)

theorem program_keys_lt_iff (first second : Nat)
    (firstBound : first<(coreEvents p profile initial a b pre larger).length)
    (secondBound : second<(coreEvents p profile initial a b pre larger).length) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) first<
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) second ↔
    witnessEventKey p (Witness.observed p profile initial a b pre) first<
      witnessEventKey p (Witness.observed p profile initial a b pre) second := by
  have currentLength:=core_length_le_observed p profile initial a b pre larger domain bytes
  have originalLength:=original_core_length_le p profile initial a b pre larger extension
  unfold witnessEventKey
  rw [core_event_lookup p profile initial a b pre larger domain bytes first firstBound,
    core_event_lookup p profile initial a b pre larger domain bytes second secondBound,
    original_core_event_lookup p profile initial a b pre larger extension first firstBound,
    original_core_event_lookup p profile initial a b pre larger extension second secondBound]
  exact ranked_key_lt_stride_invariant _ _ _ _ first second (by omega) (by omega) (by omega) (by omega)

theorem program_keys_le_iff (first second : Nat)
    (firstBound : first<(coreEvents p profile initial a b pre larger).length)
    (secondBound : second<(coreEvents p profile initial a b pre larger).length) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) first≤
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) second ↔
    witnessEventKey p (Witness.observed p profile initial a b pre) first≤
      witnessEventKey p (Witness.observed p profile initial a b pre) second := by
  have reversed:=not_congr (program_keys_lt_iff p profile initial a b pre larger extension domain bytes second first secondBound firstBound)
  simpa only [Nat.not_lt] using reversed

/-- Program reads have exactly the same eligible actual write set. Neither
new Observer payloads nor larger list length changes the source ordering. -/
theorem program_eligible_writes_eq (byte : PhysicalByte) (read : Nat)
    (readBound : read<(coreEvents p profile initial a b pre larger).length) :
    eligibleWrites p (observed p profile initial a b pre larger domain bytes) byte read=
      eligibleWrites p (Witness.observed p profile initial a b pre) byte read := by
  classical
  apply Finset.ext
  intro write
  constructor
  · intro member
    obtain ⟨_,⟨value,written⟩,before⟩:=(eligible_writes_spec p _ byte read write).mp member
    obtain ⟨writeBound,_⟩:=observed_write_in_core p profile initial a b pre larger domain bytes write byte value written
    have oldWrite:=(observed_writes_original_iff p profile initial a b pre larger extension domain bytes write byte value).mp written
    exact (eligible_writes_spec p _ byte read write).mpr
      ⟨write_event_id_bound (witnessBaseGraph (Witness.observed p profile initial a b pre)) write byte value oldWrite,
        ⟨value,oldWrite⟩,(program_keys_lt_iff p profile initial a b pre larger extension domain bytes write read writeBound readBound).mp before⟩
  · intro member
    obtain ⟨_,⟨value,written⟩,before⟩:=(eligible_writes_spec p _ byte read write).mp member
    have oldInventory:=observed_write_in_core p profile initial a b pre (memory p)
      (observationDomain p initial a b pre) (Witness.finalByte p initial a b) write byte value written
    have writeBound : write<(coreEvents p profile initial a b pre larger).length:=by
      rw [original_and_current_core_eq p profile initial a b pre larger extension]
      exact oldInventory.1
    have currentWrite:=(observed_writes_original_iff p profile initial a b pre larger extension domain bytes write byte value).mpr written
    exact (eligible_writes_spec p _ byte read write).mpr
      ⟨write_event_id_bound (witnessBaseGraph (observed p profile initial a b pre larger domain bytes)) write byte value currentWrite,
        ⟨value,currentWrite⟩,(program_keys_lt_iff p profile initial a b pre larger extension domain bytes write read writeBound readBound).mpr before⟩

/-- Uniqueness of maximal finite keys identifies the actual program read's
rf source across the two full graphs. This does not transport Consistent. -/
theorem program_selected_source_eq (byte : PhysicalByte) (read : Nat)
    (readBound : read<(coreEvents p profile initial a b pre larger).length) :
    rankedSelectedSource p (observed p profile initial a b pre larger domain bytes) byte read=
      rankedSelectedSource p (Witness.observed p profile initial a b pre) byte read := by
  classical
  let current:=observed p profile initial a b pre larger domain bytes
  let original:=Witness.observed p profile initial a b pre
  have sameEligible : eligibleWrites p current byte read=eligibleWrites p original byte read:=
    program_eligible_writes_eq p profile initial a b pre larger extension domain bytes byte read readBound
  change rankedSelectedSource p current byte read=rankedSelectedSource p original byte read
  cases currentSource : rankedSelectedSource p current byte read with
  | initial=>
    cases originalSource : rankedSelectedSource p original byte read with
    | initial=>rfl
    | event old=>
      have oldEligible:=ranked_selected_event_eligible p original byte read old originalSource
      have member : old∈eligibleWrites p current byte read:=by rw [sameEligible];exact oldEligible
      exact False.elim (ranked_initial_no_eligible p current byte read currentSource old member)
  | event actual=>
    have currentEligible:=ranked_selected_event_eligible p current byte read actual currentSource
    have actualOld : actual∈eligibleWrites p original byte read:=by rw [←sameEligible];exact currentEligible
    cases originalSource : rankedSelectedSource p original byte read with
    | initial=>
      exact False.elim (ranked_initial_no_eligible p original byte read originalSource actual actualOld)
    | event old=>
      have oldEligible:=ranked_selected_event_eligible p original byte read old originalSource
      have oldCurrent : old∈eligibleWrites p current byte read:=by rw [sameEligible];exact oldEligible
      obtain ⟨actualFull,⟨actualValue,actualWrite⟩,_⟩:=(eligible_writes_spec p current byte read actual).mp currentEligible
      obtain ⟨oldFull,⟨oldValue,oldWrite⟩,_⟩:=(eligible_writes_spec p current byte read old).mp oldCurrent
      have actualBound:=(observed_write_in_core p profile initial a b pre larger domain bytes actual byte actualValue actualWrite).1
      have oldBound:=(observed_write_in_core p profile initial a b pre larger domain bytes old byte oldValue oldWrite).1
      have less:=ranked_selected_event_latest p current byte read actual old currentSource oldCurrent
      have reverse:=ranked_selected_event_latest p original byte read old actual originalSource actualOld
      have currentReverse:=(program_keys_le_iff p profile initial a b pre larger extension domain bytes actual old actualBound oldBound).mpr reverse
      have same:=witness_key_injective p current actual old actualFull oldFull (Nat.le_antisymm currentReverse less)
      exact congrArg WriteSource.event same

end
#print axioms program_eligible_writes_eq
#print axioms program_selected_source_eq
end AmpereTiledMatmul.NativeWitness
