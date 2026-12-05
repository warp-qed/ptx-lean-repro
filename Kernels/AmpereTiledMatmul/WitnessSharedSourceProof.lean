import Kernels.AmpereTiledMatmul.WitnessCopyProducerProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem ranked_copy_key (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (isB : Bool) (id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).event? id=some event)
    (classified : SharedCopyWriteAt p c.thread isB
      ((if isB then 79 else 78)+15*slice.val) event access) :
    witnessEventKey p (observed p profile c.initial c.a c.b c.pre) id=
      (16*((if isB then 79 else 78)+15*slice.val+1)+2)*
        ((observed p profile c.initial c.a c.b c.pre).events.length+1)+id := by
  let e:=observed p profile c.initial c.a c.b c.pre
  rw [witness_key_asynchronous p e (rankedRf p e) (rankedCo p e) (fun _ _=>False)
    id event ((geometry p).threadId c.thread) _ 0 1 found classified.1]

/-- RF's max-source construction chooses the real current-slice shared
write. Older writes cannot beat it; later writes are not eligible. All
quantified writers are classified from the actual graph. -/
theorem ranked_shared_source_current (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (isB readB : Bool)
    (current read : Nat) (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (point : ProgramPoint) (byte : PhysicalByte) (value : SymbolicByte)
    (currentHere : (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).event? current=some event)
    (currentClass : SharedCopyWriteAt p c.thread isB
      ((if isB then 79 else 78)+15*slice.val) event access)
    (currentPhysical : access.atPhysical (memory p).layout byte value)
    (reader : (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).programPoint read=some point)
    (clock : point.instruction=(if readB then 84 else 83)+15*slice.val)
    (phase : point.phase≤8) :
    rankedSelectedSource p (observed p profile c.initial c.a c.b c.pre) byte read=.event current := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=rankedGraph p e
  let w:=rankedWitness p e
  let key:=witnessEventKey p e
  have currentMemory:=classified_copy_memory p profile c.initial e w c.thread isB _ current
    event access currentHere currentClass
  have currentWrite : g.toByteGraph.writes current byte value:=⟨_,currentMemory,access,rfl,currentPhysical⟩
  have currentBound:=event_id_bound g current event currentHere
  have readBound:=program_event_id_bound g read point reader
  have currentKey:=ranked_copy_key p profile c slice isB current event access currentHere currentClass
  have readKey:=witness_key_program p e (rankedRf p e) (rankedCo p e) (fun _ _=>False) read point reader
  have currentBefore : key current<key read:=by
    change witnessEventKey p e current<witnessEventKey p e read
    rw [currentKey,readKey]
    apply key_block_strict e.events.length current read _ _ currentBound
    rw [clock]
    cases isB <;> cases readB <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have currentEligible:=ranked_write_eligible p e byte read current ⟨value,currentWrite⟩ currentBefore
  cases chosen : rankedSelectedSource p e byte read with
  | initial=>
    exact False.elim (ranked_initial_no_eligible p e byte read chosen current currentEligible)
  | event other=>
    have otherEligible:=ranked_selected_event_eligible p e byte read other chosen
    obtain ⟨otherBound,⟨otherValue,otherWrite⟩,otherBefore⟩:=(eligible_writes_spec p e byte read other).mp otherEligible
    have latest:=ranked_selected_event_latest p e byte read other current chosen currentEligible
    obtain ⟨thread,active,otherEvent,otherAccess,otherHere,otherClass,otherPhysical⟩:=
      graph_positive_written_byte p profile c.initial c.a c.b c.pre w other byte otherValue otherWrite
    rcases otherClass with ⟨otherSlice,otherB,otherClass⟩|⟨i,_,accessEq⟩
    · obtain ⟨sameKind,sameThread⟩:=copies_common_byte_producer p profile c.initial e w c.thread thread
        c.pre.fullWarps.2 isB otherB _ _ current other event otherEvent access otherAccess
        currentHere otherHere currentClass otherClass byte value otherValue currentPhysical otherPhysical
      subst otherB
      subst thread
      have otherKey:=ranked_copy_key p profile c otherSlice isB other otherEvent otherAccess otherHere otherClass
      by_cases sameSlice : otherSlice=slice
      · subst otherSlice
        have unique : g.uniqueAsyncOrigins:=
          observed_async_origins p profile c.initial c.a c.b c.pre (rankedRf p e) (rankedCo p e) (fun _ _=>False)
        have sameId : other=current:=g.async_origin_identity_is_unique unique other current otherEvent event
          ((geometry p).threadId c.thread) _ 0 1 otherHere currentHere otherClass.1 currentClass.1
        exact congrArg WriteSource.event sameId
      · have different : otherSlice.val≠slice.val:=by
          intro equal;exact sameSlice (Fin.ext equal)
        rcases Nat.lt_or_gt_of_ne different with before|after
        · have older : key other<key current:=by
            change witnessEventKey p e other<witnessEventKey p e current
            rw [otherKey,currentKey]
            apply key_block_strict e.events.length other current _ _ otherBound
            cases isB <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
          exact False.elim (Nat.not_lt_of_ge latest older)
        · have future : key read<key other:=by
            change witnessEventKey p e read<witnessEventKey p e other
            rw [readKey,otherKey]
            apply key_block_strict e.events.length read other _ _ readBound
            rw [clock]
            cases isB <;> cases readB <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans future otherBefore))
    · have sharedAllocation:=positive_copy_physical_allocation p c slice isB event access currentClass byte value currentPhysical
      rw [accessEq] at otherPhysical
      obtain ⟨_,byteEq,_⟩:=output_access_physical_byte p ⟨c.initial,c.a,c.b,c.pre,thread,active⟩
        i byte otherValue otherPhysical
      have allocation:=congrArg PhysicalByte.allocation byteEq
      dsimp only at allocation
      omega

#print axioms ranked_shared_source_current
end AmpereTiledMatmul.Witness
