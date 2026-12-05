import Kernels.AmpereTiledMatmul.CopyIdentityCompletionProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every actual copy/ldmatrix pair in one CTA is ordered in the unified
base. Earlier-or-same writes publish; later writes follow buffer reuse. -/
theorem classified_shared_write_read_base_order (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (writer reader : ThreadCoord (geometry p))
    (writerActive : tileInactive p writer p.m p.n=false)
    (readerActive : tileInactive p reader p.m p.n=false)
    (sameCTA : ((geometry p).threadId writer).cta=((geometry p).threadId reader).cta)
    (writeSlice readSlice : Nat) (writeBefore : writeSlice<p.k.toNat/16) (readBefore : readSlice<p.k.toNat/16)
    (writeB readB : Bool) (write read : Nat) (writeEvent readEvent : Event SymbolicByte)
    (writeAccess readAccess : MemoryAccess SymbolicByte)
    (written : (w.graph e).event? write=some writeEvent)
    (reading : (w.graph e).event? read=some readEvent)
    (writeClass : SharedCopyWriteAt p writer writeB
      (75+15*writeSlice+(if writeB then 4 else 3)) writeEvent writeAccess)
    (readClass : SharedReadAt p reader
      (75+15*readSlice+(if readB then 9 else 8)) readEvent readAccess) :
    w.base e write read ∨ w.base e read write := by
  obtain ⟨wait,completed,waited⟩:=consistent_classified_copy_completed p profile initial a b pre e consistent complete
    w constraints writer writerActive writeSlice writeBefore writeB write writeEvent writeAccess written writeClass
  obtain ⟨_,_,slot,phase,readOrigin⟩:=readClass
  let readPoint : ProgramPoint:=⟨(geometry p).threadId reader,
    75+15*readSlice+(if readB then 9 else 8),slot,phase⟩
  have readPointHere : (w.graph e).programPoint read=some readPoint:=
    (w.graph e).program_point_of_event read readEvent readPoint reading readOrigin
  by_cases earlier : writeSlice≤readSlice
  · apply Or.inl
    apply consistent_slice_copy_publication_base p profile initial a b pre e consistent complete w constraints
      writer reader writerActive readerActive sameCTA writeSlice writeBefore write wait read readPoint
      completed waited readPointHere rfl
    dsimp only [readPoint]
    cases readB <;> simp only [Bool.false_eq_true,reduceIte] <;> omega
  · obtain ⟨issue,issuePoint,issueHere,issueOwner,issueClock,issueEffect⟩:=
      completed_copy_actual_issue (w.graph e) constraints.asyncIdentities write wait writeEvent
        ((geometry p).threadId writer) (75+15*writeSlice+(if writeB then 4 else 3))
        written writeClass.1 completed
    apply Or.inr
    apply consistent_slice_shared_reuse_base p profile initial a b pre e consistent complete w constraints
      reader writer readerActive writerActive sameCTA.symm readSlice readBefore read issue write readPoint issuePoint
      readPointHere rfl _ issueHere issueOwner _ issueEffect
    · dsimp only [readPoint]
      cases readB <;> simp only [Bool.false_eq_true,reduceIte] <;> omega
    · rw [issueClock]
      cases writeB <;> simp only [Bool.false_eq_true,reduceIte] <;> omega

/-- Byte/proxy causality for the classified pair still requires actual
same-address physical endpoints; it is derived from the unified base above. -/
theorem classified_shared_byte_cause_of_base_order (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (write read : Nat) (byte : PhysicalByte) (address : ByteAddress)
    (ordered : w.base e write read ∨ w.base e read write)
    (written : (w.graph e).accessesAddress write address byte)
    (reading : (w.graph e).accessesAddress read address byte)
    (writeProxy : (w.graph e).memoryProxy write .generic)
    (readProxy : (w.graph e).memoryProxy read .generic) :
    w.cause e byte write read ∨ w.cause e byte read write := by
  rcases ordered with before | after
  · exact Or.inl (published_shared_byte_cause p profile initial e w write read byte address
      before written reading writeProxy readProxy)
  · exact Or.inr (published_shared_byte_cause p profile initial e w read write byte address
      after reading written readProxy writeProxy)

#print axioms classified_shared_write_read_base_order
#print axioms classified_shared_byte_cause_of_base_order
end AmpereTiledMatmul.Verification
