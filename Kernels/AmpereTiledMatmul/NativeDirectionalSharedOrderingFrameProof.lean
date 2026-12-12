import Frontend.NativePhysicalByteFrameRules
import Kernels.AmpereTiledMatmul.NativeSharedUntaintedFrameProof
import Kernels.AmpereTiledMatmul.DirectionalSharedOrderingProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Actual publication/reuse order is directional. Original covered-byte
facts are transported forward to the actual enlarged graph; no reverse
allocation fact or whole-graph consistency projection is assumed. -/
theorem classified_shared_write_read_base_directed (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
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
    (writeSlice≤readSlice → w.base e write read) ∧ (readSlice<writeSlice → w.base e read write) := by
  obtain ⟨wait,completed,waited⟩:=classified_copy_completed p profile initial a b pre larger extension e complete
    w constraints writer writerActive writeSlice writeBefore writeB write writeEvent writeAccess written writeClass
  obtain ⟨_,_,slot,phase,readOrigin⟩:=readClass
  let readPoint : ProgramPoint:=⟨(geometry p).threadId reader,
    75+15*readSlice+(if readB then 9 else 8),slot,phase⟩
  have readPointHere : (w.graph e).programPoint read=some readPoint:=
    (w.graph e).program_point_of_event read readEvent readPoint reading readOrigin
  constructor
  · intro earlier
    apply slice_copy_publication_base p profile initial a b pre larger extension e complete w constraints
      writer reader writerActive readerActive sameCTA writeSlice writeBefore write wait read readPoint
      completed waited readPointHere rfl
    dsimp only [readPoint]
    cases readB <;> simp only [Bool.false_eq_true,reduceIte] <;> omega
  · intro earlier
    obtain ⟨issue,issuePoint,issueHere,issueOwner,issueClock,issueEffect⟩:=
      completed_copy_actual_issue (w.graph e) constraints.asyncIdentities write wait writeEvent
        ((geometry p).threadId writer) (75+15*writeSlice+(if writeB then 4 else 3))
        written writeClass.1 completed
    apply slice_shared_reuse_base p profile initial a b pre larger extension e complete w constraints
      reader writer readerActive writerActive sameCTA.symm readSlice readBefore read issue write readPoint issuePoint
      readPointHere rfl _ issueHere issueOwner _ issueEffect
    · dsimp only [readPoint]
      cases readB <;> simp only [Bool.false_eq_true,reduceIte] <;> omega
    · rw [issueClock]
      cases writeB <;> simp only [Bool.false_eq_true,reduceIte] <;> omega


theorem shared_byte_cause_of_base (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : Nat) (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte) (cta : CTAId)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstHere : (w.graph e).memory? first=some firstOperation)
    (secondHere : (w.graph e).memory? second=some secondOperation)
    (firstSelected : firstOperation.read=some firstAccess ∨ firstOperation.write=some firstAccess)
    (secondSelected : secondOperation.read=some secondAccess ∨ secondOperation.write=some secondAccess)
    (firstSpace : firstAccess.footprint.space=.shared cta)
    (secondSpace : secondAccess.footprint.space=.shared cta)
    (firstPhysical : firstAccess.atPhysical (memory p).layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical (memory p).layout byte secondValue)
    (firstProxy : firstOperation.attributes.proxy=.generic)
    (secondProxy : secondOperation.attributes.proxy=.generic)
    (ordered : w.base e first second) : w.cause e byte first second := by
  obtain ⟨address,firstEndpoint,secondEndpoint⟩:=shared_accesses_common_address p profile initial a b pre larger extension e complete w constraints
    first second firstOperation secondOperation firstAccess secondAccess cta byte firstValue secondValue
    firstHere secondHere firstSelected secondSelected firstSpace secondSpace
    (extension.physical_forward firstAccess byte firstValue firstPhysical)
    (extension.physical_forward secondAccess byte secondValue secondPhysical)
  exact published_shared_byte_cause p profile initial larger e w first second byte address ordered
    firstEndpoint secondEndpoint ⟨firstOperation,firstHere,firstProxy⟩ ⟨secondOperation,secondHere,secondProxy⟩

#print axioms classified_shared_write_read_base_directed
#print axioms shared_byte_cause_of_base
end AmpereTiledMatmul.NativeFrame
