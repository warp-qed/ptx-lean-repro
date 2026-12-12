import Kernels.AmpereTiledMatmul.NativeSharedWriteByteOrderingFrameProof
import Kernels.AmpereTiledMatmul.NativeSharedRaceUniformityFrameProof
import Kernels.AmpereTiledMatmul.SharedWriteNoRaceProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- All actual shared write/write races are excluded by real producer
identity and actual per-byte ordering,not by an extra no-race Pre. -/
theorem classified_writes_equal_or_cause (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (firstSlice secondSlice : Nat) (firstBefore : firstSlice<p.k.toNat/16) (secondBefore : secondSlice<p.k.toNat/16)
    (firstB secondB : Bool) (firstId secondId : Nat) (firstEvent secondEvent : Event SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph e).event? firstId=some firstEvent)
    (secondHere : (w.graph e).event? secondId=some secondEvent)
    (firstClass : SharedCopyWriteAt p first firstB (75+15*firstSlice+(if firstB then 4 else 3)) firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second secondB (75+15*secondSlice+(if secondB then 4 else 3)) secondEvent secondAccess)
    (overlap : (w.graph e).toByteGraph.virtualOverlap firstId secondId)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstPhysical : firstAccess.atPhysical larger.layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical larger.layout byte secondValue) :
    firstId=secondId ∨ w.cause e byte firstId secondId ∨ w.cause e byte secondId firstId := by
  cases firstB <;> cases secondB
  · exact classified_same_kind_writes_equal_or_cause p profile initial a b pre larger extension e complete w constraints
      first second firstActive secondActive firstSlice secondSlice firstBefore secondBefore false
      firstId secondId firstEvent secondEvent firstAccess secondAccess firstHere secondHere firstClass secondClass
      overlap byte firstValue secondValue firstPhysical secondPhysical
  · exact False.elim (classified_A_B_no_virtual_overlap p (w.graph e) first second pre.fullWarps.2 _ _
      firstId secondId firstEvent secondEvent firstAccess secondAccess firstHere secondHere firstClass secondClass overlap)
  · have reverseOverlap : (w.graph e).toByteGraph.virtualOverlap secondId firstId := by
      obtain ⟨x,y,l,r,hx,hy,hl,hr,hov⟩:=overlap
      exact ⟨y,x,r,l,hy,hx,hr,hl,Footprint.overlap_symm hov⟩
    exact False.elim (classified_A_B_no_virtual_overlap p (w.graph e) second first pre.fullWarps.2 _ _
      secondId firstId secondEvent firstEvent secondAccess firstAccess secondHere firstHere secondClass firstClass reverseOverlap)
  · exact classified_same_kind_writes_equal_or_cause p profile initial a b pre larger extension e complete w constraints
      first second firstActive secondActive firstSlice secondSlice firstBefore secondBefore true
      firstId secondId firstEvent secondEvent firstAccess secondAccess firstHere secondHere firstClass secondClass
      overlap byte firstValue secondValue firstPhysical secondPhysical

/-- Actual shared copy writes cannot race with another actual shared copy write.
This excludes the write/write source of taint; it does not replace the global
mixed-size applicability guard or add a race-freedom precondition. -/
theorem graph_shared_writes_no_race (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : Nat) (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte) (cta : CTAId)
    (firstHere : (w.graph e).memory? first=some firstOperation)
    (secondHere : (w.graph e).memory? second=some secondOperation)
    (firstWritten : firstOperation.write=some firstAccess)
    (secondWritten : secondOperation.write=some secondAccess)
    (firstShared : firstAccess.footprint.space=.shared cta)
    (secondShared : secondAccess.footprint.space=.shared cta) :
    ¬(w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) first second := by
  obtain ⟨firstThread,firstEvent,firstSlice,_,firstActive,firstBound,firstEventHere,firstClass⟩:=
    graph_shared_write_source p profile initial a b pre larger extension e complete w constraints
      first firstOperation firstAccess cta firstHere firstWritten firstShared
  obtain ⟨secondThread,secondEvent,secondSlice,_,secondActive,secondBound,secondEventHere,secondClass⟩:=
    graph_shared_write_source p profile initial a b pre larger extension e complete w constraints
      second secondOperation secondAccess cta secondHere secondWritten secondShared
  have firstCanonical : (w.graph e).memory? first=some
      ⟨.gpuThread ((geometry p).threadId firstThread),.store,⟨.weak,none,.generic⟩,none,some firstAccess⟩ := by
    rcases firstClass with h | h
    · exact classified_copy_memory p (w.graph e) firstThread false _ first firstEvent firstAccess firstEventHere h
    · exact classified_copy_memory p (w.graph e) firstThread true _ first firstEvent firstAccess firstEventHere h
  have secondCanonical : (w.graph e).memory? second=some
      ⟨.gpuThread ((geometry p).threadId secondThread),.store,⟨.weak,none,.generic⟩,none,some secondAccess⟩ := by
    rcases secondClass with h | h
    · exact classified_copy_memory p (w.graph e) secondThread false _ second secondEvent secondAccess secondEventHere h
    · exact classified_copy_memory p (w.graph e) secondThread true _ second secondEvent secondAccess secondEventHere h
  rintro ⟨byte,conflict,noForward,noBackward,_⟩
  have both : ∃ firstValue secondValue,
      (w.graph e).toByteGraph.writes first byte firstValue ∧
      (w.graph e).toByteGraph.writes second byte secondValue := by
    rcases conflict.2.2 with ⟨⟨v,hv⟩,(⟨u,hu⟩ | ⟨u,hu⟩)⟩ | ⟨⟨v,hv⟩,⟨u,hu⟩⟩
    · exact False.elim (weak_store_has_no_read (w.graph e) second _ secondAccess secondCanonical byte u hu)
    · exact ⟨v,u,hv,hu⟩
    · exact False.elim (weak_store_has_no_read (w.graph e) first _ firstAccess firstCanonical byte v hv)
  obtain ⟨firstValue,secondValue,firstByte,secondByte⟩:=both
  have firstPhysical : firstAccess.atPhysical larger.layout byte firstValue :=
    weak_store_byte_physical (w.graph e) first _ firstAccess firstCanonical byte firstValue firstByte
  have secondPhysical : secondAccess.atPhysical larger.layout byte secondValue :=
    weak_store_byte_physical (w.graph e) second _ secondAccess secondCanonical byte secondValue secondByte
  have ordered : first=second ∨ w.cause e byte first second ∨ w.cause e byte second first := by
    rcases firstClass with firstClass | firstClass <;> rcases secondClass with secondClass | secondClass
    all_goals first
      | exact classified_writes_equal_or_cause p profile initial a b pre larger extension e complete w constraints
          firstThread secondThread firstActive secondActive firstSlice secondSlice firstBound secondBound false false
          first second firstEvent secondEvent firstAccess secondAccess firstEventHere secondEventHere firstClass secondClass
          conflict.2.1 byte firstValue secondValue firstPhysical secondPhysical
      | exact classified_writes_equal_or_cause p profile initial a b pre larger extension e complete w constraints
          firstThread secondThread firstActive secondActive firstSlice secondSlice firstBound secondBound false true
          first second firstEvent secondEvent firstAccess secondAccess firstEventHere secondEventHere firstClass secondClass
          conflict.2.1 byte firstValue secondValue firstPhysical secondPhysical
      | exact classified_writes_equal_or_cause p profile initial a b pre larger extension e complete w constraints
          firstThread secondThread firstActive secondActive firstSlice secondSlice firstBound secondBound true false
          first second firstEvent secondEvent firstAccess secondAccess firstEventHere secondEventHere firstClass secondClass
          conflict.2.1 byte firstValue secondValue firstPhysical secondPhysical
      | exact classified_writes_equal_or_cause p profile initial a b pre larger extension e complete w constraints
          firstThread secondThread firstActive secondActive firstSlice secondSlice firstBound secondBound true true
          first second firstEvent secondEvent firstAccess secondAccess firstEventHere secondEventHere firstClass secondClass
          conflict.2.1 byte firstValue secondValue firstPhysical secondPhysical
  rcases ordered with same | forward | backward
  · exact conflict.1 same
  · exact noForward forward
  · exact noBackward backward

#print axioms graph_shared_writes_no_race
end AmpereTiledMatmul.NativeFrame
