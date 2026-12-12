import Kernels.AmpereTiledMatmul.NativeWitnessCopyCompletionFrameProof
import Kernels.AmpereTiledMatmul.NativeWitnessWriteAccessFrameProof
import Kernels.AmpereTiledMatmul.NativeSharedWriteByteOrderingFrameProof
import Kernels.AmpereTiledMatmul.WitnessWriteRaceProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem positive_same_kind_writes_equal_or_cause (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte) (w : ConsistencyWitness)
    (firstThread secondThread : ThreadCoord (geometry p))
    (firstActive : tileInactive p firstThread p.m p.n=false)
    (secondActive : tileInactive p secondThread p.m p.n=false)
    (firstSlice secondSlice : Fin (p.k.toNat/16)) (isB : Bool) (first second : Nat)
    (firstEvent secondEvent : Event SymbolicByte) (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph (observed p profile initial a b pre larger domain bytes)).event? first=some firstEvent)
    (secondHere : (w.graph (observed p profile initial a b pre larger domain bytes)).event? second=some secondEvent)
    (firstClass : SharedCopyWriteAt p firstThread isB
      ((if isB then 79 else 78)+15*firstSlice.val) firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p secondThread isB
      ((if isB then 79 else 78)+15*secondSlice.val) secondEvent secondAccess)
    (overlap : (w.graph (observed p profile initial a b pre larger domain bytes)).toByteGraph.virtualOverlap first second)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstPhysical : firstAccess.atPhysical (memory p).layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical (memory p).layout byte secondValue) :
    first=second ∨ w.cause (observed p profile initial a b pre larger domain bytes) byte first second ∨
      w.cause (observed p profile initial a b pre larger domain bytes) byte second first := by
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=w.graph e
  have footprints:=NativeFrame.classified_copy_overlap_footprints p (w.graph e) firstThread secondThread
    isB isB _ _ first second firstEvent secondEvent firstAccess secondAccess firstHere secondHere firstClass secondClass overlap
  have sameThread:=same_kind_copy_overlap_same_thread p firstThread secondThread pre.fullWarps.2
    isB _ _ firstEvent secondEvent firstAccess secondAccess firstClass secondClass footprints
  subst secondThread
  let c : ActiveInput p:=⟨initial,a,b,pre,firstThread,firstActive⟩
  by_cases sameSlice : firstSlice=secondSlice
  · subst secondSlice
    have unique : g.uniqueAsyncOrigins:=actual_async_origins p profile initial a b pre larger extension domain bytes w.rf w.co w.sc
    exact Or.inl (g.async_origin_identity_is_unique unique first second firstEvent secondEvent
      ((geometry p).threadId firstThread) _ 0 1 firstHere secondHere firstClass.1 secondClass.1)
  · have sliceDifferent : firstSlice.val≠secondSlice.val:=by
      intro same;exact sameSlice (Fin.ext same)
    have ordered : w.base e first second ∨ w.base e second first:=by
      rcases Nat.lt_or_gt_of_ne sliceDifferent with before|after
      · exact Or.inl (same_thread_copy_writes_base p profile c larger extension domain bytes w firstSlice secondSlice before isB isB
          first second firstEvent secondEvent firstAccess secondAccess firstHere secondHere firstClass secondClass)
      · exact Or.inr (same_thread_copy_writes_base p profile c larger extension domain bytes w secondSlice firstSlice after isB isB
          second first secondEvent firstEvent secondAccess firstAccess secondHere firstHere secondClass firstClass)
    have firstMemory:=NativeFrame.classified_copy_memory p (w.graph e) firstThread isB _ first
      firstEvent firstAccess firstHere firstClass
    have secondMemory:=NativeFrame.classified_copy_memory p (w.graph e) firstThread isB _ second
      secondEvent secondAccess secondHere secondClass
    exact Or.inr (shared_byte_cause_of_ordered_accesses p profile initial a b pre larger extension domain bytes w first second _ _
      firstAccess secondAccess ((geometry p).threadId firstThread).cta byte firstValue secondValue
      firstMemory secondMemory (Or.inr rfl) (Or.inr rfl) firstClass.2.2.1 secondClass.2.2.1
      firstPhysical secondPhysical rfl rfl ordered)

/-- Every pair of real writes to an overlapping byte is identical or
causally ordered in the actual graph. This does not assume any race-free Pre. -/
theorem positive_writes_equal_or_cause (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte) (w : ConsistencyWitness)
    (first second : Nat) (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstWrite : (w.graph (observed p profile initial a b pre larger domain bytes)).toByteGraph.writes first byte firstValue)
    (secondWrite : (w.graph (observed p profile initial a b pre larger domain bytes)).toByteGraph.writes second byte secondValue)
    (overlap : (w.graph (observed p profile initial a b pre larger domain bytes)).toByteGraph.virtualOverlap first second) :
    first=second ∨ w.cause (observed p profile initial a b pre larger domain bytes) byte first second ∨
      w.cause (observed p profile initial a b pre larger domain bytes) byte second first := by
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=w.graph e
  obtain ⟨firstThread,firstActive,firstEvent,firstAccess,firstHere,firstClass,firstPhysical⟩:=
    graph_positive_written_byte p profile initial a b pre larger extension domain bytes w first byte firstValue firstWrite
  obtain ⟨secondThread,secondActive,secondEvent,secondAccess,secondHere,secondClass,secondPhysical⟩:=
    graph_positive_written_byte p profile initial a b pre larger extension domain bytes w second byte secondValue secondWrite
  rcases firstClass with ⟨firstSlice,firstB,firstClass⟩|⟨i,firstEventEq,firstAccessEq⟩
  · rcases secondClass with ⟨secondSlice,secondB,secondClass⟩|⟨j,_,secondAccessEq⟩
    · cases firstB <;> cases secondB
      · exact positive_same_kind_writes_equal_or_cause p profile initial a b pre larger extension domain bytes w firstThread secondThread
          firstActive secondActive firstSlice secondSlice false first second firstEvent secondEvent firstAccess secondAccess
          firstHere secondHere firstClass secondClass overlap byte firstValue secondValue firstPhysical secondPhysical
      · exact False.elim (NativeFrame.classified_A_B_no_virtual_overlap p (w.graph e) firstThread secondThread
          pre.fullWarps.2 _ _ first second firstEvent secondEvent firstAccess secondAccess
          firstHere secondHere firstClass secondClass overlap)
      · have reverse : g.toByteGraph.virtualOverlap second first:=by
          obtain ⟨x,y,left,right,hx,hy,hl,hr,overlapping⟩:=overlap
          exact ⟨y,x,right,left,hy,hx,hr,hl,Footprint.overlap_symm overlapping⟩
        exact False.elim (NativeFrame.classified_A_B_no_virtual_overlap p (w.graph e) secondThread firstThread
          pre.fullWarps.2 _ _ second first secondEvent firstEvent secondAccess firstAccess
          secondHere firstHere secondClass firstClass reverse)
      · exact positive_same_kind_writes_equal_or_cause p profile initial a b pre larger extension domain bytes w firstThread secondThread
          firstActive secondActive firstSlice secondSlice true first second firstEvent secondEvent firstAccess secondAccess
          firstHere secondHere firstClass secondClass overlap byte firstValue secondValue firstPhysical secondPhysical
    · have sharedAllocation:=positive_copy_physical_allocation p ⟨initial,a,b,pre,firstThread,firstActive⟩
        firstSlice firstB firstEvent firstAccess firstClass byte firstValue firstPhysical
      rw [secondAccessEq] at secondPhysical
      obtain ⟨_,byteEq,_⟩:=output_access_physical_byte p ⟨initial,a,b,pre,secondThread,secondActive⟩
        j byte secondValue secondPhysical
      have allocation:=congrArg PhysicalByte.allocation byteEq
      dsimp only at allocation
      omega
  · rcases secondClass with ⟨secondSlice,secondB,secondClass⟩|⟨j,secondEventEq,secondAccessEq⟩
    · have sharedAllocation:=positive_copy_physical_allocation p ⟨initial,a,b,pre,secondThread,secondActive⟩
        secondSlice secondB secondEvent secondAccess secondClass byte secondValue secondPhysical
      rw [firstAccessEq] at firstPhysical
      obtain ⟨_,byteEq,_⟩:=output_access_physical_byte p ⟨initial,a,b,pre,firstThread,firstActive⟩
        i byte firstValue firstPhysical
      have allocation:=congrArg PhysicalByte.allocation byteEq
      dsimp only at allocation
      omega
    · rw [firstAccessEq] at firstPhysical
      rw [secondAccessEq] at secondPhysical
      obtain ⟨sameThread,sameIndex⟩:=output_same_byte_owner p initial a b pre
        firstThread secondThread firstActive secondActive i j byte firstValue secondValue firstPhysical secondPhysical
      subst secondThread
      subst j
      have firstOrigin : firstEvent.origin=.program
          ⟨(geometry p).threadId firstThread,92+15*(p.k.toNat/16)+i.val,0,0⟩:=by rw [firstEventEq]
      have secondOrigin : secondEvent.origin=.program
          ⟨(geometry p).threadId firstThread,92+15*(p.k.toNat/16)+i.val,0,0⟩:=by rw [secondEventEq]
      have firstPoint:=program_point_of_origin g first firstEvent _ firstHere firstOrigin
      have secondPoint:=program_point_of_origin g second secondEvent _ secondHere secondOrigin
      have unique : g.uniqueProgramPoints:=actual_program_points p profile initial a b pre larger extension domain bytes w.rf w.co w.sc
      exact Or.inl (unique first second _ firstPoint secondPoint)

theorem actual_ranked_coherence_races (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte) :
    let e:=observed p profile initial a b pre larger domain bytes
    (rankedGraph p e).toByteGraph.CoherenceRaceFreedom (rankedGraph p e).po ((rankedWitness p e).cause e) := by
  dsimp only
  let e:=observed p profile initial a b pre larger domain bytes
  intro byte first second race
  have noBoth (firstValue secondValue : SymbolicByte)
      (firstWrite : (rankedGraph p e).toByteGraph.writes first byte firstValue)
      (secondWrite : (rankedGraph p e).toByteGraph.writes second byte secondValue) : False:=by
    rcases positive_writes_equal_or_cause p profile initial a b pre larger extension domain bytes (rankedWitness p e)
        first second byte firstValue secondValue firstWrite secondWrite race.1.2.1 with same|forward|backward
    · exact race.1.1 same
    · exact race.2.1 forward
    · exact race.2.2.1 backward
  constructor
  · intro edge
    obtain ⟨firstValue,firstWrite⟩:=(ranked_co_endpoints p e byte (.event first) (.event second) edge).1
    obtain ⟨secondValue,secondWrite⟩:=(ranked_co_endpoints p e byte (.event first) (.event second) edge).2
    exact noBoth firstValue secondValue firstWrite secondWrite
  · intro edge
    obtain ⟨secondValue,secondWrite⟩:=(ranked_co_endpoints p e byte (.event second) (.event first) edge).1
    obtain ⟨firstValue,firstWrite⟩:=(ranked_co_endpoints p e byte (.event second) (.event first) edge).2
    exact noBoth firstValue secondValue firstWrite secondWrite

#print axioms positive_writes_equal_or_cause
#print axioms actual_ranked_coherence_races
end AmpereTiledMatmul.NativeWitness
