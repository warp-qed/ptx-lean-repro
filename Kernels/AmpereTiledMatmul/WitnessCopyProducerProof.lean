import Kernels.AmpereTiledMatmul.WitnessCurrentCopyProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A real shared byte fixes the copy kind and producing source lane.
Only existing namespace/layout/footprint facts are used. -/
theorem copies_common_byte_producer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (firstThread secondThread : ThreadCoord (geometry p)) (hw : p.warps≤32)
    (firstB secondB : Bool) (firstClock secondClock first second : Nat)
    (firstEvent secondEvent : Event SymbolicByte) (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph e).event? first=some firstEvent)
    (secondHere : (w.graph e).event? second=some secondEvent)
    (firstClass : SharedCopyWriteAt p firstThread firstB firstClock firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p secondThread secondB secondClock secondEvent secondAccess)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstPhysical : firstAccess.atPhysical (memory p).layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical (memory p).layout byte secondValue) :
    firstB=secondB ∧ firstThread=secondThread := by
  have firstMemory:=classified_copy_memory p profile initial e w firstThread firstB firstClock
    first firstEvent firstAccess firstHere firstClass
  have secondMemory:=classified_copy_memory p profile initial e w secondThread secondB secondClock
    second secondEvent secondAccess secondHere secondClass
  have overlap:=shared_common_byte_virtual_overlap p profile initial e w first second _ _
    firstAccess secondAccess ((geometry p).threadId firstThread).cta ((geometry p).threadId secondThread).cta
    byte firstValue secondValue firstMemory secondMemory (Or.inr rfl) (Or.inr rfl)
    firstClass.2.2.1 secondClass.2.2.1 firstPhysical secondPhysical
  have footprints:=classified_copy_overlap_footprints p profile initial e w firstThread secondThread
    firstB secondB firstClock secondClock first second firstEvent secondEvent firstAccess secondAccess
    firstHere secondHere firstClass secondClass overlap
  cases firstB <;> cases secondB
  · exact ⟨rfl,same_kind_copy_overlap_same_thread p firstThread secondThread hw false
      firstClock secondClock firstEvent secondEvent firstAccess secondAccess firstClass secondClass footprints⟩
  · exact False.elim (classified_A_B_copy_no_overlap p firstThread secondThread hw
      firstClock secondClock firstEvent secondEvent firstAccess secondAccess firstClass secondClass footprints)
  · exact False.elim (classified_A_B_copy_no_overlap p secondThread firstThread hw
      secondClock firstClock secondEvent firstEvent secondAccess firstAccess secondClass firstClass (Footprint.overlap_symm footprints))
  · exact ⟨rfl,same_kind_copy_overlap_same_thread p firstThread secondThread hw true
      firstClock secondClock firstEvent secondEvent firstAccess secondAccess firstClass secondClass footprints⟩

#print axioms copies_common_byte_producer
end AmpereTiledMatmul.Witness
