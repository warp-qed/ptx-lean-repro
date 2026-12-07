import Kernels.HopperMatmulParam.SharedAccessesComparableProof
import Kernels.HopperMatmulParam.SourceCausalProofFacts
import Kernels.HopperMatmulParam.WitnessCopyInventoryProof
import Kernels.HopperMatmulParam.TaggedOutputWriteProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
theorem TaggedOutputWrite.same_write_from_program_points
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
    {first last : Nat} {byte : PhysicalByte} {firstValue lastValue : SymbolicByte}
    (left : TaggedOutputWrite p profile initial e w first byte firstValue)
    (right : TaggedOutputWrite p profile initial e w last byte lastValue)
    (points : (w.graph e).uniqueProgramPoints) : first=last := by
  let firstPosition:=wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId left.thread)) left.element
  let lastPosition:=wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId right.thread)) right.element
  have firstIndex : left.index.val < 4 := by rw [←left.size];exact left.index.isLt
  have lastIndex : right.index.val < 4 := by rw [←right.size];exact right.index.isLt
  have offsets:=congrArg PhysicalByte.offset (left.position.symm.trans right.position)
  change 4*(firstPosition.row.val*8+firstPosition.column.val)+left.index.val=
    4*(lastPosition.row.val*8+lastPosition.column.val)+right.index.val at offsets
  have firstColumn : firstPosition.column.val < 8:=firstPosition.column.isLt
  have lastColumn : lastPosition.column.val < 8:=lastPosition.column.isLt
  have rows : firstPosition.row=lastPosition.row := Fin.ext (by omega)
  have columns : firstPosition.column=lastPosition.column := Fin.ext (by omega)
  have positionEq : firstPosition=lastPosition :=
    congrArg₂ MatrixPosition.mk rows columns
  have owner:=congrArg (fun position : MatrixPosition 64 8=>wgmma64COwner 0 position.row position.column) positionEq
  change wgmma64COwner 0 (wgmma64C 0 _ _).row (wgmma64C 0 _ _).column=
    wgmma64COwner 0 (wgmma64C 0 _ _).row (wgmma64C 0 _ _).column at owner
  have owners := (wgmma64C_owner_unique 0
    (wgmmaThreadLane ((geometry p).threadId left.thread)) left.element).symm.trans
      (owner.trans (wgmma64C_owner_unique 0
        (wgmmaThreadLane ((geometry p).threadId right.thread)) right.element))
  have laneEq:=congrArg Prod.fst owners
  have elementEq:=congrArg Prod.snd owners
  have threadEq : left.thread=right.thread := (geometry p).threadId_injective
    (warpgroup_lane_identifies_thread _ _ (all_same_warpgroup p left.thread right.thread) laneEq)
  have firstEnd : (e.execution.finalState left.thread).instruction=left.snapshot.output.final.instruction:=
    congrArg MachineState.instruction left.snapshot.completedRun
  have lastEnd : (e.execution.finalState right.thread).instruction=right.snapshot.output.final.instruction:=
    congrArg MachineState.instruction right.snapshot.completedRun
  have endEq:=firstEnd.symm.trans
    ((congrArg (fun thread=>(e.execution.finalState thread).instruction) threadEq).trans lastEnd)
  change left.snapshot.output.written.instruction+1=right.snapshot.output.written.instruction+1 at endEq
  have firstClock:=left.snapshot.output.trace.frame.2.2.2.1
  have lastClock:=right.snapshot.output.trace.frame.2.2.2.1
  have clockEq : (outputPrefix (threadWord p left.thread) left.snapshot.entry.output left.snapshot.loopFinal 9).instruction=
      (outputPrefix (threadWord p right.thread) right.snapshot.entry.output right.snapshot.loopFinal 9).instruction := by omega
  have firstPoint:=(w.graph e).program_point_of_event first _ _ left.here rfl
  have lastPoint:=(w.graph e).program_point_of_event last _ _ right.here rfl
  have samePoint :
      (⟨(geometry p).threadId left.thread,
        (outputPrefix (threadWord p left.thread) left.snapshot.entry.output left.snapshot.loopFinal 9).instruction+left.element.val,0,0⟩ : ProgramPoint)=
      ⟨(geometry p).threadId right.thread,
        (outputPrefix (threadWord p right.thread) right.snapshot.entry.output right.snapshot.loopFinal 9).instruction+right.element.val,0,0⟩ := by
    exact congrArg₂ (fun owner clock=>ProgramPoint.mk owner clock 0 0)
      (congrArg ((geometry p).threadId) threadEq)
      (congrArg₂ Nat.add clockEq (congrArg Fin.val elementEq))
  rw [samePoint] at firstPoint
  exact points first last _ firstPoint lastPoint


namespace Witness
section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
  (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
local notation "e" => matrixObserved p profile initial a b pre
local notation "w" => matrixMemoryWitness p profile initial a b pre

/-- Actual source writes sharing a byte are either identical or ordered by
the original full cause, with no ValueAgreement or full-CC assumption. -/
theorem matrix_memory_writes_comparable (first last : Nat) (byte : PhysicalByte)
    (firstValue lastValue : SymbolicByte)
    (firstWritten : (w).graph (e) |>.toByteGraph.writes first byte firstValue)
    (lastWritten : (w).graph (e) |>.toByteGraph.writes last byte lastValue) :
    first = last ∨ (w).cause (e) byte first last ∨ (w).cause (e) byte last first := by
  have complete := matrix_observed_complete p profile initial a b pre
  have admitted := kernel_admitted p profile initial
  rcases graph_write_allocation_of_original_pre p profile initial a b pre (e) admitted complete (w)
    first byte firstValue firstWritten with output | shared
  · obtain ⟨left⟩ := graph_tagged_output_write p profile initial a b pre (e) (w)
      complete first byte firstValue firstWritten output
    obtain ⟨right⟩ := graph_tagged_output_write p profile initial a b pre (e) (w)
      complete last byte lastValue lastWritten output
    exact Or.inl (left.same_write_from_program_points right
      (graph_source_unique_program_points p profile initial a b pre (e) complete (w)))
  · obtain ⟨firstOp,firstFound,firstAccess,firstSelected,firstPhysical⟩ := firstWritten
    obtain ⟨lastOp,lastFound,lastAccess,lastSelected,lastPhysical⟩ := lastWritten
    obtain ⟨firstOwner,firstSpace⟩ := graph_write_shared_space_of_byte p profile initial a b pre
      (e) (w) complete first firstOp firstAccess firstFound firstSelected byte firstValue firstPhysical shared
    obtain ⟨lastOwner,lastSpace⟩ := graph_write_shared_space_of_byte p profile initial a b pre
      (e) (w) complete last lastOp lastAccess lastFound lastSelected byte lastValue lastPhysical shared
    have firstShared : SharedWriteSpace firstAccess.footprint.space := by rw [firstSpace];trivial
    have lastShared : SharedWriteSpace lastAccess.footprint.space := by rw [lastSpace];trivial
    obtain ⟨snapshot,rest⟩ := complete_raw_execution p initial profile a b pre (coord p 0)
      ((e).execution.oracle (coord p 0)) ((e).execution.steps (coord p 0)) (complete (coord p 0))
    exact graph_shared_accesses_comparable p profile initial a b pre (e) (w)
      (matrix_source_causal_proof_facts p profile initial a b pre) admitted complete snapshot
      (matrixCopyInventory p profile initial a b pre (w))
      first last firstOp lastOp firstAccess lastAccess firstFound lastFound firstSelected lastSelected
      firstShared lastShared byte firstValue lastValue firstPhysical lastPhysical shared

theorem matrix_memory_coherence_races :
    ((w).graph (e)).toByteGraph.CoherenceRaceFreedom ((w).graph (e)).po ((w).cause (e)) := by
  have noForward : ∀ byte first last,
      ((w).graph (e)).toByteGraph.raceAt ((w).graph (e)).po ((w).cause (e)) byte first last →
      ¬ matrixCO p profile initial a b pre byte (.event first) (.event last) := by
    intro byte first last racing coherence
    obtain ⟨firstValue,firstWrite⟩ := coherence.1
    obtain ⟨lastValue,lastWrite⟩ := coherence.2.1
    rcases matrix_memory_writes_comparable p profile initial a b pre first last byte
      firstValue lastValue firstWrite lastWrite with same | forward | backward
    · subst last
      exact clock_key_before_irreflexive _ coherence.2.2
    · exact racing.2.1 forward
    · exact racing.2.2.1 backward
  intro byte first last racing
  refine ⟨noForward byte first last racing,?_⟩
  intro coherence
  obtain ⟨lastValue,lastWrite⟩ := coherence.1
  obtain ⟨firstValue,firstWrite⟩ := coherence.2.1
  rcases matrix_memory_writes_comparable p profile initial a b pre first last byte
    firstValue lastValue firstWrite lastWrite with same | forward | backward
  · subst last
    exact clock_key_before_irreflexive _ coherence.2.2
  · exact racing.2.1 forward
  · exact racing.2.2.1 backward
end
#print axioms matrix_memory_writes_comparable
#print axioms matrix_memory_coherence_races
end Witness
end HopperMatmulParam
