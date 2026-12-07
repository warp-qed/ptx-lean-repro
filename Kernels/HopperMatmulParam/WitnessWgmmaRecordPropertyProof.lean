import Kernels.HopperMatmulParam.WitnessWgmmaGroupProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Transfer a property proved for REAL compute snapshots to each chosen
actual record. This is proof metadata; no new consistency requirement. -/
theorem matrix_wgmma_record_property
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness)
    (P : ProgramPoint → WgmmaIssueRecord multiplySpec.n → Prop)
    (derive : ∀ (thread : ThreadCoord (geometry p)) (start : Nat) (counter : BitVec 32)
        (entry : MachineState)
        (snapshot : ComputeSnapshot p initial thread
          ((matrixObserved p profile initial a b pre).execution.oracle thread) counter entry),
      ComputeRun profile thread ((matrixObserved p profile initial a b pre).execution.oracle thread) start snapshot →
      entry.pc = 24 → entry.status = .running →
      P ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
        (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)))
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    P ((matrixWgmmaSequence p profile initial a b pre w thread).point tile)
      (matrixWgmmaRecord p profile initial a b pre w thread tile) := by
  let e := matrixObserved p profile initial a b pre
  let sequence := matrixWgmmaSequence p profile initial a b pre w thread
  let source := matrixSourceInventory p profile initial a b pre w thread
  obtain ⟨counter,clock,member,rank,pointEq⟩ := matrix_wgmma_sequence_meta p profile initial a b pre w thread tile
  have control := SourceMapControlIteration.to_source_control p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) (counter,clock) (source.actual _ member)
  obtain ⟨start,entry,snapshot,pc,running,cta⟩ := control
  have relation := snapshot.wgmma_cta_clock
  dsimp only [Prod.fst,Prod.snd] at relation cta
  have actualClock : (descriptorPrefix counter snapshot.computed.waited 5).instruction = clock-3 := by omega
  obtain ⟨actualId,actualHere⟩ := compute_actual_issue_graph p profile initial e w
    (kernel_admitted p profile initial) (matrix_observed_complete p profile initial a b pre)
    thread start counter entry snapshot.computed snapshot.computeRun pc running
  have actualPoint := (w.graph e).program_point_of_event actualId _ _
    ((w.graph e).event_of_wgmma_issue actualId _ multiplySpec.n _ actualHere) rfl
  have selectedPoint := (w.graph e).program_point_of_event (sequence.id tile) _ (sequence.point tile)
    ((w.graph e).event_of_wgmma_issue (sequence.id tile) (sequence.point tile)
      (sequence.record tile).1 (sequence.record tile).2 (sequence.found tile)) rfl
  rw [actualClock] at actualPoint actualHere
  rw [pointEq] at selectedPoint
  have same := graph_source_unique_program_points p profile initial a b pre e
    (matrix_observed_complete p profile initial a b pre) w (sequence.id tile) actualId _
    selectedPoint actualPoint
  rw [←same] at actualHere
  have selectedHere := matrix_wgmma_record_found p profile initial a b pre w thread tile
  rw [pointEq] at selectedHere
  have sigmaEq := congrArg Prod.snd (Option.some.inj (actualHere.symm.trans selectedHere))
  have records := eq_of_heq (Sigma.mk.inj sigmaEq).2
  have property := derive thread start counter entry snapshot.computed snapshot.computeRun pc running
  rw [actualClock,records] at property
  rw [pointEq]
  exact property

#print axioms matrix_wgmma_record_property
end HopperMatmulParam.Witness
