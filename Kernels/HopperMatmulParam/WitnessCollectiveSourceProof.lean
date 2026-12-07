import Kernels.HopperMatmulParam.WitnessCollectiveMatchingProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

inductive MatrixCollectiveSource
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    Nat → ProgramPoint → WgmmaControlRecord → Prop where
  | entry (thread : ThreadCoord (geometry p)) :
      MatrixCollectiveSource p profile initial a b pre
        (matrixEntryCollectiveId p profile initial a b pre thread)
        ⟨(geometry p).threadId thread,prefillSteps p thread+6,0,0⟩ ⟨23,.fence⟩
  | loop (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) (slot : Fin 2) :
      MatrixCollectiveSource p profile initial a b pre
        (matrixLoopCollectiveId p profile initial a b pre thread tile slot)
        ⟨(geometry p).threadId thread,matrixCollectiveClock p profile initial a b pre thread tile+slot.val,0,0⟩
        ⟨40+slot.val,if slot.val = 0 then .commit else .wait 0⟩

theorem matrix_collective_record_here
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : WgmmaControlRecord)
    (found : (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl? id = some (point,record)) :
    (w.graph (matrixObserved p profile initial a b pre)).event? id =
      some ⟨.program point,.wgmmaControl record⟩ := by
  unfold ExecutionGraph.wgmmaControl? at found
  cases eventHere : (w.graph (matrixObserved p profile initial a b pre)).event? id with
  | none => simp [eventHere] at found
  | some event =>
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all

theorem matrix_collective_actual_source
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : WgmmaControlRecord)
    (found : (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl? id = some (point,record)) :
    MatrixCollectiveSource p profile initial a b pre id point record := by
  have here := matrix_collective_record_here p profile initial a b pre w id point record found
  have family := matrix_graph_collective_family p profile initial a b pre w id point record found
  generalize actualEventEq : (⟨.program point,.wgmmaControl record⟩ : Event SymbolicByte) = event at family
  cases family with
  | entry thread =>
    have origins := congrArg Event.origin actualEventEq
    have kinds := congrArg Event.kind actualEventEq
    change EventOrigin.program point = .program ⟨(geometry p).threadId thread,prefillSteps p thread+6,0,0⟩ at origins
    change EventKind.wgmmaControl record = .wgmmaControl ⟨23,.fence⟩ at kinds
    have pointEq := EventOrigin.program.inj origins
    have recordEq := EventKind.wgmmaControl.inj kinds
    subst point
    subst record
    have idEq := matrix_program_event_id_unique p profile initial a b pre w id _ _ here rfl
    change id = matrixEntryCollectiveId p profile initial a b pre thread at idEq
    rw [idEq]
    exact .entry thread
  | loop thread tile slot =>
    have origins := congrArg Event.origin actualEventEq
    have kinds := congrArg Event.kind actualEventEq
    change EventOrigin.program point = .program ⟨(geometry p).threadId thread,
      matrixCollectiveClock p profile initial a b pre thread tile+slot.val,0,0⟩ at origins
    change EventKind.wgmmaControl record = .wgmmaControl
      ⟨40+slot.val,if slot.val = 0 then .commit else .wait 0⟩ at kinds
    have pointEq := EventOrigin.program.inj origins
    have recordEq := EventKind.wgmmaControl.inj kinds
    subst point
    subst record
    have idEq := matrix_program_event_id_unique p profile initial a b pre w id _ _ here rfl
    change id = matrixLoopCollectiveId p profile initial a b pre thread tile slot at idEq
    rw [idEq]
    exact .loop thread tile slot

#print axioms matrix_collective_actual_source
end HopperMatmulParam.Witness
