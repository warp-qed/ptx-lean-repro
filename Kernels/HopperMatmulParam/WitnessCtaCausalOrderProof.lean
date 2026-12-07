import Kernels.HopperMatmulParam.WitnessCtaClockEpochProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

noncomputable def matrixGraphClockKey
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (id : Nat) : MatrixClockKey :=
  match (w.graph (matrixObserved p profile initial a b pre)).event? id with
  | some event => matrixEventClockKey p profile initial a b pre event
  | none => (0,0,0,0)

theorem matrix_graph_clock_key_program
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (id : Nat) (event : Event SymbolicByte) (point : ProgramPoint)
    (here : (w.graph (matrixObserved p profile initial a b pre)).event? id = some event)
    (origin : event.origin = .program point) :
    matrixGraphClockKey p profile initial a b pre w id =
      matrixOriginClockKey p profile initial a b pre (.program point) := by
  simp only [matrixGraphClockKey,here]
  rcases event with ⟨actual,kind⟩
  cases origin
  cases kind <;> rfl

/-- Every ACTUAL matched CTA arrival-to-return edge strictly increases the
source-derived proof key. This uses the original matching, with no SC
assumption, rf/co restriction or added causal edge. -/
theorem matrix_cta_sw_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (first last : Nat)
    (edge : (w.graph (matrixObserved p profile initial a b pre)).barrierSW
      (matrixCtaMatching p profile initial a b pre w) first last) :
    (matrixGraphClockKey p profile initial a b pre w first).Before
      (matrixGraphClockKey p profile initial a b pre w last) := by
  let e := matrixObserved p profile initial a b pre
  let g := w.graph e
  let source := matrixCtaInventory p profile initial a b pre w
  obtain ⟨firstEvent,lastEvent,firstPoint,lastPoint,firstUse,lastUse,firstHere,lastHere,
    firstOrigin,lastOrigin,firstKind,lastKind,cta,resource,generation⟩ := edge
  have firstFound : g.barrierArrival? first = some (firstPoint,firstUse) := by
    simp [g,e,ExecutionGraph.barrierArrival?,firstHere,Event.barrierArrival?,firstOrigin,firstKind]
  have lastFound : g.barrierReturn? last = some (lastPoint,lastUse) := by
    simp [g,e,ExecutionGraph.barrierReturn?,lastHere,Event.barrierReturn?,lastOrigin,lastKind]
  obtain ⟨firstThread,i,pointEq,useEq⟩ := source.arrivals first firstPoint firstUse firstFound
  obtain ⟨lastThread,j,normalized,lastSlot,lastPhase,lastUseEq⟩ := source.returns last lastPoint lastUse lastFound
  have ownerA : firstPoint.thread = (geometry p).threadId firstThread := by
    rw [pointEq]; exact source.owner firstThread i
  have clockA : firstPoint.instruction = (source.point firstThread i).instruction := congrArg ProgramPoint.instruction pointEq
  have phaseA : firstPoint.phase = 0 := by rw [pointEq]; exact source.phase firstThread i
  have ownerB : lastPoint.thread = (geometry p).threadId lastThread :=
    (congrArg ProgramPoint.thread normalized).trans (source.owner lastThread j)
  have clockB : lastPoint.instruction = (source.point lastThread j).instruction := by
    have equal := congrArg (fun point : ProgramPoint => point.instruction) normalized
    exact equal
  have firstGeneration : source.matching.generation first = i.val := by
    apply source.arrival_generation first firstThread i
    simpa only [pointEq,useEq] using firstFound
  have lastGeneration := source.return_generation last lastPoint lastThread j lastUse lastFound normalized
  have ordinals : i.val = j.val := firstGeneration.symm.trans (generation.trans lastGeneration)
  have firstEpoch : (matrixOriginClockKey p profile initial a b pre (.program firstPoint)).1 = i.val := by
    change (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p firstPoint.thread)
      firstPoint.instruction firstPoint.phase false).1 = i.val
    rw [ownerA,matrix_owner_coord]
    change instructionEpoch (matrixCtaClocks p profile initial a b pre firstThread)
      firstPoint.instruction (decide (0 < firstPoint.phase)) = i.val
    rw [clockA,phaseA]
    simpa [source] using
      matrix_cta_clock_epoch_at p profile initial a b pre w firstThread i false
  have lastEpoch : (matrixOriginClockKey p profile initial a b pre (.program lastPoint)).1 = j.val+1 := by
    change (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p lastPoint.thread)
      lastPoint.instruction lastPoint.phase false).1 = j.val+1
    rw [ownerB,matrix_owner_coord]
    change instructionEpoch (matrixCtaClocks p profile initial a b pre lastThread)
      lastPoint.instruction (decide (0 < lastPoint.phase)) = j.val+1
    rw [clockB,lastPhase]
    simpa [source] using
      matrix_cta_clock_epoch_at p profile initial a b pre w lastThread j true
  rw [matrix_graph_clock_key_program p profile initial a b pre w first firstEvent firstPoint firstHere firstOrigin,
    matrix_graph_clock_key_program p profile initial a b pre w last lastEvent lastPoint lastHere lastOrigin]
  apply Or.inl
  rw [firstEpoch,lastEpoch]
  omega

theorem matrix_graph_clock_key_point
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (found : (w.graph (matrixObserved p profile initial a b pre)).programPoint id = some point) :
    matrixGraphClockKey p profile initial a b pre w id =
      matrixOriginClockKey p profile initial a b pre (.program point) := by
  unfold ExecutionGraph.programPoint at found
  cases here : (w.graph (matrixObserved p profile initial a b pre)).event? id with
  | none => simp [here] at found
  | some event =>
    rcases event with ⟨origin,kind⟩
    cases origin <;>
      simp_all [Event.programPoint,EventOrigin.programPoint,matrixGraphClockKey,matrixEventClockKey]

theorem matrix_po_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (first last : Nat)
    (before : (w.graph (matrixObserved p profile initial a b pre)).po first last) :
    (matrixGraphClockKey p profile initial a b pre w first).Before
      (matrixGraphClockKey p profile initial a b pre w last) := by
  obtain ⟨firstPoint,lastPoint,firstHere,lastHere,owner,order⟩ := before
  rw [matrix_graph_clock_key_point p profile initial a b pre w first firstPoint firstHere,
    matrix_graph_clock_key_point p profile initial a b pre w last lastPoint lastHere]
  change (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p firstPoint.thread)
    firstPoint.instruction firstPoint.phase false).Before
    (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p lastPoint.thread)
      lastPoint.instruction lastPoint.phase false)
  rw [←owner]
  exact matrix_source_clock_key_program_order p profile initial a b pre
    (matrixOwnerCoord p firstPoint.thread) firstPoint.instruction lastPoint.instruction
    firstPoint.phase lastPoint.phase order

#print axioms matrix_po_clock_key
#print axioms matrix_graph_clock_key_program
#print axioms matrix_cta_sw_clock_key
end HopperMatmulParam.Witness
