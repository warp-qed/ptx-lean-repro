import Common.PTX.MemoryModel.Consistency
import Common.Proof.Execution.Collectives.LdMatrixDataRules

namespace PTX.Model.LdMatrixSpecification

/-- Inverse of the ISA8x8 fragment diagram: four consecutive consumers per
row, two adjacent16-bit elements per32-bit register. Transpose exchanges the
physical source row/column. Matrix index chooses a destination register. -/
def consumerLane (transpose : Bool) (row column : Fin 8) : Fin 32 :=
  if transpose then ⟨4*column.val+row.val/2,by omega⟩
  else ⟨4*row.val+column.val/2,by omega⟩

def consumerHalf (transpose : Bool) (row column : Fin 8) : Fin 2 :=
  if transpose then ⟨row.val%2,by omega⟩ else ⟨column.val%2,by omega⟩

/-- Every source cell is represented; each row obtains its address from the
ISA's actual8*matrix+row supplier,without an invented common row stride. -/
theorem cell_selected (count : LdMatrixCount) (transpose : Bool)
    (matrix : Fin count.registers) (row column : Fin 8) :
    (ldMatrixSelection count transpose (consumerLane transpose row column) matrix
      (consumerHalf transpose row column)).addressLane.val=8*matrix.val+row.val ∧
    (ldMatrixSelection count transpose (consumerLane transpose row column) matrix
      (consumerHalf transpose row column)).column.val=column.val := by
  have rowBound:=row.isLt
  have columnBound:=column.isLt
  cases transpose <;>
    dsimp [consumerLane,consumerHalf,ldMatrixSelection] <;> constructor <;> omega

/-- There is exactly one consuming lane/half for every cell of each matrix.
The proof quantifies all supported matrix counts and both transpose modes. -/
theorem consumer_unique (count : LdMatrixCount) (transpose : Bool)
    (matrix : Fin count.registers) (row column : Fin 8) (lane : Fin 32) (half : Fin 2)
    (selectedRow : (ldMatrixSelection count transpose lane matrix half).addressLane.val=8*matrix.val+row.val)
    (selectedColumn : (ldMatrixSelection count transpose lane matrix half).column.val=column.val) :
    lane=consumerLane transpose row column ∧ half=consumerHalf transpose row column := by
  have laneBound:=lane.isLt
  have halfBound:=half.isLt
  have rowBound:=row.isLt
  have columnBound:=column.isLt
  cases transpose <;>
    dsimp [consumerLane,consumerHalf,ldMatrixSelection] at selectedRow selectedColumn ⊢ <;>
    constructor <;> apply Fin.ext <;> dsimp only <;> omega

/-- An actual accepted protocol group contains the cell's unique consumer
and a real row-supplier event. Partner addresses remain independent inputs;
this theorem does not replace their matching with a row-major assumption. -/
theorem cell_has_actual_consumer_and_supplier
    (g : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry) (matching : LdMatrixMatching)
    (rules : g.LdMatrixProtocol geometry matching)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : g.ldMatrix? id=some (point,record))
    (matrix : Fin record.count.registers) (row column : Fin 8) :
    ∃ (consumer : Nat) (consumerPoint : ProgramPoint) (consumerRecord : LdMatrixRecord)
      (supplier : Nat) (supplierPoint : ProgramPoint) (supplierRecord : LdMatrixRecord)
      (address : ByteAddress) (actualMatrix : Fin consumerRecord.count.registers),
      g.ldMatrix? consumer=some (consumerPoint,consumerRecord) ∧
      g.ldMatrix? supplier=some (supplierPoint,supplierRecord) ∧
      consumerPoint.thread.lane=consumerLane record.transpose row column ∧
      consumerRecord.count=record.count ∧ actualMatrix.val=matrix.val ∧
      supplierPoint.thread.lane.val=8*matrix.val+row.val ∧
      supplierRecord.address=some address ∧
      consumerRecord.source (ldMatrixComponentIndex consumerRecord.count actualMatrix
        (consumerHalf record.transpose row column))=
          ⟨address.space,address.offset+BitVec.ofNat 64 (2*column.val)⟩ := by
  obtain ⟨group,valid,_⟩:=rules.complete id point record found
  let lane:=consumerLane record.transpose row column
  let cp:=group.point lane
  let cr:=group.record lane
  rcases valid lane with ⟨consumerFound,_,_,laneEq,_,_,countEq,transposeEq,_⟩
  let actualMatrix : Fin cr.count.registers:=⟨matrix.val,by rw [countEq];exact matrix.isLt⟩
  let half:=consumerHalf record.transpose row column
  obtain ⟨supplier,sp,sr,address,supplierFound,supplierLane,addressFound,source⟩:=
    g.ldMatrix_source_has_actual_supplier geometry matching rules (group.id lane) cp cr
      consumerFound actualMatrix half
  have coordinates :=cell_selected cr.count record.transpose actualMatrix row column
  have actualCoordinates :
      (ldMatrixSelection cr.count cr.transpose cp.thread.lane actualMatrix half).addressLane.val=
        8*matrix.val+row.val ∧
      (ldMatrixSelection cr.count cr.transpose cp.thread.lane actualMatrix half).column.val=column.val := by
    simpa only [cp,cr,laneEq,transposeEq,half,lane,actualMatrix] using coordinates
  refine ⟨group.id lane,cp,cr,supplier,sp,sr,address,actualMatrix,consumerFound,supplierFound,
    laneEq,countEq,rfl,?_,addressFound,?_⟩
  · exact (congrArg Fin.val supplierLane).trans actualCoordinates.1
  · simpa only [actualCoordinates.2] using source


/-- Connect the cell-coordinate comparison to a successful actual evaluator.
Embedding the emitted control in the same protocol graph binds the actual
scalar read address to a real supplying lane;Oracle answers are not fixed. -/
theorem eval_cell_source (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction) (g : ExecutionGraph SymbolicByte) (matching : LdMatrixMatching)
    (rules : g.LdMatrixProtocol geometry matching)
    (matrix : Fin spec.count.registers) (row column : Fin 8)
    (consumingLane : (geometry.threadId thread).lane=consumerLane spec.transpose row column)
    (success : s.evalLdMatrix geometry thread environment oracle spec=.ok next) :
    ∃ d : MachineState.LdMatrixData spec,d.Valid s next geometry thread environment oracle ∧
      ∀ id,g.ldMatrix? id=some (⟨geometry.threadId thread,s.instruction,0,0⟩,d.record s) →
        ∃ (supplier : Nat) (supplierPoint : ProgramPoint) (supplierRecord : LdMatrixRecord) (address : ByteAddress),
          g.ldMatrix? supplier=some (supplierPoint,supplierRecord) ∧
          supplierPoint.thread.lane.val=8*matrix.val+row.val ∧
          supplierRecord.address=some address ∧
          ⟨(d.accesses (ldMatrixComponentIndex spec.count matrix (consumerHalf spec.transpose row column))).footprint.space,
            (d.accesses (ldMatrixComponentIndex spec.count matrix (consumerHalf spec.transpose row column))).footprint.base⟩=
              (⟨address.space,address.offset+BitVec.ofNat 64 (2*column.val)⟩ : ByteAddress) := by
  obtain ⟨d,valid,suppliers⟩:=MachineState.evalLdMatrix_source_of_protocol
    s next geometry thread environment oracle spec g matching rules success
  refine ⟨d,valid,?_⟩
  intro id found
  obtain ⟨supplier,point,record,address,here,laneEq,addressFound,source⟩:=
    suppliers id found matrix (consumerHalf spec.transpose row column)
  have coordinates :=cell_selected spec.count spec.transpose matrix row column
  have actualCoordinates :
      (ldMatrixSelection spec.count spec.transpose (geometry.threadId thread).lane matrix
        (consumerHalf spec.transpose row column)).addressLane.val=8*matrix.val+row.val ∧
      (ldMatrixSelection spec.count spec.transpose (geometry.threadId thread).lane matrix
        (consumerHalf spec.transpose row column)).column.val=column.val := by
    simpa only [consumingLane] using coordinates
  refine ⟨supplier,point,record,address,here,
    (congrArg Fin.val laneEq).trans actualCoordinates.1,addressFound,?_⟩
  simpa only [actualCoordinates.2] using source

#print axioms eval_cell_source

#print axioms cell_selected
#print axioms consumer_unique
#print axioms cell_has_actual_consumer_and_supplier
end PTX.Model.LdMatrixSpecification
