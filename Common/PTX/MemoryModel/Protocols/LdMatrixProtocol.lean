import Common.PTX.MemoryModel.Relations.Ordering
import Common.PTX.Execution.Launch

namespace PTX.Model

def ldMatrixComponentIndex (count : LdMatrixCount)
    (matrix : Fin count.registers) (half : Fin 2) : Fin (2 * count.registers) :=
  ⟨2 * matrix.val + half.val, by omega⟩

def ldMatrixExpectedAddress (count : LdMatrixCount) (transpose : Bool)
    (lane : Fin 32) (matrix : Fin count.registers) (half : Fin 2)
    (rowAddresses : Fin 32 → Option ByteAddress) : Option ByteAddress :=
  let selection := ldMatrixSelection count transpose lane matrix half
  (rowAddresses selection.addressLane).map (fun row =>
    ⟨row.space, row.offset + BitVec.ofNat 64 (2 * selection.column.val)⟩)

structure LdMatrixMatching where
  generation : Nat → Nat

structure LdMatrixGroup where
  id : Fin 32 → Nat
  point : Fin 32 → ProgramPoint
  record : Fin 32 → LdMatrixRecord

namespace ExecutionGraph
universe u
variable {Byte : Type u}

def ldMatrix? (g : ExecutionGraph Byte) (id : Nat) :
    Option (ProgramPoint × LdMatrixRecord) :=
  match g.event? id with
  | some event => match event.origin, event.kind with
    | .program point, .ldMatrix record => some (point, record)
    | _, _ => none
  | none => none

def validLdMatrixGroup (g : ExecutionGraph Byte) (matching : LdMatrixMatching)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (group : LdMatrixGroup) : Prop :=
  ∀ lane, g.ldMatrix? (group.id lane) = some (group.point lane, group.record lane) ∧
    (group.point lane).thread.cta = point.thread.cta ∧
    (group.point lane).thread.warp = point.thread.warp ∧
    (group.point lane).thread.lane = lane ∧
    matching.generation (group.id lane) = matching.generation id ∧
    (group.record lane).pc = record.pc ∧
    (group.record lane).count = record.count ∧
    (group.record lane).transpose = record.transpose ∧
    (group.record lane).format = record.format

/-- The oracle supplies partner addresses and half words; this protocol binds
each address to the actual row supplier selected by the ISA. Ordinary byte
value agreement constrains the emitted scalar reads. Rows need not be adjacent
or follow an invented common stride. ldmatrix adds no memory barrier. -/
structure LdMatrixProtocol (g : ExecutionGraph Byte) (geometry : LaunchGeometry)
    (matching : LdMatrixMatching) : Prop where
  form : ∀ id point record, g.ldMatrix? id = some (point, record) →
    record.format.isHalf = true ∧
      (point.thread.lane.val < 8 * record.count.registers →
        ∃ address,record.address=some address ∧ address.space=.shared point.thread.cta)
  rowAlignment : ∀ id point record, g.ldMatrix? id = some (point, record) →
    point.thread.lane.val < 8 * record.count.registers →
    ∀ address,record.address=some address → address.offset.toNat % 16 = 0
  complete : ∀ id point record, g.ldMatrix? id = some (point, record) →
    ∃ group, g.validLdMatrixGroup matching id point record group ∧
      ∀ lane, (group.point lane).thread ∈ geometry.threads
  unique : ∀ a b p q ra rb,
    g.ldMatrix? a = some (p, ra) → g.ldMatrix? b = some (q, rb) →
    p.thread = q.thread → matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b p q ra rb,
    g.ldMatrix? a = some (p, ra) → g.ldMatrix? b = some (q, rb) →
    g.po a b → matching.generation a < matching.generation b
  sources : ∀ id point record group, g.ldMatrix? id = some (point, record) →
    g.validLdMatrixGroup matching id point record group →
    ∀ matrix half, some (record.source (ldMatrixComponentIndex record.count matrix half)) =
      ldMatrixExpectedAddress record.count record.transpose point.thread.lane matrix half
        (fun lane => (group.record lane).address)

theorem ldMatrix_source_has_actual_supplier (g : ExecutionGraph Byte)
    (geometry : LaunchGeometry) (matching : LdMatrixMatching)
    (rules : g.LdMatrixProtocol geometry matching)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (h : g.ldMatrix? id = some (point, record))
    (matrix : Fin record.count.registers) (half : Fin 2) :
    let selection := ldMatrixSelection record.count record.transpose point.thread.lane matrix half
    ∃ supplier supplierPoint supplierRecord address,
      g.ldMatrix? supplier = some (supplierPoint, supplierRecord) ∧
      supplierPoint.thread.lane = selection.addressLane ∧
      supplierRecord.address = some address ∧
      record.source (ldMatrixComponentIndex record.count matrix half) =
        ⟨address.space,address.offset + BitVec.ofNat 64 (2*selection.column.val)⟩ := by
  dsimp only
  obtain ⟨group,hvalid,_⟩:=rules.complete id point record h
  let selection:=ldMatrixSelection record.count record.transpose point.thread.lane matrix half
  have member:=hvalid selection.addressLane
  have source:=rules.sources id point record group h hvalid matrix half
  cases address : (group.record selection.addressLane).address with
  | none=>
    simp [ldMatrixExpectedAddress,selection,address] at source
  | some row=>
    refine ⟨group.id selection.addressLane,group.point selection.addressLane,
      group.record selection.addressLane,row,member.1,member.2.2.2.1,address,?_⟩
    exact Option.some.inj (by simpa [ldMatrixExpectedAddress,selection,address] using source)

end ExecutionGraph
end PTX.Model
