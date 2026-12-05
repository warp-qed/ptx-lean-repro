import Kernels.AmpereTiledMatmul.GraphMatrixRowProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The actual collective source protocol selects a real supplier from the
same CTA and warp, at the ISA-selected lane. Its row address is recovered
from that supplier's complete source execution, not from a free oracle. -/
theorem matrix_source_from_actual_supplier (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : (w.graph e).ldMatrix? id=some (point,record))
    (isB : Bool) (pc : record.pc=(if isB then 83 else 82))
    (matrix : Fin record.count.registers) (half : Fin 2) :
    let selection:=ldMatrixSelection record.count record.transpose point.thread.lane matrix half
    ∃ supplier : ThreadCoord (geometry p),
      ((geometry p).threadId supplier).cta=point.thread.cta ∧
      ((geometry p).threadId supplier).warp=point.thread.warp ∧
      ((geometry p).threadId supplier).lane=selection.addressLane ∧
      record.source (ldMatrixComponentIndex record.count matrix half)=
        (let row:=if isB then actualSharedBRow p supplier else actualSharedARow p supplier
         (⟨row.space,row.offset+BitVec.ofNat 64 (2*selection.column.val)⟩ : ByteAddress)) := by
  dsimp only
  let selection:=ldMatrixSelection record.count record.transpose point.thread.lane matrix half
  obtain ⟨group,valid,_⟩:=constraints.ldMatrix.complete id point record found
  have member:=valid selection.addressLane
  obtain ⟨supplier,emitter,metadata⟩:=graph_actual_matrix_row p profile initial a b pre e consistent complete
    w constraints (group.id selection.addressLane) (group.point selection.addressLane)
    (group.record selection.addressLane) member.1
  have supplierPC : (group.record selection.addressLane).pc=record.pc:=member.2.2.2.2.2.1
  have rowAddress : (group.record selection.addressLane).address=
      some (if isB then actualSharedBRow p supplier else actualSharedARow p supplier) := by
    cases isB
    · rcases metadata with rowA | rowB
      · exact rowA.2.2.2.2
      · have impossible : (83:Nat)=82:=rowB.1.symm.trans (supplierPC.trans pc)
        omega
    · rcases metadata with rowA | rowB
      · have impossible : (82:Nat)=83:=rowA.1.symm.trans (supplierPC.trans pc)
        omega
      · exact rowB.2.2.2.2
  refine ⟨supplier,?_,?_,?_,?_⟩
  · exact (congrArg ThreadId.cta emitter).symm.trans member.2.1
  · exact (congrArg ThreadId.warp emitter).symm.trans member.2.2.1
  · exact (congrArg ThreadId.lane emitter).symm.trans member.2.2.2.1
  · have source:=constraints.ldMatrix.sources id point record group found valid matrix half
    exact Option.some.inj (by simpa only [ldMatrixExpectedAddress,selection,rowAddress,Option.map_some] using source)

#print axioms matrix_source_from_actual_supplier
end AmpereTiledMatmul.Verification
