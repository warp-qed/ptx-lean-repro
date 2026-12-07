import Kernels.AmpereTiledMatmul.WitnessMatrixDataProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

noncomputable def aData (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) :
    MachineState.LdMatrixData loadAInstruction:=
  ⟨(sharedARow p c.thread).setWidth 64,
    some ⟨.shared ((geometry p).threadId c.thread).cta,(sharedARow p c.thread).setWidth 64⟩,
    EventOrder.identity 8,aValues p c slice,aMatrixAccess p c slice⟩

theorem a_row_raw_aligned (p : Params) (c : ActiveInput p) :
    ((sharedARow p c.thread).setWidth 64).toNat%16=0 := by
  have aligned : ∀ lane : Fin 32,(2*aRowOffset lane)%16=0:=by decide
  have laneAlignment:=aligned ((geometry p).threadId c.thread).lane
  rw [BitVec.toNat_setWidth_of_le (by decide),shared_a_row_value p c.thread c.pre.fullWarps.2]
  omega

theorem a_data_access (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (s : MachineState) (query : s.query=2+26*slice.val)
    (component : Fin 8) :
    MachineState.ldMatrixDataAccess s (geometry p) c.thread (memory p) (chosenOracle p c tail)
      loadAInstruction (aData p c slice).values component=
      .ok ((aData p c slice).accesses component) := by
  have addressAnswer : MachineState.readOracle (chosenOracle p c tail)
      (s.query+1+4+component.val)=.ok (.bits 64
        ((sharedARow p (warpPeer p c.thread
          (aSelection ((geometry p).threadId c.thread).lane component).addressLane)).setWidth 64)):=by
    rw [query]
    have index : 2+26*slice.val+1+4+component.val=7+26*slice.val+component.val:=by omega
    rw [index]
    unfold MachineState.readOracle
    rw [chosen_a_address]
  unfold MachineState.ldMatrixDataAccess
  simp only [loadAInstruction,LdMatrixCount.registers]
  rw [addressAnswer]
  change (do
    let access ← MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread)
      .sharedCTA (aMatrixPointer p c.thread component) (aMatrixPayload p c slice component) 2
    if access.footprint.space != MemorySpace.shared ((geometry p).threadId c.thread).cta then
      throw (MachineFault.memory "ldmatrix data must belong to the executing CTA")
    return access)=.ok (aMatrixAccess p c slice component)
  rw [(a_matrix_access_valid p c slice component).1]
  simp only [bind,Except.bind,(a_matrix_access_valid p c slice component).2,
    bne_self_eq_false,Bool.false_eq_true,ite_false,pure,Except.pure]

/-- A real successful original ldmatrix.x4 instruction, without assuming
that any complete or consistent execution already exists. -/
theorem a_data_valid (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (s : MachineState) (query : s.query=2+26*slice.val)
    (rowRegister : s.registers 15=some (.bits 32 (sharedARow p c.thread))) :
    (aData p c slice).Valid s ((aData p c slice).next s (geometry p) c.thread)
      (geometry p) c.thread (memory p) (chosenOracle p c tail) := by
  have rawSmall : ((sharedARow p c.thread).setWidth 64).toNat<2^32:=by
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    exact (sharedARow p c.thread).isLt
  have truncRaw:=truncate32_fixed ((sharedARow p c.thread).setWidth 64) rawSmall
  constructor
  · rfl
  · exact Or.inr rfl
  · decide
  · simp [aData,loadAInstruction,MachineState.memoryPointer,MachineState.operand,
      MachineState.pointerBits,rowRegister,pure,Except.pure,bind,Except.bind]
  · simp [aData,loadAInstruction,memory,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncRaw]
  · intro _
    exact ⟨⟨.shared ((geometry p).threadId c.thread).cta,(sharedARow p c.thread).setWidth 64⟩,
      rfl,rfl,a_row_raw_aligned p c,a_row_raw_aligned p c⟩
  · rw [query]
    unfold MachineState.readEventOrder
    rw [chosen_a_order]
    rfl
  · intro matrix
    rw [query]
    have index : 2+26*slice.val+1+matrix.val=3+26*slice.val+matrix.val:=by omega
    rw [index]
    unfold MachineState.readOracle
    rw [chosen_a_packed p c tail slice matrix]
    rfl
  · exact a_data_access p c tail slice s query
  · rfl
  · rfl

theorem eval_a_matrix (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (s : MachineState) (query : s.query=2+26*slice.val)
    (rowRegister : s.registers 15=some (.bits 32 (sharedARow p c.thread))) :
    s.evalLdMatrix (geometry p) c.thread (memory p) (chosenOracle p c tail) loadAInstruction=
      .ok ((aData p c slice).next s (geometry p) c.thread) :=
  MachineState.evalLdMatrix_of_data _ _ _ _ _ _ _ _ (a_data_valid p c tail slice s query rowRegister)

#print axioms a_row_raw_aligned
#print axioms a_data_access
#print axioms a_data_valid
#print axioms eval_a_matrix
end AmpereTiledMatmul.Witness
