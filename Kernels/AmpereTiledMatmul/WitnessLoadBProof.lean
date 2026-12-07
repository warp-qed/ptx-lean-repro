import Kernels.AmpereTiledMatmul.WitnessLoadAProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

noncomputable def bData (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) :
    MachineState.LdMatrixData loadBInstruction:=
  ⟨(sharedBRow p c.thread).setWidth 64,
    some ⟨.shared ((geometry p).threadId c.thread).cta,(sharedBRow p c.thread).setWidth 64⟩,
    EventOrder.identity 4,bValues p c slice,bMatrixAccess p c slice⟩

theorem b_row_raw_aligned (p : Params) (c : ActiveInput p)
    (provided : ((geometry p).threadId c.thread).lane.val<16) :
    ((sharedBRow p c.thread).setWidth 64).toNat%16=0 := by
  have aligned : ∀ lane : Fin 32,lane.val<16 → (512+2*bRowOffset lane)%16=0:=by decide
  have laneAlignment:=aligned ((geometry p).threadId c.thread).lane provided
  rw [BitVec.toNat_setWidth_of_le (by decide),
    shared_b_supplied_row_value p c.thread c.pre.fullWarps.2 provided]
  omega

theorem b_data_access (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (s : MachineState) (query : s.query=15+26*slice.val)
    (component : Fin 4) :
    MachineState.ldMatrixDataAccess s (geometry p) c.thread (memory p) (chosenOracle p c tail)
      loadBInstruction (bData p c slice).values component=
      .ok ((bData p c slice).accesses component) := by
  have addressAnswer : MachineState.readOracle (chosenOracle p c tail)
      (s.query+1+2+component.val)=.ok (.bits 64
        ((sharedBRow p (warpPeer p c.thread
          (bSelection ((geometry p).threadId c.thread).lane component).addressLane)).setWidth 64)):=by
    rw [query]
    have index : 15+26*slice.val+1+2+component.val=18+26*slice.val+component.val:=by omega
    rw [index]
    unfold MachineState.readOracle
    rw [chosen_b_address]
  unfold MachineState.ldMatrixDataAccess
  simp only [loadBInstruction,LdMatrixCount.registers]
  rw [addressAnswer]
  change (do
    let access ← MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread)
      .sharedCTA (bMatrixPointer p c.thread component) (bMatrixPayload p c slice component) 2
    if access.footprint.space != MemorySpace.shared ((geometry p).threadId c.thread).cta then
      throw (MachineFault.memory "ldmatrix data must belong to the executing CTA")
    return access)=.ok (bMatrixAccess p c slice component)
  rw [(b_matrix_access_valid p c slice component).1]
  simp only [bind,Except.bind,(b_matrix_access_valid p c slice component).2,
    bne_self_eq_false,Bool.false_eq_true,ite_false,pure,Except.pure]

/-- A real successful original ldmatrix.x2 instruction, without assuming
that any complete or consistent execution already exists. -/
theorem b_data_valid (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (s : MachineState) (query : s.query=15+26*slice.val)
    (rowRegister : s.registers 16=some (.bits 32 (sharedBRow p c.thread))) :
    (bData p c slice).Valid s ((bData p c slice).next s (geometry p) c.thread)
      (geometry p) c.thread (memory p) (chosenOracle p c tail) := by
  have rawSmall : ((sharedBRow p c.thread).setWidth 64).toNat<2^32:=by
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    exact (sharedBRow p c.thread).isLt
  have truncRaw:=truncate32_fixed ((sharedBRow p c.thread).setWidth 64) rawSmall
  constructor
  · rfl
  · exact Or.inr rfl
  · decide
  · simp [bData,loadBInstruction,MachineState.memoryPointer,MachineState.operand,
      MachineState.pointerBits,rowRegister,pure,Except.pure,bind,Except.bind]
  · simp [bData,loadBInstruction,memory,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncRaw]
  · intro provided
    have low : ((geometry p).threadId c.thread).lane.val<16:=provided
    exact ⟨⟨.shared ((geometry p).threadId c.thread).cta,(sharedBRow p c.thread).setWidth 64⟩,
      rfl,rfl,b_row_raw_aligned p c low,b_row_raw_aligned p c low⟩
  · rw [query]
    unfold MachineState.readEventOrder
    rw [chosen_b_order]
    rfl
  · intro matrix
    rw [query]
    have index : 15+26*slice.val+1+matrix.val=16+26*slice.val+matrix.val:=by omega
    rw [index]
    unfold MachineState.readOracle
    rw [chosen_b_packed p c tail slice matrix]
    rfl
  · exact b_data_access p c tail slice s query
  · rfl
  · rfl

theorem eval_b_matrix (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (s : MachineState) (query : s.query=15+26*slice.val)
    (rowRegister : s.registers 16=some (.bits 32 (sharedBRow p c.thread))) :
    s.evalLdMatrix (geometry p) c.thread (memory p) (chosenOracle p c tail) loadBInstruction=
      .ok ((bData p c slice).next s (geometry p) c.thread) :=
  MachineState.evalLdMatrix_of_data _ _ _ _ _ _ _ _ (b_data_valid p c tail slice s query rowRegister)

#print axioms b_row_raw_aligned
#print axioms b_data_access
#print axioms b_data_valid
#print axioms eval_b_matrix
end AmpereTiledMatmul.Witness
