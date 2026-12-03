import Kernels.AmpereTiledMatmul.MatrixLoadProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def mmaInstruction : Mma16816Instruction :=
  ⟨.f16,
    (fun i=>([49,50,51,52] : List Nat)[i.val]'(by exact i.isLt)),
    (fun i=>.register (([43,44,45,46] : List Nat)[i.val]'(by exact i.isLt))),
    (fun i=>.register (([47,48] : List Nat)[i.val]'(by exact i.isLt))),
    (fun i=>.register (([49,50,51,52] : List Nat)[i.val]'(by exact i.isLt)))⟩

theorem mma_source_fetch : program[84]?=some ⟨none,.mma16816 mmaInstruction⟩ := rfl

theorem actual_mma_at_visit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (s : MachineState) (hstart : runState p profile thread O index=s)
    (hpc : s.pc=84) (hs : s.status=.running) :
    ∃ (next : MachineState) (d : MachineState.MmaData),
      runState p profile thread O (index+1)=next ∧
      d.valid s next (geometry p) thread O mmaInstruction ∧
      next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧
      next.status=s.status ∧ next.query=s.query+4 ∧
      ∀ i : Fin 4,next.registers (mmaInstruction.destination i)=some (.real .f32 (d.result i)) := by
  have running : (runState p profile thread O index).status=.running:=by rw [hstart];exact hs
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
    O steps index hexit running
  obtain ⟨next,eval,run⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile (memory p) O steps index (.mma16816 mmaInstruction)
    hexit before running
    (by change program[(runState p profile thread O index).pc]?=_;rw [hstart,hpc];exact mma_source_fetch)
  change runState p profile thread O (index+1)=next at run
  change (runState p profile thread O index).evalMma16816 (geometry p) thread O
    mmaInstruction=.ok next at eval
  rw [hstart] at eval
  obtain ⟨d,valid⟩:=MachineState.evalMma16816_data_provenance s next (geometry p) thread O mmaInstruction eval
  have nextEq:=valid.2.2.2.2.2.2
  refine ⟨next,d,run,valid,?_,?_,?_,?_,?_⟩
  · rw [nextEq];rfl
  · rw [nextEq];rfl
  · rw [nextEq];rfl
  · rw [nextEq];rfl
  · intro i
    rw [nextEq]
    exact MachineState.MmaData.result_register d s (geometry p) thread mmaInstruction valid.2.1 i

private theorem packed_half_exact (values : Fin 2 → ℝ) :
    MachineState.packedHalf .f16 2 (.packedReal .f16 2 values)=.ok values := rfl

/-- The MMA inputs are exactly the packed register values produced by the two
actual ldmatrix instructions. Their mathematical matrix interpretation still
depends on the same-graph row-matching and memory-value proof. -/
theorem mma_reads_actual_loaded_operands (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (s next : MachineState)
    (dA : MachineState.LdMatrixData loadAInstruction)
    (dB : MachineState.LdMatrixData loadBInstruction) (d : MachineState.MmaData)
    (valid : d.valid s next (geometry p) thread O mmaInstruction)
    (regsA : ∀ i : Fin 4,s.registers (loadAInstruction.destination i)=
      some (.packedReal .f16 2 (dA.values i)))
    (regsB : ∀ i : Fin 2,s.registers (loadBInstruction.destination i)=
      some (.packedReal .f16 2 (dB.values i))) :
    d.a=dA.values ∧ d.b=dB.values := by
  constructor
  · funext i
    have actual:=valid.2.2.1 i
    change (s.operand (geometry p) thread (.register (loadAInstruction.destination i)) >>=
      MachineState.packedHalf .f16 2)=.ok (d.a i) at actual
    have expected : (s.operand (geometry p) thread (.register (loadAInstruction.destination i)) >>=
        MachineState.packedHalf .f16 2)=.ok (dA.values i) := by
      simp [MachineState.operand,regsA i,packed_half_exact,bind,Except.bind]
    exact Except.ok.inj (actual.symm.trans expected)
  · funext i
    have actual:=valid.2.2.2.1 i
    change (s.operand (geometry p) thread (.register (loadBInstruction.destination i)) >>=
      MachineState.packedHalf .f16 2)=.ok (d.b i) at actual
    have expected : (s.operand (geometry p) thread (.register (loadBInstruction.destination i)) >>=
        MachineState.packedHalf .f16 2)=.ok (dB.values i) := by
      simp [MachineState.operand,regsB i,packed_half_exact,bind,Except.bind]
    exact Except.ok.inj (actual.symm.trans expected)

#print axioms actual_mma_at_visit
#print axioms mma_reads_actual_loaded_operands
end AmpereTiledMatmul
