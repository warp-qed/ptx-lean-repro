import Kernels.AmpereTiledMatmul.CopyPublishProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def loadAInstruction : LdMatrixInstruction :=
  ⟨.four,false,.f16,.sharedCTA,⟨.register 15,0⟩,
    (fun i=>([43,44,45,46] : List Nat)[i.val]'(by exact i.isLt)),false⟩
def loadBInstruction : LdMatrixInstruction :=
  ⟨.two,false,.f16,.sharedCTA,⟨.register 16,0⟩,
    (fun i=>([47,48] : List Nat)[i.val]'(by exact i.isLt)),false⟩

theorem load_a_source_fetch : program[82]?=some ⟨none,.ldMatrix loadAInstruction⟩ := rfl
theorem load_b_source_fetch : program[83]?=some ⟨none,.ldMatrix loadBInstruction⟩ := rfl

theorem load_a_control (p : Params) (thread : ThreadCoord (geometry p))
    (d : MachineState.LdMatrixData loadAInstruction) (s : MachineState) :
    (d.next s (geometry p) thread).pc=s.pc+1 ∧
    (d.next s (geometry p) thread).instruction=s.instruction+1 ∧
    (d.next s (geometry p) thread).status=s.status ∧
    (d.next s (geometry p) thread).query=s.query+13 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem load_b_control (p : Params) (thread : ThreadCoord (geometry p))
    (d : MachineState.LdMatrixData loadBInstruction) (s : MachineState) :
    (d.next s (geometry p) thread).pc=s.pc+1 ∧
    (d.next s (geometry p) thread).instruction=s.instruction+1 ∧
    (d.next s (geometry p) thread).status=s.status ∧
    (d.next s (geometry p) thread).query=s.query+7 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem load_b_keeps_a_registers (p : Params) (thread : ThreadCoord (geometry p))
    (d : MachineState.LdMatrixData loadBInstruction) (s : MachineState) (i : Fin 4) :
    (d.next s (geometry p) thread).registers (loadAInstruction.destination i)=
      s.registers (loadAInstruction.destination i) := by
  change ((s.write 47 (.packedReal .f16 2 (d.values ⟨0,by decide⟩))).write 48
    (.packedReal .f16 2 (d.values ⟨1,by decide⟩))).registers (loadAInstruction.destination i)=_
  fin_cases i <;> simp [loadAInstruction,MachineState.write,PTX.put]


/-- This applies to any dynamic visit of PCs82/83, including all later K
iterations; no expected matrix values or read-source addresses are assumed. -/
theorem two_actual_matrix_loads (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (s : MachineState) (hstart : runState p profile thread O index=s)
    (hpc : s.pc=82) (hs : s.status=.running) :
    ∃ (sA sB : MachineState) (dA : MachineState.LdMatrixData loadAInstruction)
      (dB : MachineState.LdMatrixData loadBInstruction),
      runState p profile thread O (index+1)=sA ∧
      runState p profile thread O (index+2)=sB ∧
      dA.Valid s sA (geometry p) thread (memory p) O ∧
      dB.Valid sA sB (geometry p) thread (memory p) O ∧
      (∀ i : Fin 4,sB.registers (loadAInstruction.destination i)=
        some (.packedReal .f16 2 (dA.values i))) ∧
      (∀ i : Fin 2,sB.registers (loadBInstruction.destination i)=
        some (.packedReal .f16 2 (dB.values i))) ∧
      sB.pc=s.pc+2 ∧ sB.instruction=s.instruction+2 ∧
      sB.status=s.status ∧ sB.query=s.query+20 := by
  have running : (runState p profile thread O index).status=.running:=by rw [hstart];exact hs
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
    O steps index hexit running
  obtain ⟨sA,evalA,runA⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile (memory p) O steps index (.ldMatrix loadAInstruction)
    hexit before running
    (by change program[(runState p profile thread O index).pc]?=_;rw [hstart,hpc];exact load_a_source_fetch)
  change runState p profile thread O (index+1)=sA at runA
  change (runState p profile thread O index).evalLdMatrix (geometry p) thread (memory p) O
    loadAInstruction=.ok sA at evalA
  rw [hstart] at evalA
  obtain ⟨dA,validA⟩:=MachineState.evalLdMatrix_data_provenance s sA (geometry p) thread (memory p) O
    loadAInstruction evalA
  have frameA:=load_a_control p thread dA s
  have pcA : sA.pc=s.pc+1:=by rw [validA.nextState];exact frameA.1
  have statusA : sA.status=s.status:=by rw [validA.nextState];exact frameA.2.2.1
  have runningA : (runState p profile thread O (index+1)).status=.running:=by rw [runA,statusA];exact hs
  have beforeA:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
    O steps (index+1) hexit runningA
  obtain ⟨sB,evalB,runB⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile (memory p) O steps (index+1) (.ldMatrix loadBInstruction)
    hexit beforeA runningA
    (by change program[(runState p profile thread O (index+1)).pc]?=_;rw [runA,pcA,hpc];exact load_b_source_fetch)
  change runState p profile thread O (index+2)=sB at runB
  change (runState p profile thread O (index+1)).evalLdMatrix (geometry p) thread (memory p) O
    loadBInstruction=.ok sB at evalB
  rw [runA] at evalB
  obtain ⟨dB,validB⟩:=MachineState.evalLdMatrix_data_provenance sA sB (geometry p) thread (memory p) O
    loadBInstruction evalB
  have frameB:=load_b_control p thread dB sA
  refine ⟨sA,sB,dA,dB,runA,runB,validA,validB,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [validB.nextState,load_b_keeps_a_registers,validA.nextState]
    exact MachineState.LdMatrixData.result_register dA s (geometry p) thread validA.destinations i
  · intro i
    rw [validB.nextState]
    exact MachineState.LdMatrixData.result_register dB sA (geometry p) thread validB.destinations i
  · rw [validB.nextState,frameB.1,validA.nextState,frameA.1]
  · rw [validB.nextState,frameB.2.1,validA.nextState,frameA.2.1]
  · rw [validB.nextState,frameB.2.2.1,validA.nextState,frameA.2.2.1]
  · rw [validB.nextState,frameB.2.2.2,validA.nextState,frameA.2.2.2]

#print axioms load_b_keeps_a_registers
#print axioms two_actual_matrix_loads
end AmpereTiledMatmul
