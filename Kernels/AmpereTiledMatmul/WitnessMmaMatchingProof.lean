import Kernels.AmpereTiledMatmul.WitnessActualMmaProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Particular matching labels for the reconstructed source, read from
actual event program points. Consecutive labels are a WITNESS CHOICE,
not a restriction on arbitrary admitted executions. -/
noncomputable def sourceMmaMatching {launch : KernelLaunch}
    (e : ObservedExecution launch) : Mma16816Matching:=
  ⟨fun id=>match e.events[id]?.bind Event.programPoint with
    | some point=>(point.instruction-85)/15
    | none=>0⟩

theorem source_mma_generation {launch : KernelLaunch} (e : ObservedExecution launch)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record) (slice : Nat)
    (found : (e.toGraph rf co sc).mma16816? id=some (point,record))
    (clock : point.instruction=85+15*slice) :
    (sourceMmaMatching e).generation id=slice := by
  have pointHere:=mma_program_point (e.toGraph rf co sc) id point record found
  change (e.events[id]?.bind Event.programPoint)=some point at pointHere
  simp only [sourceMmaMatching,pointHere]
  rw [clock]
  omega

#print axioms source_mma_generation
end AmpereTiledMatmul.Witness
