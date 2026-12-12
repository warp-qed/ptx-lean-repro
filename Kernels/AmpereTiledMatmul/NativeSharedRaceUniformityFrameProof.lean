import Kernels.AmpereTiledMatmul.NativeSharedOverlapFrameProof
import Kernels.AmpereTiledMatmul.SharedRaceUniformityProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Any actual shared-write race in the full enlarged graph is uniform.
Mixed copy/ldmatrix pairs are ordered by the actual completion and barrier
protocols; same-kind write races are not assumed absent. -/
theorem shared_write_race_uniform (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (write other : Nat) (writeOperation : MemoryOperation SymbolicByte) (writeAccess : MemoryAccess SymbolicByte)
    (cta : CTAId) (writeHere : (w.graph e).memory? write=some writeOperation)
    (written : writeOperation.write=some writeAccess)
    (shared : writeAccess.footprint.space=.shared cta)
    (race : (w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) write other) :
    (w.graph e).toByteGraph.uniformSize write other := by
  obtain ⟨byte,conflict,noForward,noBackward,_⟩:=race
  obtain ⟨writer,canonicalWrite⟩:=graph_shared_selected_operation p profile initial a b pre larger extension e complete w constraints
    write writeOperation writeAccess cta writeHere (Or.inr written) shared
  rcases canonicalWrite with impossibleLoad | canonicalWrite
  · have same:=Option.some.inj (writeHere.symm.trans impossibleLoad)
    rw [same] at written
    cases written
  · obtain ⟨thread,access,accessSpace,canonicalOther⟩:=shared_write_overlap_other_operation p profile initial a b pre larger extension e complete
      w constraints write other writeOperation writeAccess cta writeHere written shared conflict.2.1
    rcases canonicalOther with canonicalLoad | canonicalStore
    · rcases conflict.2.2 with
        ⟨⟨writeValue,writeByte⟩,(⟨readValue,readByte⟩ | ⟨otherValue,otherWrite⟩)⟩ |
        ⟨⟨readValue,readByte⟩,⟨otherValue,otherWrite⟩⟩
      · have writePhysical:=weak_store_byte_physical (w.graph e) write _ writeAccess canonicalWrite byte writeValue writeByte
        have readPhysical:=weak_load_byte_physical (w.graph e) other _ access canonicalLoad byte readValue readByte
        have ordered:=graph_shared_write_read_cause p profile initial a b pre larger extension e complete w constraints
          write other _ _ writeAccess access cta byte writeValue readValue canonicalWrite canonicalLoad rfl rfl
          shared accessSpace writePhysical readPhysical
        rcases ordered with forward | backward
        · exact False.elim (noForward forward)
        · exact False.elim (noBackward backward)
      · exact False.elim (weak_load_has_no_write (w.graph e) other _ access canonicalLoad byte otherValue otherWrite)
      · exact False.elim (weak_store_has_no_read (w.graph e) write _ writeAccess canonicalWrite byte readValue readByte)
    · exact graph_shared_writes_overlap_uniform p profile initial a b pre larger extension e complete w constraints
        write other _ _ writeAccess access cta canonicalWrite canonicalStore rfl rfl shared accessSpace conflict.2.1

#print axioms shared_write_race_uniform
end AmpereTiledMatmul.NativeFrame
