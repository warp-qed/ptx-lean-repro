import Kernels.AmpereTiledMatmul.NativeGlobalWriteShapeFrameProof
import Kernels.AmpereTiledMatmul.NativeObserverCompletionFrameProof
import Kernels.AmpereTiledMatmul.GlobalRaceUniformityProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Actual program reads cannot touch C. Real final Observer reads are
ordered after output stores, and remaining global-write races are uniform.
The enlarged domain is kept; no race-freedom premise is added. -/
theorem global_write_race_uniform (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (write other : Nat) (writeOperation : MemoryOperation SymbolicByte) (writeAccess : MemoryAccess SymbolicByte)
    (writeHere : (w.graph e).memory? write=some writeOperation)
    (written : writeOperation.write=some writeAccess)
    (global : writeAccess.footprint.space=.global p.launch.device)
    (race : (w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) write other) :
    (w.graph e).toByteGraph.uniformSize write other := by
  obtain ⟨writer,canonicalWrite,width,aligned⟩:=global_write_shape p profile initial a b pre larger extension
    e complete w constraints write writeOperation writeAccess writeHere written global
  obtain ⟨byte,conflict,noForward,_,_⟩:=race
  rcases conflict.2.2 with
      ⟨⟨writeValue,writeByte⟩,(⟨readValue,readByte⟩ | ⟨otherValue,otherWrite⟩)⟩ |
      ⟨⟨readValue,readByte⟩,⟨otherValue,otherWrite⟩⟩
  · have writePhysical:=weak_store_byte_physical (w.graph e) write _ writeAccess canonicalWrite byte writeValue writeByte
    have output:=graph_global_write_allocation_C p profile initial a b pre larger extension e complete w constraints
      write _ writeAccess byte writeValue canonicalWrite rfl global writePhysical
    obtain ⟨site,member,observed,sameByte⟩:=C_read_is_observer p profile initial a b pre larger extension e complete w constraints
      other byte readValue output readByte
    have writeAtSite : writeAccess.atPhysical larger.layout site.physical writeValue:=by
      change writeAccess.atPhysical larger.layout byte writeValue at writePhysical
      simpa only [sameByte] using writePhysical
    have cause:=global_write_cause_to_observer p profile initial a b pre larger extension e complete w constraints
      other write site member observed _ writeAccess canonicalWrite rfl global writeValue writeAtSite
    have unified : w.cause e site.physical write other:=by
      change (w.graph e).wgmmaAwareCause w.barriers w.mbarriers site.physical write other
      exact cause
    exact False.elim (noForward (by simpa only [sameByte] using unified))
  · have writePhysical:=weak_store_byte_physical (w.graph e) write _ writeAccess canonicalWrite byte writeValue writeByte
    have output:=graph_global_write_allocation_C p profile initial a b pre larger extension e complete w constraints
      write _ writeAccess byte writeValue canonicalWrite rfl global writePhysical
    obtain ⟨otherOperation,otherHere,otherAccess,otherWritten,physical⟩:=otherWrite
    have otherPhysical : otherAccess.atPhysical larger.layout byte otherValue:=by
      simpa only [ExecutionGraph.toByteGraph,ConsistencyWitness.graph,ObservedExecution.toGraph,extendedKernel,ByteGraph.layoutAt] using physical
    have otherGlobal:=graph_write_to_C_is_global p profile initial a b pre larger extension e complete w constraints other otherOperation otherAccess byte otherValue
      output otherHere otherWritten otherPhysical
    exact graph_global_writes_overlap_uniform p profile initial a b pre larger extension e complete w constraints
      write other _ otherOperation writeAccess otherAccess canonicalWrite otherHere rfl otherWritten global otherGlobal conflict.2.1
  · exact False.elim (weak_store_has_no_read (w.graph e) write _ writeAccess canonicalWrite byte readValue readByte)

#print axioms global_write_race_uniform
end AmpereTiledMatmul.NativeFrame
