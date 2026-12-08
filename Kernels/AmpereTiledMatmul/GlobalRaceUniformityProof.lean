import Kernels.AmpereTiledMatmul.GlobalStoreObserverOrderingProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Original-Pre global-write races are uniform. Program reads cannot access
C; actual final Observer reads are API ordered after the real stores. -/
theorem global_write_race_uniform (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (write other : Nat) (writeOperation : MemoryOperation SymbolicByte) (writeAccess : MemoryAccess SymbolicByte)
    (writeHere : (w.graph e).memory? write=some writeOperation)
    (written : writeOperation.write=some writeAccess)
    (global : writeAccess.footprint.space=.global p.launch.device)
    (race : (w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) write other) :
    (w.graph e).toByteGraph.uniformSize write other := by
  obtain ⟨writer,event,i,_,eventHere,classed⟩:=
    graph_global_store_classification p profile initial a b pre e consistent complete w constraints
      write writeOperation writeAccess writeHere written global
  have canonicalWrite:=classified_global_store_memory p profile initial e w writer i write event writeAccess eventHere classed
  obtain ⟨byte,conflict,noForward,_,_⟩:=race
  rcases conflict.2.2 with
      ⟨⟨writeValue,writeByte⟩,(⟨readValue,readByte⟩ | ⟨otherValue,otherWrite⟩)⟩ |
      ⟨⟨readValue,readByte⟩,⟨otherValue,otherWrite⟩⟩
  · have writePhysical:=weak_store_byte_physical (w.graph e) write _ writeAccess canonicalWrite byte writeValue writeByte
    have output:=graph_global_write_allocation_C p profile initial a b pre e consistent complete w constraints
      write _ writeAccess byte writeValue canonicalWrite rfl global writePhysical
    obtain ⟨site,member,observed,sameByte⟩:=C_read_is_observer p profile initial a b pre e consistent complete w constraints
      other byte readValue output readByte
    have writeAtSite : writeAccess.atPhysical (memory p).layout site.physical writeValue:=by
      simpa only [sameByte,ConsistencyWitness.graph,ObservedExecution.toGraph,kernel,ExecutionGraph.layoutAt] using writePhysical
    have cause:=global_store_cause_to_observer p profile initial a b pre e consistent complete w constraints
      write other _ writeAccess canonicalWrite rfl global site member observed writeValue writeAtSite
    exact False.elim (noForward (by simpa only [sameByte] using cause))
  · have writePhysical:=weak_store_byte_physical (w.graph e) write _ writeAccess canonicalWrite byte writeValue writeByte
    have output:=graph_global_write_allocation_C p profile initial a b pre e consistent complete w constraints
      write _ writeAccess byte writeValue canonicalWrite rfl global writePhysical
    obtain ⟨otherOperation,otherHere,otherAccess,otherWritten,physical⟩:=otherWrite
    have otherPhysical : otherAccess.atPhysical (memory p).layout byte otherValue:=by
      simpa only [ExecutionGraph.toByteGraph,ConsistencyWitness.graph,ObservedExecution.toGraph,kernel,ByteGraph.layoutAt] using physical
    have otherGlobal:=graph_write_to_C_is_global p profile initial e w other otherOperation otherAccess byte otherValue
      output otherHere otherWritten otherPhysical
    exact graph_global_writes_overlap_uniform p profile initial a b pre e consistent complete w constraints
      write other _ otherOperation writeAccess otherAccess canonicalWrite otherHere rfl otherWritten global otherGlobal conflict.2.1
  · exact False.elim (weak_store_has_no_read (w.graph e) write _ writeAccess canonicalWrite byte readValue readByte)

#print axioms global_write_race_uniform
end AmpereTiledMatmul.Verification
