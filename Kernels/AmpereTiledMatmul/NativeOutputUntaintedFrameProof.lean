import Kernels.AmpereTiledMatmul.NativeOutputByteUniquenessFrameProof
import Kernels.AmpereTiledMatmul.NativeObserverCompletionFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem global_write_no_race (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (write other : Nat) (writeOperation : MemoryOperation SymbolicByte) (writeAccess : MemoryAccess SymbolicByte)
    (writeHere : (w.graph e).memory? write=some writeOperation)
    (written : writeOperation.write=some writeAccess)
    (global : writeAccess.footprint.space=.global p.launch.device)
    : ¬(w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) write other := by
  intro race
  obtain ⟨writer,event,i,_,eventHere,classed⟩:=
    graph_global_store_classification p profile initial a b pre larger extension e complete w constraints
      write writeOperation writeAccess writeHere written global
  have canonicalWrite:=classified_global_store_memory p profile initial larger extension e w writer i write event writeAccess eventHere classed
  obtain ⟨byte,conflict,noForward,_,_⟩:=race
  rcases conflict.2.2 with
      ⟨⟨writeValue,writeByte⟩,(⟨readValue,readByte⟩ | ⟨otherValue,otherWrite⟩)⟩ |
      ⟨⟨readValue,readByte⟩,⟨otherValue,otherWrite⟩⟩
  · have writePhysical:=weak_store_byte_physical (w.graph e) write _ writeAccess canonicalWrite byte writeValue writeByte
    have output:=graph_global_write_allocation_C p profile initial a b pre larger extension e complete w constraints
      write _ writeAccess byte writeValue canonicalWrite rfl global writePhysical
    obtain ⟨site,member,observed,sameByte⟩:=C_read_is_observer p profile initial a b pre larger extension e complete w constraints
      other byte readValue output readByte
    change writeAccess.atPhysical larger.layout byte writeValue at writePhysical
    have writeAtSite : writeAccess.atPhysical larger.layout site.physical writeValue:=by
      simpa only [sameByte] using writePhysical
    have cause:=global_write_cause_to_observer p profile initial a b pre larger extension e complete w constraints
      other write site member observed _ writeAccess canonicalWrite rfl global writeValue writeAtSite
    have unified : w.cause e site.physical write other:=by
      change (w.graph e).wgmmaAwareCause w.barriers w.mbarriers site.physical write other
      exact cause
    exact noForward (by simpa only [sameByte] using unified)
  · have writePhysical:=weak_store_byte_physical (w.graph e) write _ writeAccess canonicalWrite byte writeValue writeByte
    have output:=graph_global_write_allocation_C p profile initial a b pre larger extension e complete w constraints
      write _ writeAccess byte writeValue canonicalWrite rfl global writePhysical
    have same:=(C_byte_writers_unique p profile initial a b pre larger extension e complete w constraints
      write other byte writeValue otherValue output writeByte otherWrite).1
    exact conflict.1 same
  · exact weak_store_has_no_read (w.graph e) write _ writeAccess canonicalWrite byte readValue readByte


theorem actual_C_write_no_race (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (write other : Nat) (byte : PhysicalByte) (value : SymbolicByte) (output : byte.allocation=2)
    (written : (w.graph e).toByteGraph.writes write byte value) :
    ¬(w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) write other := by
  obtain ⟨operation,actual,access,selected,physical⟩:=written
  have global:=graph_write_to_C_is_global p profile initial a b pre larger extension e complete w constraints write operation access byte value
    output actual selected physical
  exact global_write_no_race p profile initial a b pre larger extension e complete w constraints write other
    operation access actual selected global

theorem C_byte_untainted (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (read : Nat) (byte : PhysicalByte) (output : byte.allocation=2) :
    ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte := by
  rintro (⟨write,v,written,race,_⟩ | ⟨write,other,v,u,written,_,race,_⟩)
  · exact actual_C_write_no_race p profile initial a b pre larger extension e complete w constraints
      write read byte v output written (data_race_reversed (w.graph e) (w.cause e) read write race)
  · exact actual_C_write_no_race p profile initial a b pre larger extension e complete w constraints
      write other byte v output written race

#print axioms global_write_no_race
#print axioms C_byte_untainted
end AmpereTiledMatmul.NativeFrame
