import Kernels.AmpereTiledMatmul.NativeActualOutputStoreEventFrameProof
import Kernels.AmpereTiledMatmul.NativeGlobalWriteShapeFrameProof
import Kernels.AmpereTiledMatmul.GlobalWriteUniformityProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem classified_global_store_memory (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (i : Fin 4) (id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (here : (w.graph e).event? id=some event) (classified : GlobalStoreAt p thread i event access) :
    (w.graph e).memory? id=some
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩ := by
  simp [ExecutionGraph.memory?,here,Event.memory?,classified.2.1]

theorem graph_global_store_classification (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).memory? id=some operation)
    (written : operation.write=some access) (global : access.footprint.space=.global p.launch.device) :
    ∃ (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte) (i : Fin 4),
      tileInactive p thread p.m p.n=false ∧ (w.graph e).event? id=some event ∧ GlobalStoreAt p thread i event access := by
  obtain ⟨thread,active,entry,last,i,runEntry,here,sameAccess,_⟩:=
    graph_global_write_source p profile initial a b pre larger extension e complete w constraints id operation access actual written global
  have clock:=(actual_output_store_prefix_clock p profile initial a b pre larger extension e complete w constraints thread active 0 (by decide)).2
  simp only [Nat.add_zero] at clock
  rw [runEntry] at clock
  obtain ⟨size,aligned⟩:=output_access_shape p ⟨initial,a,b,pre,thread,active⟩ last i
  refine ⟨thread,_,i,active,here,?_,?_,?_,?_⟩
  · change EventOrigin.program ⟨(geometry p).threadId thread,entry.instruction+i.val,0,0⟩=_
    rw [clock]
  · rw [sameAccess]
  · rw [sameAccess];exact size
  · rw [sameAccess];exact aligned

#print axioms graph_global_store_classification
end AmpereTiledMatmul.NativeFrame
