import Kernels.AmpereTiledMatmul.NativeGlobalStoreClassificationFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Recover the constructor and product payload of ANY classified actual
global store through the unchanged unique-program-point rule. -/
theorem classified_global_store_constructor (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (i : Fin 4) (id : Nat) (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).event? id=some event) (classified : GlobalStoreAt p thread i event access) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (outputStoreAddress p thread i) (outputStorePayload (outputProducts p initial a b pre thread active) i)=.ok access := by
  obtain ⟨knownAccess,knownId,made,knownHere⟩:=consistent_actual_output_store_event p profile initial a b pre larger extension e complete
    w constraints thread active i
  let point : ProgramPoint:=⟨(geometry p).threadId thread,92+15*(p.k.toNat/16)+i.val,0,0⟩
  have pointHere : (w.graph e).programPoint id=some point:=
    (w.graph e).program_point_of_event id event point actual classified.1
  have knownPoint : (w.graph e).programPoint knownId=some point:=by
    simp [ExecutionGraph.programPoint,knownHere,Event.programPoint,EventOrigin.programPoint,point]
  have sameId:=constraints.programPoints id knownId point pointHere knownPoint
  have canonical:=classified_global_store_memory p profile initial larger extension e w thread i id event access actual classified
  have knownMemory : (w.graph e).memory? knownId=some
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some knownAccess⟩:=by
    simp [ExecutionGraph.memory?,knownHere,Event.memory?]
  rw [sameId] at canonical
  have sameAccess : access=knownAccess:=
    Option.some.inj (congrArg MemoryOperation.write (Option.some.inj (canonical.symm.trans knownMemory)))
  rw [sameAccess]
  exact made

theorem classified_global_store_physical (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (i : Fin 4) (id : Nat) (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).event? id=some event) (classified : GlobalStoreAt p thread i event access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p).layout byte value) :
    ∃ j : Fin 4,byte=⟨2,4*outputElementIndex p thread i+j.val⟩ ∧
      value=realBytes .f32 (outputProducts p initial a b pre thread active i) j := by
  have made:=classified_global_store_constructor p profile initial a b pre larger extension e complete w constraints
    thread active i id event access actual classified
  exact global_access_physical_bytes p thread (outputStoreAddress p thread i)
    (outputStorePayload (outputProducts p initial a b pre thread active) i) 4 2
    (fun j=>4*outputElementIndex p thread i+j.val) access made
    (fun j=>output_store_byte_layout p initial a b pre thread active i j) byte value physical

#print axioms classified_global_store_constructor
#print axioms classified_global_store_physical
end AmpereTiledMatmul.NativeFrame
