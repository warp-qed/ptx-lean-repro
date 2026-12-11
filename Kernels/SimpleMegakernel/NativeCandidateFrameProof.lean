import Kernels.SimpleMegakernel.NativeRunFrameProof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

def extendedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) : KernelLaunch :=
  { kernel p profile initial with memory := larger }

def originalCandidate {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {larger : MemoryEnvironment} (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    ExecutionCandidate (kernel p profile initial) := ⟨candidate.oracle, candidate.steps⟩

theorem finalState_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger))
    (thread : ThreadCoord geometry) :
    (originalCandidate candidate).finalState thread = candidate.finalState thread := by
  change MachineState.run program geometry thread profile (memory p) (candidate.oracle thread)
      (candidate.steps thread) =
    MachineState.run program geometry thread profile larger (candidate.oracle thread) (candidate.steps thread)
  rw [coord_normal_form thread]
  exact run_eq p initial pre larger extension _ profile _ _

theorem complete_iff (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    (originalCandidate candidate).Complete ↔ candidate.Complete := by
  constructor
  · intro complete thread
    rw [← finalState_eq p profile initial pre larger extension candidate thread]
    exact complete thread
  · intro complete thread
    rw [finalState_eq p profile initial pre larger extension candidate thread]
    exact complete thread

theorem program_events_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    (originalCandidate candidate).events = candidate.events := by
  change geometry.threadCoords.flatMap (fun thread => ((originalCandidate candidate).finalState thread).events) =
    geometry.threadCoords.flatMap (fun thread => (candidate.finalState thread).events)
  congr 1
  funext thread
  exact congrArg MachineState.events (finalState_eq p profile initial pre larger extension candidate thread)


/-- Complete states are the actual old source normal forms,via the proved
all-Oracle run equality,not an assumed graph or intended ticket assignment. -/
theorem complete_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete) (t : Tid) :
    ∃ d : ThreadData,d.valid p t ∧ d.matchesLaunchAndQueries p (e.execution.oracle (coord t)) ∧
      e.execution.finalState (coord t)=d.final t := by
  obtain ⟨d,valid,answers,final⟩ := complete_run_normal_form p profile t
    (e.execution.oracle (coord t)) (e.execution.steps (coord t))
    ((complete_iff p profile initial pre larger extension e.execution).mpr complete (coord t))
  exact ⟨d,valid,answers,(finalState_eq p profile initial pre larger extension e.execution (coord t)).symm.trans final⟩

theorem cell_byte_resolves (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (cell : Cell) (word : Word) (i : Fin 4) :
    larger.layout ((cellAccess p cell word (pre.noWrap cell)).footprint.byteAt i)=
      some ⟨allocation cell,i.val⟩ :=
  extension.layout _ _ (SimpleMegakernel.Unified.cell_byte_resolves p initial pre cell word i)

theorem cell_physical_index (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (cell : Cell) (word : Word) (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (cellAccess p cell word (pre.noWrap cell)).atPhysical larger.layout byte value) :
    ∃ i : Fin 4,byte=⟨allocation cell,i.val⟩ ∧ value=integerBytes 4 word i := by
  have old := (extension.memoryAccess_physical_iff (thread 0) .global
    (BitVec.ofNat 64 (p.base cell)) ⟨4,by decide,integerBytes 4 word⟩ 4
    (cellAccess p cell word (pre.noWrap cell)) (cell_access_valid p initial pre cell 0 word) byte value).mpr physical
  exact SimpleMegakernel.Unified.cell_physical_index p initial pre cell word byte value old

theorem parameter_access_allocation (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (slot : Fin 3) (value : BitVec 64) (byte : PhysicalByte) (readValue : SymbolicByte)
    (h : (parameterAccess slot value).atPhysical larger.layout byte readValue) : byte.allocation=3 := by
  rw [MemoryAccess.atPhysical_iff_index] at h
  obtain ⟨i,mapped,_⟩ := h
  have indexBound := i.isLt
  have slotBound := slot.isLt
  have baseBound := parameterOffset_nat slot
  have byteNat : ((parameterAccess slot value).footprint.byteAt i).offset.toNat =
      8 * slot.val + i.val := by
    simp only [parameterAccess,Footprint.byteAt]
    rw [BitVec.toNat_ofNat]
    rw [baseBound]
    exact Nat.mod_eq_of_lt (by change i.val < 8 at indexBound; omega)
  have old : (memory p).layout ((parameterAccess slot value).footprint.byteAt i) =
      some ⟨3,8 * slot.val + i.val⟩ := by
    change (if ((parameterAccess slot value).footprint.byteAt i).offset.toNat < 24
      then some (⟨3,((parameterAccess slot value).footprint.byteAt i).offset.toNat⟩ : PhysicalByte) else none) = _
    rw [byteNat,if_pos (show 8 * slot.val + i.val < 24 by
      change i.val < 8 at indexBound;omega)]
  have same := Option.some.inj ((extension.layout _ _ old).symm.trans mapped)
  exact (congrArg PhysicalByte.allocation same).symm


#print axioms finalState_eq
#print axioms complete_iff
#print axioms program_events_eq
#print axioms complete_data
#print axioms parameter_access_allocation
end SimpleMegakernel.Unified.NativeFrame
