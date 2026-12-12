import Kernels.AmpereTiledMatmul.NativeBarrierCompleteFrameProof
import Kernels.AmpereTiledMatmul.BarrierInventoryProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Bidirectional source inventory for actual enlarged-graph arrivals.
All arrival metadata follows from the complete real source trace. -/
theorem arrival_record_metadata (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (point : ProgramPoint) (use : BarrierUse)
    (member : (point,use)∈arrivalRecords (e.execution.threadEvents thread)) :
    point.thread=(geometry p).threadId thread ∧ use=⟨0,none,true⟩ ∧ point.slot=0 ∧ point.phase=0 := by
  rw [complete_arrival_records p profile initial a b pre larger extension e complete w constraints thread] at member
  cases active : tileInactive p thread p.m p.n with
  | false=>
    simp only [active,Bool.false_eq_true,reduceIte] at member
    exact loop_arrival_records_metadata p thread 75 (p.k.toNat/16) (point,use) member
  | true=>simp [active] at member


theorem source_arrival_has_graph_id (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (point : ProgramPoint) (use : BarrierUse)
    (member : (point,use)∈arrivalRecords (e.execution.threadEvents thread)) :
    ∃ id,(w.graph e).barrierArrival? id=some (point,use) := by
  obtain ⟨event,inThread,projected⟩:=List.mem_filterMap.mp member
  have eventEq:=arrival_projection_event_data event point use projected
  have raw : event∈e.execution.events:=(e.execution.event_mem event).mpr ⟨thread,inThread⟩
  have observed : event∈e.events:=by
    simp only [ObservedExecution.events,List.mem_append]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp observed
  refine ⟨id,?_⟩
  have graphHere : (w.graph e).event? id=some event:=here
  simp [ExecutionGraph.barrierArrival?,graphHere,eventEq,Event.barrierArrival?]

/-- Completeness in the reverse direction: any graph arrival assigned to this
actual thread belongs to its exact finite source inventory. -/

theorem graph_arrival_in_source_thread (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : (w.graph e).barrierArrival? id=some (point,use))
    (emitter : point.thread=(geometry p).threadId thread) :
    (point,use)∈arrivalRecords (e.execution.threadEvents thread) := by
  obtain ⟨event,here,origin,kind⟩:=(w.graph e).arrival_info id point use found
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw:=observed_program_event_in_execution e event point observed origin
  obtain ⟨actual,inActual⟩:=(e.execution.event_mem event).mp raw
  have projected : (point,use)∈arrivalRecords (e.execution.threadEvents actual):=
    List.mem_filterMap.mpr ⟨event,inActual,by simp [Event.barrierArrival?,origin,kind]⟩
  have metadata:=arrival_record_metadata p profile initial a b pre larger extension e complete w constraints actual point use projected
  have same : actual=thread:=(geometry p).threadId_injective (metadata.1.symm.trans emitter)
  simpa only [same] using projected


#print axioms arrival_record_metadata
#print axioms source_arrival_has_graph_id
#print axioms graph_arrival_in_source_thread
end AmpereTiledMatmul.NativeFrame
