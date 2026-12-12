import Kernels.AmpereTiledMatmul.NativeBarrierGenerationListFrameProof
import Kernels.AmpereTiledMatmul.BarrierGenerationAlignmentProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Original readiness, exit exemption and sparse generation order align
the real arrival sequences of active peer threads. No dense labels or
original-layout consistency premise is introduced. -/
theorem source_generation_eq_return (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (record : ProgramPoint × BarrierUse)
    (member : record∈arrivalRecords (e.execution.threadEvents thread)) (ret : Nat)
    (returned : (w.graph e).barrierReturn? ret=
      some (⟨record.1.thread,record.1.instruction,1,1⟩,record.2)) :
    arrivalGeneration (w.graph e) w.barriers record=w.barriers.generation ret := by
  have metadata:=arrival_record_metadata p profile initial a b pre larger extension e complete w constraints
    thread record.1 record.2 member
  obtain ⟨_,_,arrival,arrived,generation⟩:=
    constraints.barriers.pairedReturn ret ⟨record.1.thread,record.1.instruction,1,1⟩ record.2 returned
  change (w.graph e).barrierArrival? arrival=
    some (⟨record.1.thread,record.1.instruction,0,0⟩,record.2) at arrived
  rw [normalize_arrival_point record.1 metadata.2.2.1 metadata.2.2.2] at arrived
  exact (arrival_generation_of_actual _ _ constraints.programPoints arrival record.1 record.2 arrived).trans generation

/-- Readiness yields either a matching actual peer arrival or the precise
full-CTA exit exemption. No dense-generation assumption is used. -/
theorem source_generation_peer_ready (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first peer : ThreadCoord (geometry p))
    (sameCTA : ((geometry p).threadId peer).cta=((geometry p).threadId first).cta) :
    ∀ generation∈sourceGenerationList p profile initial larger e w first,
      generation∈sourceGenerationList p profile initial larger e w peer ∨
        ∀ other∈sourceGenerationList p profile initial larger e w peer,other<generation := by
  intro generation member
  unfold sourceGenerationList at member
  obtain ⟨record,recordMember,rfl⟩:=List.mem_map.mp member
  have metadata:=arrival_record_metadata p profile initial a b pre larger extension e complete w constraints
    first record.1 record.2 recordMember
  obtain ⟨ret,returned⟩:=source_arrival_has_graph_return p profile initial a b pre larger extension e complete w constraints first record recordMember
  have firstGeneration:=source_generation_eq_return p profile initial a b pre larger extension e complete w constraints first record recordMember ret returned
  have full : record.2.count=none:=by rw [metadata.2.1]
  have peerCTA : ((geometry p).threadId peer).cta=record.1.thread.cta:=
    sameCTA.trans (congrArg ThreadId.cta metadata.1).symm
  rcases constraints.barriers.ready ret ⟨record.1.thread,record.1.instruction,1,1⟩ record.2 returned full
    ((geometry p).threadId peer) ((geometry p).threadId_mem peer) peerCTA with arrived | exempt
  · obtain ⟨arrival,point,use,found,emitter,resource,generationEq⟩:=arrived
    have peerMember:=graph_arrival_in_source_thread p profile initial a b pre larger extension e complete w constraints peer arrival point use found emitter
    apply Or.inl
    unfold sourceGenerationList
    apply List.mem_map.mpr
    refine ⟨(point,use),peerMember,?_⟩
    exact (arrival_generation_of_actual _ _ constraints.programPoints arrival point use found).trans
      (generationEq.trans firstGeneration.symm)
  · apply Or.inr
    intro other peerMember
    unfold sourceGenerationList at peerMember
    obtain ⟨peerRecord,peerRecordMember,rfl⟩:=List.mem_map.mp peerMember
    obtain ⟨arrival,found⟩:=source_arrival_has_graph_id p profile initial larger e w peer peerRecord.1 peerRecord.2 peerRecordMember
    have peerMetadata:=arrival_record_metadata p profile initial a b pre larger extension e complete w constraints peer peerRecord.1 peerRecord.2 peerRecordMember
    have sameResource : peerRecord.2.resource=record.2.resource:=by rw [peerMetadata.2.1,metadata.2.1]
    have earlier:=exempt.2 arrival peerRecord.1 peerRecord.2 found peerMetadata.1 sameResource
    rw [arrival_generation_of_actual _ _ constraints.programPoints arrival peerRecord.1 peerRecord.2 found,firstGeneration]
    exact earlier

/-- Equal finite actual arrival counts and the original readiness/order rules
force the SAME sparse generation sequence in two active CTA threads. -/
theorem active_generation_lists_equal (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (sameCTA : ((geometry p).threadId first).cta=((geometry p).threadId second).cta) :
    sourceGenerationList p profile initial larger e w first=sourceGenerationList p profile initial larger e w second := by
  have firstOrder:=source_generations_ordered p profile initial a b pre larger extension e complete w constraints first
  have secondOrder:=source_generations_ordered p profile initial a b pre larger extension e complete w constraints second
  have lengths:=(active_source_generation_length p profile initial a b pre larger extension e complete w constraints first firstActive).trans
    (active_source_generation_length p profile initial a b pre larger extension e complete w constraints second secondActive).symm
  exact ExecutionGraph.barrier_generation_lists_equal _ _ firstOrder secondOrder lengths
    (source_generation_peer_ready p profile initial a b pre larger extension e complete w constraints first second sameCTA.symm)
    (source_generation_peer_ready p profile initial a b pre larger extension e complete w constraints second first sameCTA)

#print axioms source_generation_eq_return
#print axioms source_generation_peer_ready
#print axioms active_generation_lists_equal
end AmpereTiledMatmul.NativeFrame
