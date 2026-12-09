import Kernels.AmpereTiledMatmul.BarrierCompleteHistoryProof
import Common.Proof.Execution.Collectives.WgmmaObservedEventRules

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem loop_arrival_records_metadata (p : Params) (thread : ThreadCoord (geometry p)) (index count : Nat) :
    ∀ record∈loopArrivalRecords p thread index count,
      record.1.thread=(geometry p).threadId thread ∧ record.2=⟨0,none,true⟩ ∧
      record.1.slot=0 ∧ record.1.phase=0 := by
  induction count with
  | zero=>intro record member;simp [loopArrivalRecords] at member
  | succ count ih=>
    intro record member
    simp only [loopArrivalRecords,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with old | rfl | rfl
    · exact ih record old
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩

theorem loop_arrival_records_bounds (p : Params) (thread : ThreadCoord (geometry p)) (index count : Nat) :
    ∀ record∈loopArrivalRecords p thread index count,
      index+7≤record.1.instruction ∧ record.1.instruction< index+15*count := by
  induction count with
  | zero=>intro record member;simp [loopArrivalRecords] at member
  | succ count ih=>
    intro record member
    simp only [loopArrivalRecords,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with old | rfl | rfl
    · have previous:=ih record old
      constructor <;> omega
    · constructor <;> dsimp <;> omega
    · constructor <;> dsimp <;> omega

theorem loop_arrival_records_ordered (p : Params) (thread : ThreadCoord (geometry p)) (index count : Nat) :
    (loopArrivalRecords p thread index count).Pairwise
      (fun first last=>first.1.instruction<last.1.instruction) := by
  induction count with
  | zero=>exact List.Pairwise.nil
  | succ count ih=>
    rw [loopArrivalRecords]
    apply List.pairwise_append.mpr
    refine ⟨ih,?_,?_⟩
    · constructor
      · intro other member
        simp only [List.mem_singleton] at member
        subst other
        change index+15*count+7< index+15*count+11
        omega
      · constructor
        · intro other member;cases member
        · exact List.Pairwise.nil
    · intro first firstMember last lastMember
      have previous:=loop_arrival_records_bounds p thread index count first firstMember
      simp only [List.mem_cons,List.not_mem_nil,or_false] at lastMember
      rcases lastMember with rfl | rfl <;> dsimp <;> omega

theorem consistent_arrival_record_metadata (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (point : ProgramPoint) (use : BarrierUse)
    (member : (point,use)∈arrivalRecords (e.execution.threadEvents thread)) :
    point.thread=(geometry p).threadId thread ∧ use=⟨0,none,true⟩ ∧ point.slot=0 ∧ point.phase=0 := by
  rw [consistent_complete_arrival_records p profile initial a b pre e consistent complete w constraints thread] at member
  cases active : tileInactive p thread p.m p.n with
  | false=>
    simp only [active,Bool.false_eq_true,reduceIte] at member
    exact loop_arrival_records_metadata p thread 75 (p.k.toNat/16) (point,use) member
  | true=>simp [active] at member

theorem arrival_projection_event_data (event : Event SymbolicByte) (point : ProgramPoint) (use : BarrierUse)
    (projected : event.barrierArrival?=some (point,use)) :
    event=⟨.program point,.barrierArrive use⟩ := by
  cases event with
  | mk origin kind=>cases origin <;> cases kind <;> simp_all [Event.barrierArrival?]

theorem source_arrival_has_graph_id (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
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
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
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
  have metadata:=consistent_arrival_record_metadata p profile initial a b pre e consistent complete w constraints actual point use projected
  have same : actual=thread:=(geometry p).threadId_injective (metadata.1.symm.trans emitter)
  simpa only [same] using projected

#print axioms loop_arrival_records_metadata
#print axioms loop_arrival_records_bounds
#print axioms loop_arrival_records_ordered
#print axioms source_arrival_has_graph_id
#print axioms graph_arrival_in_source_thread
end AmpereTiledMatmul.Verification
