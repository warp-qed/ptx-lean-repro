import Tests.Execution.TensorMapHistory.ControlEventProof
import Tests.Execution.TensorMapHistory.WitnessProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem barrier_history_positions (object : PhysicalByte) (index id : Nat)
    (position : ExecutionGraph.mbarrierPosition barrierMatching object index id) :
    object=barrierObject ∧
      ((index=0 ∧ id=173) ∨ (index=1 ∧ id=175) ∨ (index=2 ∧ id=183) ∨
        (index=3 ∧ id=184) ∨ (index=4 ∧ id=187)) := by
  by_cases same : object=barrierObject
  · subst object
    rcases index with _ | (_ | (_ | (_ | (_ | index)))) <;>
      simp_all [ExecutionGraph.mbarrierPosition,barrierMatching]
  · simp [ExecutionGraph.mbarrierPosition,barrierMatching,same] at position

theorem control_program_order (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (a b : Nat) (ar br : MBarrierRecord)
    (left : (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? a=some ar)
    (right : (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? b=some br)
    (edge : (w.graph (.stream (history profile first second) memoryPlan)).po a b) : a<b := by
  rcases actual_control_inventory w profile first second a ar left with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases actual_control_inventory w profile first second b br right with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp_all [ExecutionGraph.po,ExecutionGraph.programPoint,actual_init_control_event,actual_arrive_control_event,
      actual_complete_control_event,actual_wait_control_event,actual_invalid_control_event,
      initEvent,arriveEvent,completeEvent,waitEvent,invalidEvent,controlEvent,
      Event.programPoint,EventOrigin.programPoint,ProgramPoint.before]

theorem actual_control_protocol (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).MBarrierProtocol barrierMatching := by
  constructor
  · intro object
    by_cases same : object=barrierObject <;> simp [barrierMatching,same]
  · intro id record actual
    rcases actual_control_inventory w profile first second id record actual with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨barrierObject,0,actual_barrier_object_layout w profile first second ⟨4,by decide⟩,rfl⟩
    · exact ⟨barrierObject,1,actual_barrier_object_layout w profile first second ⟨6,by decide⟩,rfl⟩
    · exact ⟨barrierObject,2,actual_barrier_object_layout w profile first second ⟨14,by decide⟩,rfl⟩
    · exact ⟨barrierObject,3,actual_barrier_object_layout w profile first second ⟨15,by decide⟩,rfl⟩
    · exact ⟨barrierObject,4,actual_barrier_object_layout w profile first second ⟨18,by decide⟩,rfl⟩
  · intro object index id position
    obtain ⟨rfl,positions⟩:=barrier_history_positions object index id position
    rcases positions with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨initRecord,actual_init_record w profile first second,
        actual_barrier_object_layout w profile first second ⟨4,by decide⟩,by decide⟩
    · exact ⟨arriveRecord,actual_arrive_record w profile first second,
        actual_barrier_object_layout w profile first second ⟨6,by decide⟩,by decide⟩
    · exact ⟨completeRecord,actual_complete_record w profile first second,
        actual_barrier_object_layout w profile first second ⟨14,by decide⟩,by decide⟩
    · exact ⟨waitRecord,actual_wait_record w profile first second,
        actual_barrier_object_layout w profile first second ⟨15,by decide⟩,by decide⟩
    · exact ⟨invalidRecord,actual_invalid_record w profile first second,
        actual_barrier_object_layout w profile first second ⟨18,by decide⟩,by decide⟩
  · intro object
    by_cases same : object=barrierObject <;> simp [barrierMatching,same,barrierLife]
  · intro object index id record position actual
    obtain ⟨rfl,positions⟩:=barrier_history_positions object index id position
    rcases positions with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have equal : record=initRecord:=Option.some.inj (actual.symm.trans (actual_init_record w profile first second))
      subst record
      exact barrier_initialize_transition
    · have equal : record=arriveRecord:=Option.some.inj (actual.symm.trans (actual_arrive_record w profile first second))
      subst record
      exact barrier_arrive_transition
    · have equal : record=completeRecord:=Option.some.inj (actual.symm.trans (actual_complete_record w profile first second))
      subst record
      exact barrier_complete_transition
    · have equal : record=waitRecord:=Option.some.inj (actual.symm.trans (actual_wait_record w profile first second))
      subst record
      exact barrier_wait_transition
    · have equal : record=invalidRecord:=Option.some.inj (actual.symm.trans (actual_invalid_record w profile first second))
      subst record
      exact barrier_invalidate_transition
  · intro object i j a b left right edge
    obtain ⟨rfl,firstPos⟩:=barrier_history_positions object i a left
    have lastPos:=(barrier_history_positions barrierObject j b right).2
    have leftRecord : ∃ record,(w.graph (.stream (history profile first second) memoryPlan)).mbarrier? a=some record := by
      rcases firstPos with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact ⟨_,actual_init_record w profile first second⟩
      · exact ⟨_,actual_arrive_record w profile first second⟩
      · exact ⟨_,actual_complete_record w profile first second⟩
      · exact ⟨_,actual_wait_record w profile first second⟩
      · exact ⟨_,actual_invalid_record w profile first second⟩
    have rightRecord : ∃ record,(w.graph (.stream (history profile first second) memoryPlan)).mbarrier? b=some record := by
      rcases lastPos with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact ⟨_,actual_init_record w profile first second⟩
      · exact ⟨_,actual_arrive_record w profile first second⟩
      · exact ⟨_,actual_complete_record w profile first second⟩
      · exact ⟨_,actual_wait_record w profile first second⟩
      · exact ⟨_,actual_invalid_record w profile first second⟩
    obtain ⟨ar,ha⟩:=leftRecord
    obtain ⟨br,hb⟩:=rightRecord
    have before:=control_program_order w profile first second a b ar br ha hb edge
    rcases firstPos with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases lastPos with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · intro object index id record wait token position actual operation target
    rcases actual_control_inventory w profile first second id record actual with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [initRecord,arriveRecord,completeRecord,waitRecord,invalidRecord] at operation
    cases operation
    cases target
  · intro object index id record count drop tx noComplete token state position actual operation active positive
    rcases actual_control_inventory w profile first second id record actual with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [initRecord,arriveRecord,completeRecord,waitRecord,invalidRecord] at operation
    obtain ⟨rfl,positions⟩:=barrier_history_positions object index 175 position
    have only : index=1 := by
      rcases positions with ⟨_,bad⟩ | ⟨same,_⟩ | ⟨_,bad⟩ | ⟨_,bad⟩ | ⟨_,bad⟩ <;> omega
    subst index
    have same : state=⟨.v0,0,0,1,1,0,false,0⟩:=Option.some.inj active.symm
    subst state
    exact False.elim (Nat.lt_irrefl 0 positive)

#print axioms control_program_order
#print axioms actual_control_protocol
end PTX.Model.Tests.TensorMapHistory
