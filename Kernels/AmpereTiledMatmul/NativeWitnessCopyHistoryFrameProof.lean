import Kernels.AmpereTiledMatmul.NativeWitnessProgramRankFrameProof
import Common.Proof.Execution.Collectives.AsyncWaitLookupRules
import Common.Proof.Execution.Trace.FilteredRangePrefixRules

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop) (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (sc : Rel Nat)
include extension

theorem async_wait_lookup_eq :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).asyncWait?=
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).asyncWait? := by
  funext id
  rw [ExecutionGraph.async_wait_lookup_as_bind,ExecutionGraph.async_wait_lookup_as_bind]
  exact projected_lookup_eq p profile initial a b pre larger extension domain bytes ExecutionGraph.asyncWaitEventRecord?
    (by intro launch site value;rfl) id

theorem is_commit_iff (id : Nat) (family : AsyncFamily) :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).isCommit id family ↔
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).isCommit id family := by
  constructor <;> rintro ⟨event,point,found,origin,kind⟩
  · exact ⟨event,point,(native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc id event
      (by intro launch address;rw [origin];intro impossible;cases impossible)).mp found,origin,kind⟩
  · exact ⟨event,point,(native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc id event
      (by intro launch address;rw [origin];intro impossible;cases impossible)).mpr found,origin,kind⟩

/-- Count the same actual commits using po; additional observers are not
commits and cannot change dynamic async-group ranks. -/
theorem commits_before_eq (family : AsyncFamily) (id : Nat) :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).commitsBefore family id=
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).commitsBefore family id := by
  classical
  let g:=(observed p profile initial a b pre larger domain bytes).toGraph rf co sc
  let old:=(Witness.observed p profile initial a b pre).toGraph rf co sc
  let predicate:=fun commit=>decide (old.isCommit commit family ∧ old.po commit id)
  have absent : ∀ index,(coreEvents p profile initial a b pre larger).length ≤ index → predicate index=false:=by
    intro index outside
    apply decide_eq_false
    rintro ⟨⟨event,point,found,origin,kind⟩,_⟩
    have current:=(native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc index event
      (by intro launch address;rw [origin];intro impossible;cases impossible)).mpr found
    have bound:=native_event_in_core p profile initial a b pre larger domain bytes rf co sc index event current
      (by intro launch address;rw [origin];intro impossible;cases impossible)
    omega
  change ((List.range g.events.length).filter (fun commit=>decide (g.isCommit commit family ∧ g.po commit id))).length=
    ((List.range old.events.length).filter predicate).length
  have same : (fun commit=>decide (g.isCommit commit family ∧ g.po commit id))=predicate:=by
    funext commit
    rw [is_commit_iff p profile initial a b pre larger extension domain bytes rf co sc,
      program_order_eq p profile initial a b pre larger extension domain bytes rf co sc]
  have currentBound : (coreEvents p profile initial a b pre larger).length≤g.events.length:=
    core_length_le_observed p profile initial a b pre larger domain bytes
  have originalBound : (coreEvents p profile initial a b pre larger).length≤old.events.length:=
    original_core_length_le p profile initial a b pre larger extension
  rw [same,filter_range_eq_prefix predicate _ g.events.length currentBound absent,
    filter_range_eq_prefix predicate _ old.events.length originalBound absent]

theorem first_commit_iff (family : AsyncFamily) (issue commit : Nat) :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).firstCommit family issue commit ↔
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).firstCommit family issue commit := by
  unfold ExecutionGraph.firstCommit
  simp_rw [is_commit_iff p profile initial a b pre larger extension domain bytes rf co sc,
    program_order_eq p profile initial a b pre larger extension domain bytes rf co sc]

theorem required_group_iff (issue wait : Nat) :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).requiredGroup issue wait ↔
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).requiredGroup issue wait := by
  unfold ExecutionGraph.requiredGroup
  simp_rw [async_issue_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc,
    async_wait_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc,
    first_commit_iff p profile initial a b pre larger extension domain bytes rf co sc,
    program_order_eq p profile initial a b pre larger extension domain bytes rf co sc,
    commits_before_eq p profile initial a b pre larger extension domain bytes rf co sc]

theorem async_effect_iff (issue effect : Nat) :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).asyncEffectOf issue effect ↔
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).asyncEffectOf issue effect := by
  constructor <;> rintro ⟨point,record,event,issued,found,identity⟩
  · refine ⟨point,record,event,?_,?_,identity⟩
    · rw [←async_issue_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc];exact issued
    · exact (native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc effect event
        (by intro launch address origin;rw [origin] at identity;cases identity)).mp found
  · refine ⟨point,record,event,?_,?_,identity⟩
    · rw [async_issue_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc];exact issued
    · exact (native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc effect event
        (by intro launch address origin;rw [origin] at identity;cases identity)).mpr found

theorem async_effect_memory_eq (issue effect : Nat)
    (effectOf : ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).asyncEffectOf issue effect) :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).memory? effect=
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).memory? effect := by
  obtain ⟨point,record,event,_,found,identity⟩:=effectOf
  have oldFound:=(native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc effect event
    (by intro launch address origin;rw [origin] at identity;cases identity)).mp found
  simp only [ExecutionGraph.memory?,found,oldFound]

/-- Full group completion, including the actual required-group count and
read-only/full wait distinction, is preserved on the unchanged program. -/
theorem group_completion_iff (effect wait : Nat) :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).groupCompletionOrder effect wait ↔
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).groupCompletionOrder effect wait := by
  constructor <;> rintro ⟨issue,point,record,operation,required,effectOf,waited,memory,completion⟩
  · refine ⟨issue,point,record,operation,
      (required_group_iff p profile initial a b pre larger extension domain bytes rf co sc issue wait).mp required,
      (async_effect_iff p profile initial a b pre larger extension domain bytes rf co sc issue effect).mp effectOf,?_,?_,completion⟩
    · rw [←async_wait_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc];exact waited
    · rw [←async_effect_memory_eq p profile initial a b pre larger extension domain bytes rf co sc issue effect effectOf];exact memory
  · have currentEffect:=(async_effect_iff p profile initial a b pre larger extension domain bytes rf co sc issue effect).mpr effectOf
    refine ⟨issue,point,record,operation,
      (required_group_iff p profile initial a b pre larger extension domain bytes rf co sc issue wait).mpr required,currentEffect,?_,?_,completion⟩
    · rw [async_wait_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc];exact waited
    · rw [async_effect_memory_eq p profile initial a b pre larger extension domain bytes rf co sc issue effect currentEffect];exact memory

theorem copy_group_completion_iff (effect wait : Nat) :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).copyGroupCompletionOrder effect wait ↔
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).copyGroupCompletionOrder effect wait := by
  unfold ExecutionGraph.copyGroupCompletionOrder
  simp_rw [group_completion_iff p profile initial a b pre larger extension domain bytes rf co sc,
    async_wait_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc]

end
#print axioms commits_before_eq
#print axioms required_group_iff
#print axioms copy_group_completion_iff
end AmpereTiledMatmul.NativeWitness
