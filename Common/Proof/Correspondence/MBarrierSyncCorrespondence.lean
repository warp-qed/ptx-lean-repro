import Common.Proof.Correspondence.MBarrierSyncSpecification

namespace PTX.Model.MBarrierSyncSpecification
universe u
variable {Byte : Type u}

theorem release_iff (record : MBarrierRecord) : record.hasRelease=true ↔ Release record := by
  cases operation : record.operation with
  | «initialize» layout count => simp [MBarrierRecord.hasRelease,Release,operation]
  | invalidate => simp [MBarrierRecord.hasRelease,Release,operation]
  | wait wait => simp [MBarrierRecord.hasRelease,Release,operation]
  | update update token => cases update <;> simp [MBarrierRecord.hasRelease,Release,operation]

theorem acquire_iff (record : MBarrierRecord) : record.hasAcquire=true ↔ Acquire record := by
  cases operation : record.operation <;> simp [MBarrierRecord.hasAcquire,Acquire,operation]

theorem control_view (graph : ExecutionGraph Byte) (id : Nat) (record : MBarrierRecord) :
    graph.mbarrier? id=some record ↔
      ∃ event,graph.event? id=some event ∧ event.kind=.mbarrier record := by
  cases found : graph.event? id with
  | none => simp [ExecutionGraph.mbarrier?,found]
  | some event => cases kind : event.kind <;> simp [ExecutionGraph.mbarrier?,found,kind]

theorem event_scope_iff (po : Rel Nat) (first last : Nat) (left right : Event Byte)
    (source target : MBarrierRecord) (leftKind : left.kind=.mbarrier source)
    (rightKind : right.kind=.mbarrier target) :
    left.morallyStrong po first last right ↔ ScopeCompatible po first last left right source target := by
  simp [Event.morallyStrong,Event.memory?,Event.scope?,Event.proxy,leftKind,rightKind,
    ScopeCompatible,scope_includes_participant_iff_isa]

theorem scoped_pair_iff (graph : ExecutionGraph Byte) (first last : Nat)
    (source target : MBarrierRecord) (left : graph.mbarrier? first=some source)
    (right : graph.mbarrier? last=some target) :
    graph.strong first last ↔ ScopedPair graph first last source target := by
  obtain ⟨a,foundA,kindA⟩ := (control_view graph first source).mp left
  obtain ⟨b,foundB,kindB⟩ := (control_view graph last target).mp right
  constructor
  · rintro ⟨x,y,foundX,foundY,strong⟩
    have sameX : x=a := Option.some.inj (foundX.symm.trans foundA)
    have sameY : y=b := Option.some.inj (foundY.symm.trans foundB)
    subst x;subst y
    exact ⟨a,b,foundA,foundB,kindA,kindB,(event_scope_iff graph.po first last a b source target kindA kindB).mp strong⟩
  · rintro ⟨x,y,foundX,foundY,xKind,yKind,strong⟩
    exact ⟨x,y,foundX,foundY,(event_scope_iff graph.po first last x y source target xKind yKind).mpr strong⟩

theorem phase_synchronization_iff (graph : ExecutionGraph Byte) (matching : MBarrierMatching)
    (arrival waitId : Nat) : graph.mbarrierPhaseSW matching arrival waitId ↔
      PhaseSynchronization graph matching arrival waitId := by
  constructor
  · rintro ⟨object,ai,wi,source,target,wait,state,atSource,atTarget,before,sourceFound,targetFound,
      release,acquire,operation,active,epoch,observed,compatible⟩
    have waiting : wait.success=true ∧ target.semantics=.acquire := by
      simpa only [MBarrierRecord.hasAcquire,operation,Bool.and_eq_true,beq_iff_eq] using acquire
    exact ⟨object,ai,wi,source,target,wait,state,atSource,atTarget,before,sourceFound,targetFound,
      (release_iff source).mp release,operation,waiting.1,waiting.2,active,epoch,observed,
      (scoped_pair_iff graph arrival waitId source target sourceFound targetFound).mp compatible⟩
  · rintro ⟨object,ai,wi,source,target,wait,state,atSource,atTarget,before,sourceFound,targetFound,
      release,operation,success,acquire,active,epoch,observed,compatible⟩
    have acquiring : target.hasAcquire=true := by simp [MBarrierRecord.hasAcquire,operation,success,acquire]
    exact ⟨object,ai,wi,source,target,wait,state,atSource,atTarget,before,sourceFound,targetFound,
      (release_iff source).mpr release,acquiring,operation,active,epoch,observed,
      (scoped_pair_iff graph arrival waitId source target sourceFound targetFound).mpr compatible⟩

/-- Physical object identity follows from the actual common protocol
entries; it is not supplied as a new Kernel precondition. -/
theorem synchronized_object_and_qualifiers (graph : ExecutionGraph Byte) (matching : MBarrierMatching)
    (rules : graph.MBarrierProtocol matching) (arrival waitId : Nat)
    (synchronized : PhaseSynchronization graph matching arrival waitId) :
    ∃ object source target,graph.mbarrier? arrival=some source ∧ graph.mbarrier? waitId=some target ∧
      graph.layoutAt arrival source.address=some object ∧ graph.layoutAt waitId target.address=some object ∧
      source.qualifiersValid ∧ target.qualifiersValid := by
  obtain ⟨object,ai,wi,source,target,wait,state,atSource,atTarget,before,sourceFound,targetFound,_⟩ := synchronized
  obtain ⟨actualSource,actualFound,sourceMapped,sourceValid⟩ := rules.entries object ai arrival atSource
  obtain ⟨actualTarget,targetActualFound,targetMapped,targetValid⟩ := rules.entries object wi waitId atTarget
  have sourceEq : actualSource=source := Option.some.inj (actualFound.symm.trans sourceFound)
  have targetEq : actualTarget=target := Option.some.inj (targetActualFound.symm.trans targetFound)
  subst actualSource;subst actualTarget
  exact ⟨object,source,target,sourceFound,targetFound,sourceMapped,targetMapped,sourceValid,targetValid⟩

theorem completion_scope_iff (graph : ExecutionGraph Byte) (issue waitId : Nat)
    (target : MBarrierRecord) (waiting : graph.mbarrier? waitId=some target) :
    graph.bulkReleaseCompletionInScope issue waitId ↔ CompletionScope graph issue waitId := by
  constructor
  · rintro ⟨complete,owned,strong⟩
    obtain ⟨point,record,address,bytes,source,issued,mechanism,effect,found,remaining⟩ := owned
    exact ⟨complete,source,target,⟨point,record,address,bytes,source,issued,mechanism,effect,found,remaining⟩,
      found,waiting,(scoped_pair_iff graph complete waitId source target found waiting).mp strong⟩
  · rintro ⟨complete,source,actual,owned,found,actualFound,compatible⟩
    exact ⟨complete,owned,(scoped_pair_iff graph complete waitId source actual found actualFound).mpr compatible⟩

#print axioms release_iff
#print axioms acquire_iff
#print axioms event_scope_iff
#print axioms scoped_pair_iff
#print axioms phase_synchronization_iff
#print axioms synchronized_object_and_qualifiers
#print axioms completion_scope_iff
end PTX.Model.MBarrierSyncSpecification
