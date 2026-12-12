import Kernels.AmpereTiledMatmul.NativeWitnessBarrierProtocolFrameProof
import Common.Proof.Observation.NonObserverProjectionRules
import Common.Proof.Execution.Collectives.AsyncProtocolLookupRules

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

theorem native_event_lookup_iff (id : Nat) (event : Event SymbolicByte)
    (native : ∀ launch address,event.origin≠.observer launch address) :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).event? id=some event ↔
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).event? id=some event := by
  change (observed p profile initial a b pre larger domain bytes).events[id]?=some event ↔
    (Witness.observed p profile initial a b pre).events[id]?=some event
  rw [←non_observer_event_lookup_iff _ id event native,←non_observer_event_lookup_iff _ id event native]
  rw [projected_lookup_eq p profile initial a b pre larger extension domain bytes nonObserverEvent
    (by intro launch site value;rfl) id]

theorem actual_program_points :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).uniqueProgramPoints := by
  intro first second point firstHere secondHere
  have same (id : Nat) :
      ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).programPoint id=
        ((Witness.observed p profile initial a b pre).toGraph rf co sc).programPoint id:=
    program_point_lookup_eq p profile initial a b pre larger extension domain bytes id
  exact Witness.observed_program_points p profile initial a b pre rf co sc first second point
    ((same first).symm.trans firstHere) ((same second).symm.trans secondHere)

theorem actual_async_origins :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).uniqueAsyncOrigins := by
  intro first second firstEvent secondEvent issuer clock agent slot firstHere secondHere firstOrigin secondOrigin
  have firstOld:=(native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc first firstEvent
    (by intro launch address;rw [firstOrigin];intro impossible;cases impossible)).mp firstHere
  have secondOld:=(native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc second secondEvent
    (by intro launch address;rw [secondOrigin];intro impossible;cases impossible)).mp secondHere
  exact Witness.observed_async_origins p profile initial a b pre rf co sc first second firstEvent secondEvent
    issuer clock agent slot firstOld secondOld firstOrigin secondOrigin

theorem async_issue_lookup_eq :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).asyncIssue?=
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).asyncIssue? := by
  funext id
  rw [ExecutionGraph.async_issue_lookup_as_bind,ExecutionGraph.async_issue_lookup_as_bind]
  exact projected_lookup_eq p profile initial a b pre larger extension domain bytes ExecutionGraph.asyncIssueEventRecord?
    (by intro launch site value;rfl) id

theorem actual_async_identities :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).AsyncIdentityRules := by
  have original:=Witness.observed_async_identities p profile initial a b pre rf co sc
  have same:=async_issue_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc
  refine ⟨?_,?_,?_⟩
  · simpa only [same] using original.issueOwner
  · simpa only [same] using original.unique
  · intro id event identity found identityHere
    have native : ∀ launch address,event.origin≠.observer launch address:=by
      intro launch address impossible
      rw [impossible] at identityHere
      cases identityHere
    have oldHere:=(native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc id event native).mp found
    obtain ⟨issue,point,record,effect,issued,effectHere,effectIdentity⟩:=original.knownEffect id event identity oldHere identityHere
    refine ⟨issue,point,record,effect,?_,?_,effectIdentity⟩
    · rw [same];exact issued
    · apply (native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc id effect _).mpr effectHere
      intro launch address impossible
      rw [impossible] at effectIdentity
      cases effectIdentity

end
#print axioms actual_program_points
#print axioms actual_async_origins
#print axioms actual_async_identities
end AmpereTiledMatmul.NativeWitness
