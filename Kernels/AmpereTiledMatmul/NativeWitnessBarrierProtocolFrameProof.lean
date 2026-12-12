import Kernels.AmpereTiledMatmul.NativeWitnessMatrixProtocolFrameProof
import Common.Proof.Execution.Collectives.BarrierProtocolLookupRules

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

theorem barrier_arrival_lookup_eq :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).barrierArrival?=
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).barrierArrival? := by
  funext id
  exact projected_lookup_eq p profile initial a b pre larger extension domain bytes Event.barrierArrival?
    (by intro launch site value;rfl) id

theorem barrier_return_lookup_eq :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).barrierReturn?=
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).barrierReturn? := by
  funext id
  exact projected_lookup_eq p profile initial a b pre larger extension domain bytes Event.barrierReturn?
    (by intro launch site value;rfl) id

theorem thread_exits_eq (thread : ThreadId) :
    (∃ id event point,((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).event? id=some event ∧
      event.origin=.program point ∧ point.thread=thread ∧ event.kind=.threadExit) ↔
    (∃ id event point,((Witness.observed p profile initial a b pre).toGraph rf co sc).event? id=some event ∧
      event.origin=.program point ∧ point.thread=thread ∧ event.kind=.threadExit) := by
  have same (id : Nat):=projected_lookup_eq p profile initial a b pre larger extension domain bytes
    threadExitPoint (by intro launch site value;rfl) id
  constructor
  · rintro ⟨id,event,point,found,origin,owner,kind⟩
    have selected:=(thread_exit_point_lookup_iff (observed p profile initial a b pre larger domain bytes).events id point).mpr
      ⟨event,found,origin,kind⟩
    obtain ⟨actual,here,actualOrigin,actualKind⟩:=
      (thread_exit_point_lookup_iff (Witness.observed p profile initial a b pre).events id point).mp
        ((same id).symm.trans selected)
    exact ⟨id,actual,point,here,actualOrigin,owner,actualKind⟩
  · rintro ⟨id,event,point,found,origin,owner,kind⟩
    have selected:=(thread_exit_point_lookup_iff (Witness.observed p profile initial a b pre).events id point).mpr
      ⟨event,found,origin,kind⟩
    obtain ⟨actual,here,actualOrigin,actualKind⟩:=
      (thread_exit_point_lookup_iff (observed p profile initial a b pre larger domain bytes).events id point).mp
        ((same id).trans selected)
    exact ⟨id,actual,point,here,actualOrigin,owner,actualKind⟩

theorem actual_barrier_protocol :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).FullCTABarrierRules (geometry p)
      (sourceBarrierMatching (observed p profile initial a b pre larger domain bytes)) := by
  rw [source_barrier_matching_eq p profile initial a b pre larger extension domain bytes]
  exact ExecutionGraph.full_cta_barrier_rules_of_lookup_eq _ _ (geometry p) _
    (barrier_arrival_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc)
    (barrier_return_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc)
    (program_order_eq p profile initial a b pre larger extension domain bytes rf co sc)
    (thread_exits_eq p profile initial a b pre larger extension domain bytes rf co sc)
    (Witness.observed_barrier_protocol p profile initial a b pre rf co sc)

end
#print axioms thread_exits_eq
#print axioms actual_barrier_protocol
end AmpereTiledMatmul.NativeWitness
