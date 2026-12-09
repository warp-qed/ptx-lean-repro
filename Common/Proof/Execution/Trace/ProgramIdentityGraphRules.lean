import Common.Proof.Execution.Trace.ProgramIdentityRules
import Common.PTX.Observation.Observation
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Thread-owned identities can be combined over ALL launched coordinates.
Disjointness is from logical thread identity,not an inter-thread schedule. -/
theorem observed_unique_program_points {launch : KernelLaunch} (e : ObservedExecution launch)
    (each : ∀ thread,StateProgramIdentity (launch.geometry.threadId thread) (e.execution.finalState thread))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (e.toGraph rf co sc).uniqueProgramPoints:=by
  have rawProjected : programPoints e.execution.events=
      launch.geometry.threadCoords.flatMap (fun thread=>programPoints (e.execution.finalState thread).events):=by
    simp only [programPoints,ExecutionCandidate.events,ExecutionCandidate.threadEvents,List.filterMap_flatMap]
  have rawNodup : (programPoints e.execution.events).Nodup:=by
    rw [rawProjected]
    apply List.nodup_flatMap.mpr
    refine ⟨by intro thread member;exact (each thread).nodup,?_⟩
    apply launch.geometry.threadCoords_nodup.imp
    intro first last distinct
    apply List.disjoint_left.mpr
    intro point firstMember lastMember
    have firstOwner:=(each first).owner point firstMember
    have lastOwner:=(each last).owner point lastMember
    exact distinct (launch.geometry.threadId_injective (firstOwner.symm.trans lastOwner))
  have observerEmpty : programPoints e.observerEvents=[]:=by
    apply List.filterMap_eq_nil_iff.mpr
    intro event member
    obtain ⟨site,siteHere,rfl⟩:=List.mem_map.mp member
    rfl
  have startEmpty : programPoints
      [({origin:=.boundary launch.geometry.launch,kind:=.boundary .kernelStart}:Event SymbolicByte)]=[]:=rfl
  have endEmpty : programPoints
      [({origin:=.boundary launch.geometry.launch,kind:=.boundary .kernelEnd}:Event SymbolicByte)]=[]:=rfl
  have projected : programPoints e.events=programPoints e.execution.events:=by
    simp only [ObservedExecution.events,programPoints_append,observerEmpty,startEmpty,endEmpty,List.nil_append,List.append_nil]
  apply (e.toGraph rf co sc).uniqueProgramPoints_of_filterMap_nodup
  change (programPoints e.events).Nodup
  rw [projected]
  exact rawNodup

#print axioms observed_unique_program_points
end PTX.Model
