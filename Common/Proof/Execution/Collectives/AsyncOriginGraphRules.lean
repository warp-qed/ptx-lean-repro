import Common.Proof.Execution.Collectives.AsyncOriginSlotRules
import Common.Proof.Execution.Trace.SourceIdentityGraphRules
namespace PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem state_source_async_origin_owner (thread : ThreadId) (state : MachineState)
    (property : StateSourceIdentity thread state) (origin : EventOrigin) (member : origin∈asyncOrigins state.events) :
    origin.participant=.gpuThread thread:=by
  obtain ⟨event,here,projection⟩:=List.mem_filterMap.mp member
  obtain ⟨equal,asynchronous⟩:=(Event.asyncOrigin?_some event origin).mp projection
  cases origin with
  | program point=>cases asynchronous
  | observer launch address=>cases asynchronous
  | boundary launch=>cases asynchronous
  | asynchronous issuer instruction agent slot=>
    obtain ⟨point,record,issue,same⟩:=property.2.known event here ⟨issuer,instruction,agent⟩ (by rw [equal];rfl)
    have owner:=(property.2.owner point record issue).1
    have issuerEq:=congrArg AsyncIdentity.issuer same
    have pointOwner:=property.1.owner point (List.mem_filterMap.mpr ⟨_,issue,rfl⟩)
    have actualOwner : issuer=thread:=issuerEq.symm.trans (owner.trans pointOwner)
    change Participant.gpuThread issuer=Participant.gpuThread thread
    rw [actualOwner]

theorem ExecutionGraph.uniqueAsyncOrigins_of_projection_nodup (g : ExecutionGraph SymbolicByte)
    (unique : (asyncOrigins g.events).Nodup) : g.uniqueAsyncOrigins:=by
  have pairs:=List.pairwise_filterMap.mp
    (show List.Pairwise (fun first last : EventOrigin=>first≠last)
      (g.events.filterMap Event.asyncOrigin?) from unique)
  intro first last left right issuer instruction agent slot leftHere rightHere leftOrigin rightOrigin
  have leftProjection : left.asyncOrigin?=some (.asynchronous issuer instruction agent slot):=
    (Event.asyncOrigin?_some left _).mpr ⟨leftOrigin,by rfl⟩
  have rightProjection : right.asyncOrigin?=some (.asynchronous issuer instruction agent slot):=
    (Event.asyncOrigin?_some right _).mpr ⟨rightOrigin,by rfl⟩
  obtain ⟨leftBound,leftValue⟩:=List.getElem?_eq_some_iff.mp leftHere
  obtain ⟨rightBound,rightValue⟩:=List.getElem?_eq_some_iff.mp rightHere
  by_contra different
  rcases Nat.lt_or_gt_of_ne different with earlier | later
  · have bad:=pairs.rel_getElem_of_lt leftBound rightBound earlier
    rw [leftValue,rightValue] at bad
    exact bad _ leftProjection _ rightProjection rfl
  · have bad:=pairs.rel_getElem_of_lt rightBound leftBound later
    rw [rightValue,leftValue] at bad
    exact bad _ rightProjection _ leftProjection rfl

/-- All launched thread inventories combine by issuer identity. No scheduler
or inter-thread ordering is assumed, and observer metadata is retained. -/
theorem observed_unique_async_origins {launch : KernelLaunch} (e : ObservedExecution launch)
    (each : ∀ thread,StateSourceSlotIdentity (launch.geometry.threadId thread) (e.execution.finalState thread))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (e.toGraph rf co sc).uniqueAsyncOrigins:=by
  have rawProjected : asyncOrigins e.execution.events=
      launch.geometry.threadCoords.flatMap (fun thread=>asyncOrigins (e.execution.finalState thread).events):=by
    simp only [asyncOrigins,ExecutionCandidate.events,ExecutionCandidate.threadEvents,List.filterMap_flatMap]
  have rawUnique : (asyncOrigins e.execution.events).Nodup:=by
    rw [rawProjected]
    apply List.nodup_flatMap.mpr
    refine ⟨by intro thread member;exact (each thread).2,?_⟩
    apply launch.geometry.threadCoords_nodup.imp
    intro first last different
    apply List.disjoint_left.mpr
    intro origin left right
    have leftOwner:=state_source_async_origin_owner _ _ (each first).1 origin left
    have rightOwner:=state_source_async_origin_owner _ _ (each last).1 origin right
    have sameThread:=Participant.gpuThread.inj (leftOwner.symm.trans rightOwner)
    exact different (launch.geometry.threadId_injective sameThread)
  have observerEmpty : asyncOrigins e.observerEvents=[]:=by
    apply List.filterMap_eq_nil_iff.mpr
    intro event member
    obtain ⟨site,siteHere,rfl⟩:=List.mem_map.mp member
    rfl
  have startEmpty : asyncOrigins
      [({origin:=.boundary launch.geometry.launch,kind:=.boundary .kernelStart}:Event SymbolicByte)]=[]:=rfl
  have endEmpty : asyncOrigins
      [({origin:=.boundary launch.geometry.launch,kind:=.boundary .kernelEnd}:Event SymbolicByte)]=[]:=rfl
  have projected : asyncOrigins e.events=asyncOrigins e.execution.events:=by
    simp only [ObservedExecution.events,asyncOrigins_append,observerEmpty,startEmpty,endEmpty,List.nil_append,List.append_nil]
  apply ExecutionGraph.uniqueAsyncOrigins_of_projection_nodup
  change (asyncOrigins e.events).Nodup
  rw [projected]
  exact rawUnique
#print axioms state_source_async_origin_owner
#print axioms ExecutionGraph.uniqueAsyncOrigins_of_projection_nodup
#print axioms observed_unique_async_origins
end PTX.Model
