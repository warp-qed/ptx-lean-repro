import Common.Proof.Correspondence.ConflictSpecification
import Common.Proof.Execution.Memory.MemoryDataRules

namespace PTX.Model.ExecutionGraph
open MachineState

/-- A successful ordinary load emits a well-formed, mapped operation at
its actual event position. Graph/environment layout equality is a
representation alignment, not an extra Kernel input assumption. -/
theorem evalLoad_conflict_prerequisites
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (load : ScalarLoad)
    (before after : List (Event SymbolicByte))
    (heval : s.evalLoad geometry thread environment oracle load=.ok next)
    (hevents : g.events=before++next.events++after)
    (hlayout : g.layoutAt (before.length+s.events.length)=environment.layout) :
    ∃ op, g.memory? (before.length+s.events.length)=some op ∧ op.wellFormed ∧
      ∀ access,(op.read=some access ∨ op.write=some access) →
        access.footprint.allocated (g.layoutAt (before.length+s.events.length)) := by
  obtain ⟨raw,value,encoded,access,_,_,_,haccess,_,_,event⟩ :=
    evalLoad_data_event_in_context g s next geometry thread environment oracle load
      before after heval hevents
  obtain ⟨_,_,_,original,_,_,_,_,_,_,_,_,shape,_⟩ :=
    evalLoad_data_provenance s next geometry thread environment oracle load heval
  refine ⟨_,event,?_,?_⟩
  · simpa only [MemoryOperation.wellFormed,Option.some.injEq,exists_eq',and_true,
      true_and] using shape
  · intro selected facet
    have same : selected=access := by
      rcases facet with reading | writing
      · exact (Option.some.inj reading).symm
      · cases writing
    subst selected
    rw [hlayout]
    exact makeMemoryAccess_allocated environment (geometry.threadId thread)
      load.space raw encoded encoded.size access haccess

/-- The same mapping obligation is supplied by the actual ordinary-store
guard, including its real graph event, without strengthening Pre. -/
theorem evalStore_conflict_prerequisites
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (store : ScalarStore)
    (before after : List (Event SymbolicByte))
    (heval : s.evalStore geometry thread environment store=.ok next)
    (hevents : g.events=before++next.events++after)
    (hlayout : g.layoutAt (before.length+s.events.length)=environment.layout) :
    ∃ op, g.memory? (before.length+s.events.length)=some op ∧ op.wellFormed ∧
      ∀ access,(op.read=some access ∨ op.write=some access) →
        access.footprint.allocated (g.layoutAt (before.length+s.events.length)) := by
  obtain ⟨raw,value,encoded,access,_,_,_,haccess,_,_,event⟩ :=
    evalStore_data_event_in_context g s next geometry thread environment store
      before after heval hevents
  obtain ⟨_,_,_,original,_,_,_,_,_,_,_,_,_,_,_,shape,_⟩ :=
    evalStore_data_provenance s next geometry thread environment store heval
  refine ⟨_,event,?_,?_⟩
  · simpa only [MemoryOperation.wellFormed,Option.some.injEq,exists_eq',and_true,
      true_and] using shape
  · intro selected facet
    have same : selected=access := by
      rcases facet with reading | writing
      · cases reading
      · exact (Option.some.inj writing).symm
    subst selected
    rw [hlayout]
    exact makeMemoryAccess_allocated environment (geometry.threadId thread)
      store.space raw encoded encoded.size access haccess

/-- Direct application to two actual successful ordinary instructions in
one graph. Other graph operations need no new shape/allocation assumptions.
This certifies conflict representation, not data-race/cause equivalence. -/
theorem evalStore_load_conflict_iff_virtual
    (g : ExecutionGraph SymbolicByte)
    (writeState writeNext readState readNext : MachineState)
    (geometry : LaunchGeometry) (writer reader : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (store : ScalarStore) (load : ScalarLoad)
    (beforeWrite afterWrite beforeRead afterRead : List (Event SymbolicByte))
    (writeSuccess : writeState.evalStore geometry writer environment store=.ok writeNext)
    (readSuccess : readState.evalLoad geometry reader environment oracle load=.ok readNext)
    (writeEvents : g.events=beforeWrite++writeNext.events++afterWrite)
    (readEvents : g.events=beforeRead++readNext.events++afterRead)
    (layout : g.layout=environment.layout)
    (fixed : g.eventLayouts=none := by first | assumption | rfl) :
    let x:=beforeWrite.length+writeState.events.length
    let y:=beforeRead.length+readState.events.length
    g.toByteGraph.conflict x y ↔ g.toByteGraph.VirtualConflictSpecification x y := by
  rcases g with ⟨events,contextLayout,initial,rf,co,sc,contexts⟩
  cases fixed
  let g : ExecutionGraph SymbolicByte := ⟨events,contextLayout,initial,rf,co,sc,none⟩

  obtain ⟨writeOp,writeFound,writeShape,writeMapped⟩ :=
    evalStore_conflict_prerequisites g writeState writeNext geometry writer environment
      store beforeWrite afterWrite writeSuccess writeEvents layout
  obtain ⟨readOp,readFound,readShape,readMapped⟩ :=
    evalLoad_conflict_prerequisites g readState readNext geometry reader environment
      oracle load beforeRead afterRead readSuccess readEvents layout
  apply ByteGraph.conflict_iff_virtual_specification
  · intro id op endpoint found
    rcases endpoint with same | same
    · subst id
      have equal : writeOp=op:=Option.some.inj (writeFound.symm.trans found)
      simpa only [←equal] using writeShape
    · subst id
      have equal : readOp=op:=Option.some.inj (readFound.symm.trans found)
      simpa only [←equal] using readShape
  · intro id op access endpoint found facet
    rcases endpoint with same | same
    · subst id
      have equal : writeOp=op:=Option.some.inj (writeFound.symm.trans found)
      subst op
      exact writeMapped access facet
    · subst id
      have equal : readOp=op:=Option.some.inj (readFound.symm.trans found)
      subst op
      exact readMapped access facet
  · rfl

#print axioms evalStore_load_conflict_iff_virtual
#print axioms evalLoad_conflict_prerequisites
#print axioms evalStore_conflict_prerequisites
end PTX.Model.ExecutionGraph
