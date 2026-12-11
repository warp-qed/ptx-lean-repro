import Common.Proof.Execution.State.TensorMapReplaceEventRules
import Common.PTX.MemoryModel.ComponentConsistency

namespace PTX.Model.MachineState

/-- The actual successful instruction emits two different source facets in
one dynamic instruction. Their phase order is explicit, not list order. -/
theorem evalTensorMapReplace_separate_facets (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : TensorMapReplaceInstruction)
    (success : s.evalTensorMapReplace geometry thread environment oracle spec=.ok next) :
    ∃ data : TensorMapReplaceData,data.Valid s geometry thread environment oracle spec ∧
      next.events=s.events++
        [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
          .memory (data.readOperation (geometry.threadId thread))⟩,
         ⟨.program ⟨geometry.threadId thread,s.instruction,1,1⟩,
          .memory (data.writeOperation (geometry.threadId thread))⟩] ∧
      (⟨geometry.threadId thread,s.instruction,0,0⟩ : ProgramPoint).before
        ⟨geometry.threadId thread,s.instruction,1,1⟩ ∧
      ¬(data.readOperation (geometry.threadId thread)).isRMW ∧
      ¬(data.writeOperation (geometry.threadId thread)).isRMW := by
  obtain ⟨data,valid,rfl⟩:=evalTensorMapReplace_data_provenance s next geometry thread
    environment oracle spec success
  refine ⟨data,valid,rfl,⟨rfl,Or.inr ⟨rfl,by change 0<1;decide⟩⟩,?_,?_⟩
  · simp [TensorMapReplaceData.readOperation,MemoryOperation.isRMW]
  · simp [TensorMapReplaceData.writeOperation,MemoryOperation.isRMW]

/-- Both facets, whenever present in the SAME actual graph, retain their
internal source program order independently of global event numbering. -/
theorem replacement_facets_program_order (g : ExecutionGraph SymbolicByte)
    (data : TensorMapReplaceData) (thread : ThreadId) (instruction read write : Nat)
    (reading : g.event? read=some
      ⟨.program ⟨thread,instruction,0,0⟩,.memory (data.readOperation thread)⟩)
    (writing : g.event? write=some
      ⟨.program ⟨thread,instruction,1,1⟩,.memory (data.writeOperation thread)⟩) :
    g.po read write ∧ read≠write := by
  have order : g.po read write := by
    refine ⟨⟨thread,instruction,0,0⟩,⟨thread,instruction,1,1⟩,?_,?_,
      ⟨rfl,Or.inr ⟨rfl,by change 0<1;decide⟩⟩⟩
    · simp [ExecutionGraph.programPoint,reading,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,writing,Event.programPoint,EventOrigin.programPoint]
  refine ⟨order,?_⟩
  intro same
  subst write
  exact g.po_irreflexive read order

/-- In the original enabled-memory regime, the two ACTUAL source facets
cannot select the later write as the old-object read's source. This uses
only their source program order, same-address generic proxy visibility and
original CausalityReadBeforeWrite. The existing global guard is retained;
no noMixed/untainted condition is added to a Kernel Pre. -/
theorem replacement_facets_reject_later_write
    (context : ExecutionContext) (w : ConsistencyWitness)
    (accepted : CandidateConstraints context w)
    (applicable : (w.graph context).toByteGraph.noMixedSizeRace
      (w.graph context).po (w.cause context))
    (data : TensorMapReplaceData) (thread : ThreadId) (instruction read write : Nat)
    (reading : (w.graph context).event? read=some
      ⟨.program ⟨thread,instruction,0,0⟩,.memory (data.readOperation thread)⟩)
    (writing : (w.graph context).event? write=some
      ⟨.program ⟨thread,instruction,1,1⟩,.memory (data.writeOperation thread)⟩)
    (address : ByteAddress) (byte : PhysicalByte)
    (readCover : (w.graph context).accessesAddress read address byte)
    (writeCover : (w.graph context).accessesAddress write address byte)
    (readByte : (w.graph context).toByteGraph.readsByte read byte)
    (writeByte : ∃ value,(w.graph context).toByteGraph.writes write byte value) :
    ¬w.rf byte (.event write) read := by
  have order:=(replacement_facets_program_order (w.graph context) data thread instruction
    read write reading writing).1
  have baseOrder:w.base context read write := by
    cases context with
    | single observed=>
      exact (w.graph (.single observed)).po_into_wgmma_base w.barriers w.mbarriers order
    | stream trace plan=>
      exact Rel.TC.edge (Or.inl ((w.graph (.stream trace plan)).po_into_wgmma_base
        w.barriers w.mbarriers order))
  have readProxy : (w.graph context).memoryProxy read .generic := by
    refine ⟨data.readOperation thread,?_,rfl⟩
    simp [ExecutionGraph.memory?,reading,Event.memory?]
  have writeProxy : (w.graph context).memoryProxy write .generic := by
    refine ⟨data.writeOperation thread,?_,rfl⟩
    simp [ExecutionGraph.memory?,writing,Event.memory?]
  have bridge : (w.graph context).explicitProxyPreservedBase (w.base context) byte read write :=
    Or.inl ⟨address,address,.generic,.generic,readCover,writeCover,readProxy,writeProxy,
      Or.inl ⟨Or.inl ⟨rfl,baseOrder⟩,rfl,rfl,baseOrder⟩⟩
  have before:w.cause context byte read write := by
    cases context <;> exact Or.inl (Or.inl (Or.inl bridge))
  have rejected:=(accepted.enabled_memory_laws applicable).readBeforeWrite
    read write byte readByte writeByte before
  cases context <;> exact rejected

#print axioms evalTensorMapReplace_separate_facets
#print axioms replacement_facets_program_order
#print axioms replacement_facets_reject_later_write
end PTX.Model.MachineState
