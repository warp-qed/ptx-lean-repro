import Tests.Execution.MessagePassing.TraceProof
import Common.Proof.Execution.Memory.ScalarMemoryGraphRules

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def writerEvents : List (Event SymbolicByte) :=
  [⟨.program ⟨thread 0,0,0,0⟩,.threadStart⟩,
   ⟨.program ⟨thread 0,5,0,0⟩,.memory dataWrite⟩,
   ⟨.program ⟨thread 0,7,0,0⟩,.memory flagWrite⟩,
   ⟨.program ⟨thread 0,8,0,0⟩,.threadExit⟩]
def readerEvents (flag data : BitVec 32) : List (Event SymbolicByte) :=
  [⟨.program ⟨thread 1,0,0,0⟩,.threadStart⟩,
   ⟨.program ⟨thread 1,4,0,0⟩,.memory (flagRead flag)⟩,
   ⟨.program ⟨thread 1,5,0,0⟩,.memory (dataRead data)⟩,
   ⟨.program ⟨thread 1,6,0,0⟩,.threadExit⟩]
def graphPrefix (flag data : BitVec 32) : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch,.boundary .kernelStart⟩] ++ writerEvents ++ readerEvents flag data ++
    [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]

theorem complete_writer_events (e : ExecutionCandidate kernel) (complete : e.Complete) :
    e.threadEvents (coord 0) = writerEvents := by
  change (e.finalState (coord 0)).events = _
  rw [show e.finalState (coord 0) = exitState 0 writer7 from
    complete_writer_source (e.oracle (coord 0)) (e.steps (coord 0)) (complete (coord 0))]
  rfl

/-- The exact actual runtime prefix is recovered for arbitrary Oracle and
finite step counts. No message-passing outcome is selected at this stage. -/
theorem complete_source (e : ExecutionCandidate kernel) (complete : e.Complete) :
    ∃ flag data : BitVec 32,
      e.finalState (coord 1) = exitState 1 (reader5 flag data) ∧
      e.events = writerEvents ++ readerEvents flag data := by
  obtain ⟨flag, data, answer0, answer1, final⟩ := complete_reader_source
    (e.oracle (coord 1)) (e.steps (coord 1)) (complete (coord 1))
  have reader : e.threadEvents (coord 1) = readerEvents flag data := by
    change (e.finalState (coord 1)).events = _
    rw [show e.finalState (coord 1) = exitState 1 (reader5 flag data) from final]
    rfl
  refine ⟨flag, data, final, ?_⟩
  have coords : geometry.threadCoords = [coord 0,coord 1] := rfl
  change geometry.threadCoords.flatMap e.threadEvents = _
  rw [coords]
  simp only [List.flatMap_cons, List.flatMap_nil, complete_writer_events e complete, reader]
  rfl

def observationTail (e : ObservedExecution kernel) : List (Event SymbolicByte) :=
  e.domain.sites.map (fun site => observerEvent geometry.launch site (e.observed site.physical))

/-- The entire actual Observer domain is retained, in its supplied order.
Only the runtime prefix has fixed event indices. -/
theorem observed_events (e : ObservedExecution kernel) (flag data : BitVec 32)
    (source : e.execution.events = writerEvents ++ readerEvents flag data) :
    e.events = graphPrefix flag data ++ observationTail e := by
  simp only [ObservedExecution.events, source, graphPrefix, observationTail, ObservedExecution.observerEvents, List.append_assoc]

theorem access_resolves (cell : Fin 2) (stored : BitVec 32) (i : Fin 4) :
    memory.layout ((access cell stored).footprint.byteAt i) = some ⟨0,4*cell.val+i.val⟩ := by
  fin_cases cell <;> fin_cases i <;> rfl

theorem access_physical (cell : Fin 2) (stored : BitVec 32)
    (byte : PhysicalByte) (value : SymbolicByte) :
    (access cell stored).atPhysical memory.layout byte value ↔
      ∃ i : Fin 4, byte = ⟨0,4*cell.val+i.val⟩ ∧ value = integerBytes 4 stored i := by
  rw [MemoryAccess.atPhysical_iff_index]
  constructor
  · rintro ⟨i, resolved, payload⟩
    have same := Option.some.inj ((access_resolves cell stored i).symm.trans resolved)
    exact ⟨i, same.symm, payload.symm⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i, access_resolves cell stored i, rfl⟩

def context : ScalarMemoryRegime.GraphContext kernel :=
  {accepted := by decide
   parameterByte := fun _ => False
   parameterImage := by
     intro accessed space byte value physical
     rw [MemoryAccess.atPhysical_iff_index] at physical
     obtain ⟨i, resolved, _⟩ := physical
     have kind : (accessed.footprint.byteAt i).space = .kernelParam 0 0 := space
     simp [memory, kind] at resolved
   globalImage := by intros; trivial}

/-- Mixed-size applicability follows from actual scalar access validation
and API-synchronized Observer reads, not a supplied extra precondition. -/
theorem no_mixed (e : ObservedExecution kernel) (complete : e.execution.Complete)
    (witness : ConsistencyWitness) :
    (witness.graph e).toByteGraph.noMixedSizeRace (witness.graph e).po (witness.cause e) :=
  ScalarMemoryRegime.complete_no_mixed_size_race kernel context e complete
    witness.rf witness.co witness.sc witness.barriers witness.mbarriers

#print axioms complete_source
#print axioms observed_events
#print axioms access_physical
#print axioms no_mixed
end PTX.Model.Tests.MessagePassing
