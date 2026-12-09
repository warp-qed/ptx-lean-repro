import Common.PTX.MemoryModel.Protocols.AsyncGroups

namespace PTX.Model
universe u
namespace ExecutionGraph
variable {Byte : Type u}

/-- The domain of an rf edge is an actual byte-read and its source is an
actual write of that byte or initialization. This is endpoint typing, not
value agreement and not an order or SC-scheduler assumption. Tainted reads
need no value equality and need not be assigned a source by this predicate. -/
def rfEndpoints (g : ExecutionGraph Byte) : Prop :=
  ∀ byte source read, g.rf byte source read →
    g.toByteGraph.readsByte read byte ∧ g.toByteGraph.sourceExists byte source

/-- co is a relation on actual sources of the same physical byte.
Transitivity/comparability/value guarantees are separate memory laws. -/
def coEndpoints (g : ExecutionGraph Byte) : Prop :=
  ∀ byte source target, g.co byte source target →
    g.toByteGraph.sourceExists byte source ∧ g.toByteGraph.sourceExists byte target

/-- An async logical slot is an identity, not an enumeration position.
Distinct events cannot be assigned the same issuer/dynamic-instruction/
agent/slot tuple, including across different collective instances. -/
def uniqueAsyncOrigins (g : ExecutionGraph Byte) : Prop :=
  ∀ x y first last thread instruction agent slot,
    g.event? x = some first → g.event? y = some last →
    first.origin = .asynchronous thread instruction agent slot →
    last.origin = .asynchronous thread instruction agent slot → x = y

theorem rf_event_source_is_actual_write (g : ExecutionGraph Byte)
    (hstructure : g.rfEndpoints) (byte : PhysicalByte) (write read : Nat)
    (h : g.rf byte (.event write) read) :
    (∃ value, g.toByteGraph.writes write byte value) ∧ g.toByteGraph.readsByte read byte := by
  have hend := hstructure byte (.event write) read h
  exact ⟨hend.2,hend.1⟩

/-- Observation cannot acquire a fictitious nonwrite source through an
ill-typed rf edge. The through-RMW clause preserves both real endpoints. -/
theorem observation_has_actual_endpoints (g : ExecutionGraph Byte)
    (hstructure : g.rfEndpoints) (write read : Nat)
    (h : g.toByteGraph.Observation g.po write read) :
    (∃ byte value, g.toByteGraph.writes write byte value) ∧
      (∃ byte value, g.toByteGraph.reads read byte value) := by
  induction h with
  | direct _ hrf =>
      obtain ⟨byte,hrf⟩ := hrf
      have hend := hstructure byte _ _ hrf
      obtain ⟨written,hw⟩ := hend.2
      obtain ⟨observed,hr⟩ := hend.1
      exact ⟨⟨byte,written,hw⟩,⟨byte,observed,hr⟩⟩
  | throughRMW _ _ _ ihfirst ihlast =>
      exact ⟨ihfirst.1,ihlast.2⟩

theorem no_observation_from_nonwrite (g : ExecutionGraph Byte)
    (hstructure : g.rfEndpoints) (source read : Nat)
    (hreadonly : ∀ byte value, ¬ g.toByteGraph.writes source byte value) :
    ¬ g.toByteGraph.Observation g.po source read := by
  intro h
  obtain ⟨⟨byte,value,hw⟩,_⟩ := g.observation_has_actual_endpoints hstructure source read h
  exact hreadonly byte value hw

theorem async_origin_identity_is_unique (g : ExecutionGraph Byte)
    (hunique : g.uniqueAsyncOrigins) (x y : Nat) (first last : Event Byte)
    (thread : ThreadId) (instruction agent slot : Nat)
    (hx : g.event? x = some first) (hy : g.event? y = some last)
    (hfirst : first.origin = .asynchronous thread instruction agent slot)
    (hlast : last.origin = .asynchronous thread instruction agent slot) : x = y :=
  hunique x y first last thread instruction agent slot hx hy hfirst hlast

end ExecutionGraph
end PTX.Model
