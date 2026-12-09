import Common.Proof.Correspondence.ActualAddressIndexedMemoryCorrespondence

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- PTX9.4 §8.10.3's two simultaneous communications for morally-strong
read R/write W,on bytes accessed by BOTH. Initialization is an explicit
possible earlier source. This definition does not invoke SingleCopyAtomicity. -/
def ISASingleCopyForbiddenCommunications (graph : ExecutionGraph Byte) (read write : Nat) : Prop :=
  ∃ observed earlier source,
    graph.toByteGraph.readsByte read observed ∧ graph.toByteGraph.readsByte read earlier ∧
    (∃ value,graph.toByteGraph.writes write observed value) ∧
    (∃ value,graph.toByteGraph.writes write earlier value) ∧
    graph.toByteGraph.sourceExists earlier source ∧
    graph.rf observed (.event write) read ∧ graph.rf earlier source read ∧
    graph.co earlier source (.event write)

def ISASingleCopyAtomicitySpecification (graph : ExecutionGraph Byte) : Prop :=
  ∀ read write,graph.toByteGraph.strong graph.po read write →
    graph.toByteGraph.virtualOverlap read write →
      ¬graph.ISASingleCopyForbiddenCommunications read write

/-- PTX9.4 §8.10.3 RMW clause:an atomic A cannot BOTH read a source
co-before W on one shared byte and follow W in co on a shared byte.
This keeps the one-operation read/write facets of A and the byte pair. -/
def ISARMWForbiddenCommunications (graph : ExecutionGraph Byte) (atomic write : Nat) : Prop :=
  ∃ followed earlier source,
    (∃ value,graph.toByteGraph.writes atomic followed value) ∧
    (∃ value,graph.toByteGraph.writes write followed value) ∧
    graph.toByteGraph.readsByte atomic earlier ∧
    (∃ value,graph.toByteGraph.writes write earlier value) ∧
    graph.toByteGraph.sourceExists earlier source ∧
    graph.rf earlier source atomic ∧ graph.co earlier source (.event write) ∧
    graph.co followed (.event write) (.event atomic)

def ISARMWAtomicitySpecification (graph : ExecutionGraph Byte) : Prop :=
  ∀ atomic write,graph.toByteGraph.rmw atomic → graph.toByteGraph.strong graph.po atomic write →
    graph.toByteGraph.virtualOverlap atomic write → ¬graph.ISARMWForbiddenCommunications atomic write

end PTX.Model.ExecutionGraph
