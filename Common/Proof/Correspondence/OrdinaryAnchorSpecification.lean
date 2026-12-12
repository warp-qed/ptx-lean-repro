import Common.Proof.Correspondence.MemoryStrengthSpecification
import Common.PTX.MemoryModel.Relations.Ordering

namespace PTX.Model.OrdinaryAnchorSpecification
universe u
variable {Byte : Type u}

/-- Scope of this comparison: actual ordinary memory or ordinary fence
anchors of §8.8/8.9.3. Other control events retain their existing protocols. -/
def Anchor (event : Event Byte) : Prop :=
  (∃ memory, event.kind = .memory memory) ∨
    ∃ semantics scope, event.kind = .fence semantics scope

/-- Table20 strong qualifiers and §8.5 scope sets, without Event.scope?.
Every represented ordinary fence form is a strong operation. -/
def StrongScope (event : Event Byte) (scope : Scope) : Prop :=
  match event.kind with
  | .memory memory => ISAStrongMemoryScope memory.attributes scope
  | .fence _ declared => declared = scope
  | _ => False

def ProxyTag (event : Event Byte) : Proxy :=
  match event.kind with
  | .memory memory => memory.attributes.proxy
  | _ => .generic

/-- The third §8.7 clause applies only when both anchors access memory.
A fence has no invented address interval. Virtual aliases stay distinct. -/
def CompleteMemoryOverlap (left right : Event Byte) : Prop :=
  match left.kind, right.kind with
  | .memory first, .memory last =>
      ∀ a b, (first.read = some a ∨ first.write = some a) →
        (last.read = some b ∨ last.write = some b) →
        a.footprint.completelyOverlap b.footprint
  | _, _ => True

/-- Literal three-clause §8.7 test, with explicit strong qualifiers and
mutual scope inclusion. Same-thread po may order weak ordinary memory. -/
def MoralStrength (po : Rel Nat) (first last : Nat) (left right : Event Byte) : Prop :=
  (po first last ∨ po last first ∨
    ∃ leftScope rightScope, StrongScope left leftScope ∧ StrongScope right rightScope ∧
      ISAScopeContains leftScope left.origin.participant right.origin.participant ∧
      ISAScopeContains rightScope right.origin.participant left.origin.participant) ∧
  ProxyTag left = ProxyTag right ∧ CompleteMemoryOverlap left right

/-- Real event endpoints are retained; absent events cannot become anchors. -/
def Strong (graph : ExecutionGraph Byte) (first last : Nat) : Prop :=
  ∃ left right, graph.event? first = some left ∧ graph.event? last = some right ∧
    Anchor left ∧ Anchor right ∧ MoralStrength graph.po first last left right

end PTX.Model.OrdinaryAnchorSpecification
