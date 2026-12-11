import Common.PTX.MemoryModel.Relations.Ordering

namespace PTX.Model.OrdinaryAcquireReleaseSpecification
variable {Byte : Type}

/-- A real memory event and its selected write facet, with a strong scope.
No reads-from, value or output property is included. -/
def StrongWrite (g : ExecutionGraph Byte) (id : Nat) : Prop :=
  ∃ memory access scope, g.memory? id = some memory ∧ memory.write = some access ∧
    memory.attributes.effectiveScope = some scope

/-- Table20 excludes reduction's internal RMW read from acquire anchors. -/
def StrongRead (g : ExecutionGraph Byte) (id : Nat) : Prop :=
  ∃ memory access scope, g.memory? id = some memory ∧ memory.read = some access ∧
    memory.kind ≠ .reduction ∧ memory.attributes.effectiveScope = some scope

def ReleaseMemory (g : ExecutionGraph Byte) (id : Nat) : Prop :=
  ∃ memory access, g.memory? id = some memory ∧ memory.write = some access ∧
    (memory.attributes.semantics = .release ∨ memory.attributes.semantics = .acqRel)

def AcquireMemory (g : ExecutionGraph Byte) (id : Nat) : Prop :=
  ∃ memory access, g.memory? id = some memory ∧ memory.read = some access ∧
    memory.kind ≠ .reduction ∧
    (memory.attributes.semantics = .acquire ∨ memory.attributes.semantics = .acqRel)

def ReleaseFence (g : ExecutionGraph Byte) (id : Nat) : Prop :=
  ∃ event scope, g.event? id = some event ∧
    (event.kind = .fence .release scope ∨ event.kind = .fence .acqRel scope ∨ event.kind = .fence .sc scope)

def AcquireFence (g : ExecutionGraph Byte) (id : Nat) : Prop :=
  ∃ event scope, g.event? id = some event ∧
    (event.kind = .fence .acquire scope ∨ event.kind = .fence .acqRel scope ∨ event.kind = .fence .sc scope)

/-- Location M is the complete virtual access interval, not merely one
overlapping byte or a physical alias. Proxy equality is retained explicitly. -/
def SameWriteLocation (g : ExecutionGraph Byte) (first last : Nat) : Prop :=
  ∃ left right a b, g.memory? first = some left ∧ g.memory? last = some right ∧
    left.write = some a ∧ right.write = some b ∧
    left.attributes.proxy = right.attributes.proxy ∧ a.footprint.completelyOverlap b.footprint

def SameReadLocation (g : ExecutionGraph Byte) (first last : Nat) : Prop :=
  ∃ left right a b, g.memory? first = some left ∧ g.memory? last = some right ∧
    left.read = some a ∧ right.read = some b ∧
    left.attributes.proxy = right.attributes.proxy ∧ a.footprint.completelyOverlap b.footprint

/-- The three represented synchronous §8.8 release patterns, expressed by
actual event fields and a selected complete location instead of moral strength.
Asynchronous and mbarrier-specific patterns are separate model clauses. -/
def ReleasePattern (g : ExecutionGraph Byte) (first write : Nat) : Prop :=
  (first = write ∧ StrongWrite g write ∧ ReleaseMemory g first) ∨
  (g.po first write ∧ StrongWrite g write ∧
    (ReleaseFence g first ∨ (ReleaseMemory g first ∧ SameWriteLocation g first write)))

def AcquirePattern (g : ExecutionGraph Byte) (read last : Nat) : Prop :=
  (read = last ∧ StrongRead g read ∧ AcquireMemory g last) ∨
  (g.po read last ∧ StrongRead g read ∧
    (AcquireFence g last ∨ (AcquireMemory g last ∧ SameReadLocation g read last)))

/-- Only the first/last pattern anchors are paired by moral strength.
The intervening write/read must have a real Observation communication path. -/
def Synchronizes (g : ExecutionGraph Byte) (first last : Nat) : Prop :=
  ∃ write read, ReleasePattern g first write ∧ AcquirePattern g read last ∧
    g.toByteGraph.Observation g.po write read ∧ g.strong first last

end PTX.Model.OrdinaryAcquireReleaseSpecification
