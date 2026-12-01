import Common.PTX.Address

namespace PTX.Model

inductive Scope where
  | cta | cluster | gpu | sys
  deriving DecidableEq, Repr

def Scope.includes (scope : Scope) (issuer target : ThreadId) : Prop :=
  match scope with
  | .cta => issuer.cta = target.cta
  | .cluster => issuer.cta.cluster = target.cta.cluster
  | .gpu => issuer.cta.cluster.device = target.cta.cluster.device
  | .sys => True

theorem Scope.includes_self (s : Scope) (t : ThreadId) : s.includes t t := by
  cases s <;> simp [includes]

theorem Scope.includes_symm (s : Scope) (a b : ThreadId)
    (h : s.includes a b) : s.includes b a := by
  cases s <;> simp_all [includes]

theorem Scope.includes_trans (s : Scope) (a b c : ThreadId)
    (h : s.includes a b) (k : s.includes b c) : s.includes a c := by
  cases s <;> simp_all [includes]

inductive MemorySemantics where
  | weak | volatile | relaxed | acquire | release | acqRel
  deriving DecidableEq, Repr

inductive Proxy where
  | generic
  | async
  | tensormap
  deriving DecidableEq, Repr

/-- Weak memory operations have no explicit scope; volatile denotes relaxed.sys.
Scope legality remains a well-formedness obligation. -/
structure MemoryAttributes where
  semantics : MemorySemantics
  scope : Option Scope
  proxy : Proxy

def MemoryAttributes.effectiveScope (a : MemoryAttributes) : Option Scope :=
  match a.semantics with
  | .weak => none
  | .volatile => some .sys
  | _ => a.scope

def MemoryAttributes.wellFormed (a : MemoryAttributes) : Prop :=
  match a.semantics with
  | .weak | .volatile => a.scope = none
  | _ => ∃ s, a.scope = some s

end PTX.Model
