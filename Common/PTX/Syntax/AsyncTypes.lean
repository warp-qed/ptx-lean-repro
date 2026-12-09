import Common.PTX.Base.Address

namespace PTX.Model

/-- Group families are distinct: cp.async.wait_group cannot complete bulk-copy
or WGMMA work, and bulk read completion is weaker than full completion. -/
inductive AsyncFamily where
  | copy | bulkCopy | wgmma
  deriving DecidableEq, Repr

inductive AsyncCompletionKind where
  | full | read
  deriving DecidableEq, Repr

structure AsyncIdentity where
  issuer : ThreadId
  instruction : Nat
  agent : Nat
  deriving DecidableEq, Repr

inductive AsyncCompletion where
  | group (family : AsyncFamily)
  | mbarrier (address : ByteAddress) (bytes : Nat)
  | copyMBarrier (address : ByteAddress) (increment : Bool)
  deriving DecidableEq, Repr

structure AsyncIssueRecord where
  identity : AsyncIdentity
  completion : AsyncCompletion

structure AsyncWait where
  family : AsyncFamily
  pending : Nat
  completion : AsyncCompletionKind
  deriving DecidableEq, Repr

end PTX.Model
