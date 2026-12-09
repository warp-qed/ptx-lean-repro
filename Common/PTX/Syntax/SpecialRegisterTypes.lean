import Common.PTX.Execution.Launch

namespace PTX.Model

/-- Hardware placement metadata, distinct from the logical warp index derived
from tid. PTX 9.4 §§10.4–10.5; samples are provided by the execution oracle. -/
inductive PlacementRegister where
  | warpId | nwarpId
  deriving DecidableEq, Repr

structure PlacementReadRecord where
  register : PlacementRegister
  value : BitVec 32
  deriving DecidableEq, Repr

end PTX.Model
