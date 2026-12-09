import Common.PTX.Execution.Launch

namespace PTX.Model

inductive AddressWidth where
  | b32 | b64
  deriving DecidableEq, Repr

def AddressWidth.bits : AddressWidth → Nat
  | .b32 => 32 | .b64 => 64

def AddressWidth.truncate (w : AddressWidth) (address : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (address.toNat % 2^w.bits)

inductive AddressSpace where
  | generic | global | constant | sharedCTA | sharedCluster | local | param
  deriving DecidableEq, Repr

structure AddressWidths where
  genericWidth : AddressWidth
  globalWidth : AddressWidth
  constantWidth : AddressWidth
  sharedWidth : AddressWidth
  localWidth : AddressWidth
  paramWidth : AddressWidth

def AddressWidths.forSpace (w : AddressWidths) : AddressSpace → AddressWidth
  | .generic => w.genericWidth
  | .global => w.globalWidth
  | .constant => w.constantWidth
  | .sharedCTA | .sharedCluster => w.sharedWidth
  | .local => w.localWidth
  | .param => w.paramWidth

inductive WindowOwner where
  | system
  | device (id : Nat)
  | launch (id : LaunchId)
  | cta (id : CTAId)
  | thread (id : ThreadId)
  deriving DecidableEq, Repr

def WindowOwner.includes (owner : WindowOwner) (thread : ThreadId) : Prop :=
  match owner with
  | .system => True
  | .device id => thread.cta.cluster.device = id
  | .launch id => thread.launch = id
  | .cta id => thread.cta = id
  | .thread id => thread = id

instance (owner : WindowOwner) (thread : ThreadId) : Decidable (owner.includes thread) := by
  cases owner <;> simp only [WindowOwner.includes] <;> infer_instance

/-- Explicit hardware/launch window data. Translation subtracts the base,
per §6.4.1.1. Ownership distinguishes storage of different CTAs/threads. -/
structure AddressWindow where
  owner : WindowOwner
  source : AddressSpace
  base : BitVec 64
  size : Nat
  positive : 0 < size
  noWrap : base.toNat + size ≤ 2^64
  target : MemorySpace

def AddressWindow.contains (w : AddressWindow) (address : BitVec 64) : Prop :=
  w.base.toNat ≤ address.toNat ∧ address.toNat < w.base.toNat + w.size

instance (w : AddressWindow) (address : BitVec 64) : Decidable (w.contains address) := by
  unfold AddressWindow.contains
  infer_instance

def AddressWindow.translate (w : AddressWindow) (address : BitVec 64) : ByteAddress :=
  ⟨w.target, BitVec.ofNat 64 (address.toNat - w.base.toNat)⟩

/-- Constant/local/shared windows shadow global. Kernel parameters remain
within the global window in generic addressing. -/
def AddressWindow.shadowsGlobal (w : AddressWindow) : Bool :=
  match w.target with
  | .constant _ | .shared _ | .local _ => true
  | _ => false

structure AddressModel where
  widths : AddressWidths
  windows : List AddressWindow

namespace AddressModel

def matchingWindows (model : AddressModel) (thread : ThreadId)
    (space : AddressSpace) (address : BitVec 64) : List AddressWindow :=
  model.windows.filter fun window =>
    window.source == space && decide (window.owner.includes thread) &&
      decide (window.contains address) &&
      (space != .generic || window.shadowsGlobal)

/-- Contradictory window data fails rather than silently selecting a namespace. -/
def unambiguousTarget (windows : List AddressWindow) (address : BitVec 64) :
    Option ByteAddress :=
  match windows with
  | [] => none
  | first :: rest =>
      let target := first.translate address
      if rest.all (fun w => w.translate address == target) then some target else none

def directTarget (thread : ThreadId) (space : AddressSpace)
    (address : BitVec 64) : ByteAddress :=
  ⟨match space with
   | .generic | .global => .global thread.cta.cluster.device
   | .constant => .constant thread.cta.cluster.device
   | .sharedCTA | .sharedCluster => .shared thread.cta
   | .local => .local thread
   | .param => .kernelParam thread.cta.cluster.device thread.cta.cluster.grid,
   address⟩

def resolve (model : AddressModel) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) : Option ByteAddress :=
  let address := (model.widths.forSpace space).truncate raw
  match space with
  | .generic | .sharedCluster =>
      let hits := model.matchingWindows thread space address
      match hits with
      | [] => some (directTarget thread space address)
      | _ => unambiguousTarget hits address
  | _ => some (directTarget thread space address)

def compatibleWindows (model : AddressModel) : Prop :=
  ∀ thread space address a b,
    a ∈ model.matchingWindows thread space address →
    b ∈ model.matchingWindows thread space address →
    a.translate address = b.translate address

/-- A scalar access must resolve to a contiguous state-space footprint. -/
def footprintMatches (model : AddressModel) (thread : ThreadId) (space : AddressSpace)
    (raw : BitVec 64) (footprint : Footprint) : Prop :=
  ∀ i : Fin footprint.size,
    model.resolve thread space (raw + BitVec.ofNat 64 i.val) =
      some (footprint.byteAt i)

end AddressModel
end PTX.Model
