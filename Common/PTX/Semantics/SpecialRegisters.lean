import Common.PTX.Events.Event

namespace PTX.Model

/-- Only placement metadata uses epochs. These are NOT an interleaving of
ordinary GPU memory events and add no memory SW or causality edges. -/
structure HardwarePlacementWitness where
  maxWarpIds : Nat → BitVec 32
  placement : CTAId → Nat → Nat → BitVec 32
  epoch : Nat → Nat

def HardwarePlacementWitness.empty : HardwarePlacementWitness :=
  ⟨fun _ => 0,fun _ _ _ => 0,fun _ => 0⟩

namespace ExecutionGraph
universe u
variable {Byte : Type u}

def placementRead? (g : ExecutionGraph Byte) (id : Nat) :
    Option (ProgramPoint × PlacementReadRecord) :=
  match g.event? id with
  | some event => match event.origin,event.kind with
    | .program point,.placementRead record => some (point,record)
    | _,_ => none
  | none => none

/-- The sampled %warpid may change across epochs. At each epoch identifiers
are bounded and unique for the launched logical warps of a touched CTA;
all lanes of one logical warp sample the same placement at the same epoch.
%nwarpid is the device's common maximum identifier count. -/
structure PlacementRules (g : ExecutionGraph Byte) (threads : List ThreadId)
    (hardware : HardwarePlacementWitness) : Prop where
  launched : ∀ id point record, g.placementRead? id = some (point,record) →
    point.thread ∈ threads
  positive : ∀ id point record, g.placementRead? id = some (point,record) →
    0 < (hardware.maxWarpIds point.thread.cta.cluster.device).toNat
  sample : ∀ id point record, g.placementRead? id = some (point,record) →
    record.value = match record.register with
      | .warpId => hardware.placement point.thread.cta (hardware.epoch id) point.thread.warp
      | .nwarpId => hardware.maxWarpIds point.thread.cta.cluster.device
  bounded : ∀ id point record, g.placementRead? id = some (point,record) →
    ∀ thread, thread ∈ threads → thread.cta = point.thread.cta →
      (hardware.placement point.thread.cta (hardware.epoch id) thread.warp).toNat <
        (hardware.maxWarpIds point.thread.cta.cluster.device).toNat
  unique : ∀ id point record, g.placementRead? id = some (point,record) →
    ∀ first last, first ∈ threads → last ∈ threads →
      first.cta = point.thread.cta → last.cta = point.thread.cta → first.warp ≠ last.warp →
      hardware.placement point.thread.cta (hardware.epoch id) first.warp ≠
        hardware.placement point.thread.cta (hardware.epoch id) last.warp
  epochOrder : ∀ x y p q first last,
    g.placementRead? x = some (p,first) → g.placementRead? y = some (q,last) →
    g.po x y → hardware.epoch x ≤ hardware.epoch y

theorem placement_warp_id_bounded (g : ExecutionGraph Byte) (threads : List ThreadId)
    (hardware : HardwarePlacementWitness) (rules : g.PlacementRules threads hardware)
    (id : Nat) (point : ProgramPoint) (record : PlacementReadRecord)
    (h : g.placementRead? id = some (point,record)) (hk : record.register = .warpId) :
    record.value.toNat < (hardware.maxWarpIds point.thread.cta.cluster.device).toNat := by
  have hs := rules.sample id point record h
  simp only [hk] at hs
  rw [hs]
  exact rules.bounded id point record h point.thread (rules.launched id point record h) rfl

theorem placement_same_warp_same_epoch (g : ExecutionGraph Byte)
    (threads : List ThreadId) (hardware : HardwarePlacementWitness)
    (rules : g.PlacementRules threads hardware) (x y : Nat)
    (p q : ProgramPoint) (first last : PlacementReadRecord)
    (hx : g.placementRead? x = some (p,first)) (hy : g.placementRead? y = some (q,last))
    (hfirst : first.register = .warpId) (hlast : last.register = .warpId)
    (hcta : p.thread.cta = q.thread.cta) (hwarp : p.thread.warp = q.thread.warp)
    (hepoch : hardware.epoch x = hardware.epoch y) :
    first.value = last.value := by
  have hf := rules.sample x p first hx
  have hl := rules.sample y q last hy
  simp only [hfirst] at hf
  simp only [hlast] at hl
  rw [hf,hl,hcta,hwarp,hepoch]

theorem placement_count_reads_agree (g : ExecutionGraph Byte)
    (threads : List ThreadId) (hardware : HardwarePlacementWitness)
    (rules : g.PlacementRules threads hardware) (x y : Nat)
    (p q : ProgramPoint) (first last : PlacementReadRecord)
    (hx : g.placementRead? x = some (p,first)) (hy : g.placementRead? y = some (q,last))
    (hfirst : first.register = .nwarpId) (hlast : last.register = .nwarpId)
    (hdevice : p.thread.cta.cluster.device = q.thread.cta.cluster.device) :
    first.value = last.value := by
  have hf := rules.sample x p first hx
  have hl := rules.sample y q last hy
  simp only [hfirst] at hf
  simp only [hlast] at hl
  rw [hf,hl,hdevice]

theorem placement_rules_of_no_reads (g : ExecutionGraph Byte)
    (threads : List ThreadId) (hardware : HardwarePlacementWitness)
    (hnone : ∀ id, g.placementRead? id = none) :
    g.PlacementRules threads hardware := by
  constructor <;> intros <;> simp_all [hnone]

end ExecutionGraph
end PTX.Model
