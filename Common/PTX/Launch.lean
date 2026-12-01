import Common.PTX.Address

namespace PTX.Model

structure Dim3 where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def Dim3.volume (d : Dim3) : Nat := d.x * d.y * d.z

structure Coord3 (d : Dim3) where
  x : Fin d.x
  y : Fin d.y
  z : Fin d.z
  deriving DecidableEq

namespace Coord3
def linear {d : Dim3} (c : Coord3 d) : Nat :=
  c.x.val + d.x * (c.y.val + d.y * c.z.val)

theorem linear_lt {d : Dim3} (c : Coord3 d) : c.linear < d.volume := by
  have hyz : c.y.val + d.y * c.z.val < d.y * d.z := by
    calc
      c.y.val + d.y * c.z.val < d.y + d.y * c.z.val :=
        Nat.add_lt_add_right c.y.isLt _
      _ = d.y * (c.z.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ d.y * d.z := Nat.mul_le_mul_left _ c.z.isLt
  have h : c.x.val + d.x * (c.y.val + d.y * c.z.val) <
      d.x * (d.y * d.z) := by
    calc
      _ < d.x + d.x * (c.y.val + d.y * c.z.val) :=
        Nat.add_lt_add_right c.x.isLt _
      _ = d.x * (c.y.val + d.y * c.z.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ d.x * (d.y * d.z) := Nat.mul_le_mul_left _ hyz
  simpa only [linear, Dim3.volume, Nat.mul_assoc] using h

/-- All coordinates, with x varying fastest, as in PTX's linear thread rank. -/
def enumerate (d : Dim3) : List (Coord3 d) :=
  (List.finRange d.z).flatMap fun z =>
    (List.finRange d.y).flatMap fun y =>
      (List.finRange d.x).map fun x => ⟨x, y, z⟩

theorem mem_enumerate {d : Dim3} (c : Coord3 d) : c ∈ enumerate d := by
  simp only [enumerate, List.mem_flatMap, List.mem_map]
  exact ⟨c.z, List.mem_finRange _, c.y, List.mem_finRange _,
    c.x, List.mem_finRange _, by cases c; rfl⟩
end Coord3

structure LaunchGeometry where
  launch : LaunchId
  gridDim : Dim3
  blockDim : Dim3
  clusterDim : Dim3

structure ThreadCoord (geometry : LaunchGeometry) where
  block : Coord3 geometry.gridDim
  localThread : Coord3 geometry.blockDim
  deriving DecidableEq

namespace LaunchGeometry

/-- Structural validity. Architecture-specific launch limits remain part of
the target/launch validation layer, not an invented fixed shape here. -/
def structuralValidity (g : LaunchGeometry) : Prop :=
  0 < g.gridDim.x ∧ 0 < g.gridDim.y ∧ 0 < g.gridDim.z ∧
  0 < g.blockDim.x ∧ 0 < g.blockDim.y ∧ 0 < g.blockDim.z ∧
  0 < g.clusterDim.x ∧ 0 < g.clusterDim.y ∧ 0 < g.clusterDim.z ∧
  g.gridDim.x % g.clusterDim.x = 0 ∧
  g.gridDim.y % g.clusterDim.y = 0 ∧
  g.gridDim.z % g.clusterDim.z = 0

def clusterRank (g : LaunchGeometry) (block : Coord3 g.gridDim) : Nat :=
  block.x.val / g.clusterDim.x +
    (g.gridDim.x / g.clusterDim.x) *
      (block.y.val / g.clusterDim.y +
        (g.gridDim.y / g.clusterDim.y) * (block.z.val / g.clusterDim.z))

def threadId (g : LaunchGeometry) (coord : ThreadCoord g) : ThreadId :=
  { cta := ⟨⟨g.launch.device, g.launch.grid, g.clusterRank coord.block⟩,
        coord.block.linear⟩
    warp := coord.localThread.linear / 32
    lane := ⟨coord.localThread.linear % 32, Nat.mod_lt _ (by decide)⟩ }

def threadCoords (g : LaunchGeometry) : List (ThreadCoord g) :=
  (Coord3.enumerate g.gridDim).flatMap fun block =>
    (Coord3.enumerate g.blockDim).map fun localThread => ⟨block, localThread⟩

def threads (g : LaunchGeometry) : List ThreadId :=
  g.threadCoords.map g.threadId

theorem threadCoord_mem (g : LaunchGeometry) (coord : ThreadCoord g) :
    coord ∈ g.threadCoords := by
  simp only [threadCoords, List.mem_flatMap, List.mem_map]
  exact ⟨coord.block, Coord3.mem_enumerate _,
    coord.localThread, Coord3.mem_enumerate _, by cases coord; rfl⟩

theorem threadId_mem (g : LaunchGeometry) (coord : ThreadCoord g) :
    g.threadId coord ∈ g.threads :=
  List.mem_map.mpr ⟨coord, g.threadCoord_mem coord, rfl⟩

theorem threadId_launch (g : LaunchGeometry) (coord : ThreadCoord g) :
    (g.threadId coord).launch = g.launch := by
  cases g
  rfl

end LaunchGeometry
end PTX.Model
