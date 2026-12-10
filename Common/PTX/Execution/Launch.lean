import Common.PTX.Base.Address
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm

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
theorem linear_injective {d : Dim3} : Function.Injective (@linear d) := by
  intro a b h
  have hx : a.x.val = b.x.val := by
    have hm := congrArg (fun n => n % d.x) h
    simpa only [linear,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.x.isLt,
      Nat.mod_eq_of_lt b.x.isLt] using hm
  have hi : a.y.val + d.y * a.z.val = b.y.val + d.y * b.z.val := by
    have hp : d.x * (a.y.val + d.y * a.z.val) =
        d.x * (b.y.val + d.y * b.z.val) := by
      have he := h
      unfold linear at he
      rw [hx] at he
      exact Nat.add_left_cancel he
    exact Nat.mul_left_cancel (Nat.zero_lt_of_lt a.x.isLt) hp
  have hy : a.y.val = b.y.val := by
    have hm := congrArg (fun n => n % d.y) hi
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.y.isLt,
      Nat.mod_eq_of_lt b.y.isLt] using hm
  have hz : a.z.val = b.z.val := by
    have hp : d.y * a.z.val = d.y * b.z.val := by
      rw [hy] at hi
      exact Nat.add_left_cancel hi
    exact Nat.mul_left_cancel (Nat.zero_lt_of_lt a.y.isLt) hp
  have hxf : a.x = b.x := Fin.ext hx
  have hyf : a.y = b.y := Fin.ext hy
  have hzf : a.z = b.z := Fin.ext hz
  cases a; cases b; cases hxf; cases hyf; cases hzf; rfl

private theorem sum_replicate_nat (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n <;> simp [List.replicate, Nat.succ_mul, Nat.add_comm, *]

theorem enumerate_length (d : Dim3) : (enumerate d).length = d.volume := by
  simp only [enumerate, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', sum_replicate_nat, Dim3.volume]
  exact Nat.mul_comm d.z (d.y * d.x) |>.trans (congrArg (· * d.z) (Nat.mul_comm d.y d.x))

theorem enumerate_nodup (d : Dim3) : (enumerate d).Nodup := by
  let pairs := (List.finRange d.z).product ((List.finRange d.y).product (List.finRange d.x))
  let build : Fin d.z × Fin d.y × Fin d.x → Coord3 d :=
    fun p => ⟨p.2.2,p.2.1,p.1⟩
  have hi : Function.Injective build := by
    intro a b h
    rcases a with ⟨az,ay,ax⟩
    rcases b with ⟨bz,byCoord,bx⟩
    simp only [build,Coord3.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  have hd : pairs.Nodup :=
    (List.nodup_finRange d.z).product
      ((List.nodup_finRange d.y).product (List.nodup_finRange d.x))
  have he : enumerate d = pairs.map build := by
    simp [enumerate,pairs,build,List.product,List.map_flatMap,List.map_map,Function.comp_def]
  rw [he]
  exact hd.map hi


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

theorem threadId_injective (g : LaunchGeometry) : Function.Injective g.threadId := by
  intro a b h
  have hb : a.block.linear = b.block.linear := congrArg (fun t : ThreadId => t.cta.block) h
  have hblock : a.block = b.block := Coord3.linear_injective hb
  have hw : a.localThread.linear / 32 = b.localThread.linear / 32 :=
    congrArg (fun t : ThreadId => t.warp) h
  have hl : a.localThread.linear % 32 = b.localThread.linear % 32 :=
    congrArg (fun t : ThreadId => t.lane.val) h
  have hr : a.localThread.linear = b.localThread.linear := by omega
  have hlocal : a.localThread = b.localThread := Coord3.linear_injective hr
  cases a; cases b; cases hblock; cases hlocal; rfl

theorem threadCoords_nodup (g : LaunchGeometry) : g.threadCoords.Nodup := by
  let pairs := (Coord3.enumerate g.gridDim).product (Coord3.enumerate g.blockDim)
  let build : Coord3 g.gridDim × Coord3 g.blockDim → ThreadCoord g :=
    fun p => ⟨p.1,p.2⟩
  have hi : Function.Injective build := by
    intro a b h
    rcases a with ⟨ab,atCoord⟩
    rcases b with ⟨bb,bt⟩
    simp only [build,ThreadCoord.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  have hd : pairs.Nodup := (Coord3.enumerate_nodup g.gridDim).product
    (Coord3.enumerate_nodup g.blockDim)
  have he : g.threadCoords = pairs.map build := by
    simp [threadCoords,pairs,build,List.product,List.map_flatMap,List.map_map,Function.comp_def]
  rw [he]
  exact hd.map hi

theorem threads_nodup (g : LaunchGeometry) : g.threads.Nodup :=
  g.threadCoords_nodup.map g.threadId_injective

def ctaThreads (g : LaunchGeometry) (block : Coord3 g.gridDim) : List ThreadId :=
  (Coord3.enumerate g.blockDim).map fun localThread => g.threadId ⟨block, localThread⟩

theorem ctaThreads_length (g : LaunchGeometry) (block : Coord3 g.gridDim) :
    (g.ctaThreads block).length = g.blockDim.volume := by
  simp [ctaThreads, Coord3.enumerate_length]

theorem ctaThreads_nodup (g : LaunchGeometry) (block : Coord3 g.gridDim) :
    (g.ctaThreads block).Nodup := by
  apply (Coord3.enumerate_nodup g.blockDim).map
  intro a b h
  have hinj : ThreadCoord.mk block a = ThreadCoord.mk block b := g.threadId_injective h
  cases hinj
  rfl

theorem mem_ctaThreads_of_cta {g : LaunchGeometry} (coord : ThreadCoord g)
    {thread : ThreadId} (hthread : thread ∈ g.threads)
    (hcta : thread.cta = (g.threadId coord).cta) :
    thread ∈ g.ctaThreads coord.block := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hthread
  have hlin : c.block.linear = coord.block.linear :=
    congrArg (fun t : CTAId => t.block) hcta
  have hblock : c.block = coord.block := Coord3.linear_injective hlin
  simp only [ctaThreads, List.mem_map]
  refine ⟨c.localThread, Coord3.mem_enumerate _, ?_⟩
  rcases c with ⟨cb, cl⟩
  cases hblock
  rfl

end LaunchGeometry
end PTX.Model
