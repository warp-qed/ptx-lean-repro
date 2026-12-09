import Common.Proof.Values.Integer16FrameRules
import Common.Proof

namespace PTX.Model.Tests.Placement

theorem warp_not_geometric (g : LaunchGeometry) (t : ThreadCoord g) :
    specialRegisterValue g t .warpId = none := rfl

theorem count_not_block_size (g : LaunchGeometry) (t : ThreadCoord g) :
    specialRegisterValue g t .nwarpId = none := rfl

theorem tid_still_geometric (g : LaunchGeometry) (t : ThreadCoord g) :
    specialRegisterValue g t .tidX =
      some (.bits 32 (BitVec.ofNat 32 t.localThread.x.val)) := rfl

theorem logical_warp_unchanged (g : LaunchGeometry) (t : ThreadCoord g) :
    (g.threadId t).warp = t.localThread.linear / 32 := rfl

theorem read_warp_actual_event (s : MachineState) (g : LaunchGeometry)
    (t : ThreadCoord g) (v : BitVec 32) :
    s.readMoveOperand g t (fun _ => .scalar (.bits 32 v)) (.special .warpId) =
      .ok (.bits 32 v,{s with query := s.query+1,events := s.events ++
        [⟨.program ⟨g.threadId t,s.instruction,0,0⟩,.placementRead ⟨.warpId,v⟩⟩]}) := by
  rfl

theorem read_count_actual_event (s : MachineState) (g : LaunchGeometry)
    (t : ThreadCoord g) (v : BitVec 32) :
    s.readMoveOperand g t (fun _ => .scalar (.bits 32 v)) (.special .nwarpId) =
      .ok (.bits 32 v,{s with query := s.query+1,events := s.events ++
        [⟨.program ⟨g.threadId t,s.instruction,0,0⟩,.placementRead ⟨.nwarpId,v⟩⟩]}) := by
  rfl

theorem wrong_oracle_rejected (s : MachineState) (g : LaunchGeometry)
    (t : ThreadCoord g) :
    s.readMoveOperand g t (fun _ => .scalar (.predicate true)) (.special .warpId) =
      .error .oracleType := rfl

theorem ordinary_move_no_query (s : MachineState) (g : LaunchGeometry)
    (t : ThreadCoord g) (o : Oracle) (v : Scalar) :
    s.readMoveOperand g t o (.immediate v) = .ok (v,s) := rfl

theorem pure_operand_rejects_warp (s : MachineState) (g : LaunchGeometry)
    (t : ThreadCoord g) :
    s.operand g t (.special .warpId) =
      .error (.memory "hardware placement special register requires oracle-aware mov/cvt") := rfl

theorem move_warp_advances_and_stores (s : MachineState) (g : LaunchGeometry)
    (t : ThreadCoord g) (profile : MachineProfile) (v : BitVec 32) (dst : Register) :
    s.evalScalar g t profile (fun _ => .scalar (.bits 32 v))
      (.move (.unsigned .w32) dst (.special .warpId)) =
    .ok (({s with query := s.query+1,events := s.events ++
      [⟨.program ⟨g.threadId t,s.instruction,0,0⟩,.placementRead ⟨.warpId,v⟩⟩]}
        : MachineState).advance.write dst (.bits 32 v)) := rfl

def cta : CTAId := ⟨⟨0,0,0⟩,0⟩
def thread (warp lane : Nat) : ThreadId := ⟨cta,warp,⟨lane % 32,by omega⟩⟩
def threads : List ThreadId := [thread 0 0,thread 0 1,thread 1 0]
def point (warp instruction : Nat) : ProgramPoint := ⟨thread warp 0,instruction,0,0⟩
def readEvent (warp instruction : Nat) (reg : PlacementRegister) (v : BitVec 32) :
    Event SymbolicByte := ⟨.program (point warp instruction),.placementRead ⟨reg,v⟩⟩
def graph : ExecutionGraph SymbolicByte :=
  ⟨[readEvent 0 1 .warpId 5,readEvent 1 1 .warpId 6,
    readEvent 0 2 .warpId 9,readEvent 0 3 .nwarpId 16,
    readEvent 1 2 .nwarpId 16],
    fun _ => none,fun _ => .bits 0,fun _ _ _ => False,
    fun _ _ _ => False,fun _ _ => False,none⟩
def hardware : HardwarePlacementWitness :=
  ⟨fun _ => 16,fun _ epoch warp => BitVec.ofNat 32 ((if epoch = 0 then 5 else 9)+warp),
    fun id => if id < 2 then 0 else 1⟩

theorem read_bound (id : Nat) (p : ProgramPoint) (r : PlacementReadRecord)
    (h : graph.placementRead? id = some (p,r)) : id < 5 := by
  by_contra hn
  have he : graph.event? id = none := by
    apply List.getElem?_eq_none_iff.mpr
    simpa [graph] using (show 5 ≤ id by omega)
  simp [ExecutionGraph.placementRead?,he] at h

theorem fixture_placement_rules : graph.PlacementRules threads hardware := by
  constructor
  · intro id p r h
    have hb := read_bound id p r h
    rcases (show id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 from by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [ExecutionGraph.placementRead?,ExecutionGraph.event?,graph,readEvent,
        point,threads,thread] <;>
      rcases h with ⟨rfl,rfl⟩ <;> simp
  · intro id p r h
    have hb := read_bound id p r h
    rcases (show id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 from by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [ExecutionGraph.placementRead?,ExecutionGraph.event?,graph,readEvent,
        point,hardware,thread]
  · intro id p r h
    have hb := read_bound id p r h
    rcases (show id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 from by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [ExecutionGraph.placementRead?,ExecutionGraph.event?,graph,readEvent,
        point,hardware,thread] <;>
      rcases h with ⟨rfl,rfl⟩ <;> rfl
  · intro id p r h t ht hc
    have hb := read_bound id p r h
    simp [threads] at ht
    rcases ht with rfl | rfl | rfl <;> rcases (show id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 from by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [ExecutionGraph.placementRead?,ExecutionGraph.event?,graph,readEvent,
        point,hardware,thread]
  · intro id p r h f l hf hl hfc hlc hne
    have hb := read_bound id p r h
    simp [threads] at hf hl
    rcases hf with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
      rcases (show id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 from by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [ExecutionGraph.placementRead?,ExecutionGraph.event?,graph,readEvent,
        point,hardware,thread]
  · intro x y p q f l hx hy hpo
    have hxb := read_bound x p f hx
    have hyb := read_bound y q l hy
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 from by omega) with rfl | rfl | rfl | rfl | rfl <;> rcases (show y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 from by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [ExecutionGraph.placementRead?,ExecutionGraph.event?,graph,readEvent,
        ExecutionGraph.po,ExecutionGraph.programPoint,Event.programPoint,
        EventOrigin.programPoint,ProgramPoint.before,point,hardware,thread] <;>
      rcases hx with ⟨rfl,rfl⟩ <;> rcases hy with ⟨rfl,rfl⟩ <;>
      norm_num at hpo

theorem changing_warp_sample_allowed :
    graph.placementRead? 0 = some (point 0 1,⟨.warpId,5⟩) ∧
    graph.placementRead? 2 = some (point 0 2,⟨.warpId,9⟩) ∧
    graph.PlacementRules threads hardware :=
  ⟨rfl,rfl,fixture_placement_rules⟩

theorem capacity_larger_than_cta_warps :
    hardware.maxWarpIds 0 = 16 ∧ (threads.map ThreadId.warp).eraseDups.length = 2 := by
  decide

theorem placement_read_has_no_memory (w i : Nat) (r : PlacementRegister) (v : BitVec 32) :
    (readEvent w i r v).memory? = none := rfl

theorem sampled_id_not_virtual_index : (5 : BitVec 32).toNat ≠ (thread 0 0).warp := by
  decide

theorem wrong_capacity_rejected :
    ¬ graph.PlacementRules threads {hardware with maxWarpIds := fun _ => 5} := by
  intro h
  have hb := h.bounded 0 (point 0 1) ⟨.warpId,5⟩ rfl (thread 0 0) (by simp [threads]) rfl
  norm_num [hardware,thread,point] at hb

theorem zero_capacity_rejected :
    ¬ graph.PlacementRules threads {hardware with maxWarpIds := fun _ => 0} := by
  intro h
  have hb := h.positive 0 (point 0 1) ⟨.warpId,5⟩ rfl
  norm_num at hb

end PTX.Model.Tests.Placement
