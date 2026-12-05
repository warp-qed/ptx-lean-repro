import Kernels.AmpereTiledMatmul.MmaGroupInputValueProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem mma_group_self_record (g : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : Mma16816Matching) (rules : g.Mma16816Protocol geometry matching)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record) (group : Mma16816Group)
    (actual : g.mma16816? id=some (point,record))
    (valid : g.validMma16816Group matching id point record group) :
    group.record point.thread.lane=record := by
  have member:=valid point.thread.lane
  have emitter : (group.point point.thread.lane).thread=point.thread:=
    thread_id_equal_from_fields _ _ member.2.1 member.2.2.1 member.2.2.2.1
  have sameId:=rules.unique (group.id point.thread.lane) id _ _ _ _ member.1 actual emitter member.2.2.2.2.1
  have records : (group.point point.thread.lane,group.record point.thread.lane)=(point,record):=
    Option.some.inj (member.1.symm.trans (by rw [sameId];exact actual))
  exact congrArg Prod.snd records

/-- The unchanged generic MMA result rule now yields the original input-tile
product plus this actual lane's accumulator, after real group alignment. -/
theorem actual_source_mma_result (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (id : Nat) (record : Mma16816Record)
    (actual : (w.graph e).mma16816? id=some (⟨(geometry p).threadId thread,85+15*slice,0,0⟩,record))
    (group : Mma16816Group)
    (valid : (w.graph e).validMma16816Group w.mma id
      ⟨(geometry p).threadId thread,85+15*slice,0,0⟩ record group) :
    ∀ element : Fin 4,record.result element=
      realFinSum 16 (fun k=>
        aInputTile p initial a b pre thread active slice before (mma16816C ((geometry p).threadId thread).lane element).row k *
        bInputTile p initial a b pre thread active slice before k (mma16816C ((geometry p).threadId thread).lane element).column) +
      record.accumulator element := by
  have fragments:=matched_mma_member_input_values p profile initial a b pre e consistent complete w constraints
    thread active slice before id record actual group valid
  have self:=mma_group_self_record (w.graph e) (geometry p) w.mma constraints.mma id _ record group actual valid
  intro element
  have value:=constraints.mma.result id _ record group actual valid element
  simpa only [mma16816Expected,
    mma16816AValue_of_fragments group.record (aInputTile p initial a b pre thread active slice before)
      (fun lane fragment=>(fragments lane).1 fragment),
    mma16816BValue_of_fragments group.record (bInputTile p initial a b pre thread active slice before)
      (fun lane fragment=>(fragments lane).2 fragment),self] using value

#print axioms actual_source_mma_result
end AmpereTiledMatmul.Verification
