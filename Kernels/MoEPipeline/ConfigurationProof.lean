import Kernels.MoEPipeline.StageBindingsProof
import Kernels.MoEExperts.NonvacuityProof
import Kernels.MoEExperts.FrameProof
import Kernels.MoECombine.FrameProof
namespace MoEPipeline
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

structure Config where
  arena : Arena
  routingId : Nat
  expertId : Nat
  combineId : Nat
  routingGrid : Nat
  routingBlock : Nat
  expertGrid : Dim3
  expertBlock : Dim3
  combineGrid : Dim3
  combineBlock : Dim3

def routingParams (cfg : Config) : MoERouting.Params :=
  ⟨⟨cfg.arena.device,cfg.routingId⟩,cfg.routingGrid,cfg.routingBlock,cfg.arena.n,
    cfg.arena.pointer 0,cfg.arena.pointer 1,cfg.arena.pointer 2,
    ⟨cfg.arena.d,cfg.arena.h,fun i=>cfg.arena.pointer ⟨i.val+3,by omega⟩⟩⟩
def expertParams (cfg : Config) : MoEExperts.Params :=
  ⟨cfg.arena,⟨cfg.arena.device,cfg.expertId⟩,cfg.expertGrid,cfg.expertBlock⟩
def combineParams (cfg : Config) : MoECombine.Params :=
  ⟨cfg.arena,⟨cfg.arena.device,cfg.combineId⟩,cfg.combineGrid,cfg.combineBlock⟩

theorem routing_arena (cfg : Config) : (routingParams cfg).arena=cfg.arena:=by
  cases cfg with
  | mk arena rid eid cid rg rb eg eb cg cb=>
    cases arena with
    | mk device n d h pointer=>
      dsimp only [routingParams,MoERouting.Params.arena]
      congr 1
      funext buffer
      fin_cases buffer <;> rfl

structure Config.Valid (cfg : Config) : Prop where
  arenaValid : cfg.arena.Valid
  routeExpert : cfg.routingId≠cfg.expertId
  routeCombine : cfg.routingId≠cfg.combineId
  expertCombine : cfg.expertId≠cfg.combineId
  routingGeometry : (MoERouting.geometry (routingParams cfg)).structuralValidity
  routingCoverage : cfg.arena.n.toNat≤cfg.routingGrid*cfg.routingBlock
  routingNoWrap : cfg.routingGrid*cfg.routingBlock≤2^32
  expertGeometry : (MoEExperts.geometry (expertParams cfg)).structuralValidity
  expertGrids : cfg.expertGrid.z=2
  expertBlock : cfg.expertBlock.z=1
  expertRows : cfg.arena.n.toNat≤cfg.expertGrid.y*cfg.expertBlock.y
  expertColumns : cfg.arena.h.toNat≤cfg.expertGrid.x*cfg.expertBlock.x
  expertRowNoWrap : cfg.expertGrid.y*cfg.expertBlock.y≤2^32
  expertColumnNoWrap : cfg.expertGrid.x*cfg.expertBlock.x≤2^32
  combineGeometry : (MoECombine.geometry (combineParams cfg)).structuralValidity
  combineGrids : cfg.combineGrid.z=1
  combineBlock : cfg.combineBlock.z=1
  combineRows : cfg.arena.n.toNat≤cfg.combineGrid.y*cfg.combineBlock.y
  combineColumns : cfg.arena.h.toNat≤cfg.combineGrid.x*cfg.combineBlock.x
  combineRowNoWrap : cfg.combineGrid.y*cfg.combineBlock.y≤2^32
  combineColumnNoWrap : cfg.combineGrid.x*cfg.combineBlock.x≤2^32

def privateABI (length : Nat) (image : Fin length → SymbolicByte) : InitialMemory:=fun byte=>
  if byte.allocation=3 then if inside : byte.offset<length then image ⟨byte.offset,inside⟩ else .bits 0 else .bits 0
theorem privateABI_byte (length : Nat) (image : Fin length → SymbolicByte) (byte : Fin length) :
    privateABI length image ⟨3,byte.val⟩=image byte:=by simp [privateABI,byte.isLt]

noncomputable def routing (cfg : Config) (profile : MachineProfile) : SequentialStage :=
  routingStage (routingParams cfg) profile (privateABI 28 (MoERouting.parameterByte (routingParams cfg)))
noncomputable def experts (cfg : Config) (profile : MachineProfile) : SequentialStage :=
  expertStage (expertParams cfg) profile (privateABI 60 (MoEExperts.parameterByte (expertParams cfg)))
noncomputable def combine (cfg : Config) (profile : MachineProfile) : SequentialStage :=
  combineStage (combineParams cfg) profile (privateABI 32 (MoECombine.parameterByte (combineParams cfg)))

theorem routing_launch (cfg : Config) (profile : MachineProfile) (incoming : InitialMemory) :
    (routing cfg profile).launch incoming=
      MoERouting.kernel (routingParams cfg) profile ((routing cfg profile).input incoming):=rfl
theorem experts_launch (cfg : Config) (profile : MachineProfile) (incoming : InitialMemory) :
    (experts cfg profile).launch incoming=
      MoEExperts.kernel (expertParams cfg) profile ((experts cfg profile).input incoming):=rfl
theorem combine_launch (cfg : Config) (profile : MachineProfile) (incoming : InitialMemory) :
    (combine cfg profile).launch incoming=
      MoECombine.kernel (combineParams cfg) profile ((combine cfg profile).input incoming):=rfl

theorem routing_global_layout (cfg : Config) (profile : MachineProfile) (device : Nat) (offset : BitVec 64) :
    (routing cfg profile).memory.layout ⟨.global device,offset⟩=cfg.arena.globalLayout ⟨.global device,offset⟩:=by
  simp only [routing,routingStage,MoERouting.memory,routing_arena]
theorem experts_global_layout (cfg : Config) (profile : MachineProfile) (device : Nat) (offset : BitVec 64) :
    (experts cfg profile).memory.layout ⟨.global device,offset⟩=cfg.arena.globalLayout ⟨.global device,offset⟩:=rfl
theorem combine_global_layout (cfg : Config) (profile : MachineProfile) (device : Nat) (offset : BitVec 64) :
    (combine cfg profile).memory.layout ⟨.global device,offset⟩=cfg.arena.globalLayout ⟨.global device,offset⟩:=rfl

theorem actual_sequential_plan (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid) :
    SequentialPlan [routing cfg profile,experts cfg profile,combine cfg profile]:=by
  apply three_stage_plan
  · exact (routing_arena cfg).symm
  · exact (routing_arena cfg).symm
  · rfl
  · rfl
  · intro same
    exact valid.routeExpert (congrArg LaunchId.grid same)
  · intro same
    exact valid.routeCombine (congrArg LaunchId.grid same)
  · intro same
    exact valid.expertCombine (congrArg LaunchId.grid same)

#print axioms routing_arena
#print axioms privateABI_byte
#print axioms routing_launch
#print axioms experts_launch
#print axioms combine_launch
#print axioms routing_global_layout
#print axioms experts_global_layout
#print axioms combine_global_layout
#print axioms actual_sequential_plan
end MoEPipeline
