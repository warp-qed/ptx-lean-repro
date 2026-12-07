import Kernels.MoERouting.FrameProof
import Kernels.MoEExperts.Proof
import Kernels.MoECombine.Proof
namespace MoEPipeline
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

noncomputable def routingStage (p : MoERouting.Params) (profile : MachineProfile)
    (privateInitial : InitialMemory) : SequentialStage :=
  ⟨MoERouting.program,MoERouting.geometry p,profile,MoERouting.memory p,privateInitial⟩
noncomputable def expertStage (p : MoEExperts.Params) (profile : MachineProfile)
    (privateInitial : InitialMemory) : SequentialStage :=
  ⟨MoEExperts.program,MoEExperts.geometry p,profile,MoEExperts.memory p,privateInitial⟩
noncomputable def combineStage (p : MoECombine.Params) (profile : MachineProfile)
    (privateInitial : InitialMemory) : SequentialStage :=
  ⟨MoECombine.program,MoECombine.geometry p,profile,MoECombine.memory p,privateInitial⟩

private def noTma (instruction : Instruction) : Bool :=
  match instruction.opcode with | .tma2D _=>false | _=>true
private theorem protocol_of_all (stage : SequentialStage) (all : stage.program.all noTma=true) :
    stage.protocolSupported := by
  left
  intro instruction member
  have supported:=List.all_eq_true.mp all instruction member
  rcases instruction with ⟨guard,opcode⟩
  cases opcode <;> simp_all [noTma]

theorem routing_protocol (p : MoERouting.Params) (profile : MachineProfile) (privateInitial : InitialMemory) :
    (routingStage p profile privateInitial).protocolSupported := by
  apply protocol_of_all
  change MoERouting.program.all noTma=true
  decide
theorem expert_protocol (p : MoEExperts.Params) (profile : MachineProfile) (privateInitial : InitialMemory) :
    (expertStage p profile privateInitial).protocolSupported := by
  apply protocol_of_all
  change MoEExperts.program.all noTma=true
  decide
theorem combine_protocol (p : MoECombine.Params) (profile : MachineProfile) (privateInitial : InitialMemory) :
    (combineStage p profile privateInitial).protocolSupported := by
  apply protocol_of_all
  change MoECombine.program.all noTma=true
  decide

theorem three_stage_plan (router : MoERouting.Params) (experts : MoEExperts.Params)
    (combine : MoECombine.Params) (profile : MachineProfile)
    (routePrivate expertPrivate combinePrivate : InitialMemory)
    (expertArena : experts.arena=router.arena) (combineArena : combine.arena=router.arena)
    (expertDevice : experts.launch.device=router.launch.device)
    (combineDevice : combine.launch.device=router.launch.device)
    (routeExpert : router.launch≠experts.launch) (routeCombine : router.launch≠combine.launch)
    (expertCombine : experts.launch≠combine.launch) :
    SequentialPlan [routingStage router profile routePrivate,
      expertStage experts profile expertPrivate,combineStage combine profile combinePrivate] := by
  refine ⟨?_,?_,?_⟩
  · simp [routingStage,expertStage,combineStage,MoERouting.geometry,MoEExperts.geometry,
      MoECombine.geometry,routeExpert,routeCombine,expertCombine]
  · intro stage member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact routing_protocol router profile routePrivate
    · exact expert_protocol experts profile expertPrivate
    · exact combine_protocol combine profile combinePrivate
  · intro first firstMember second secondMember
    simp only [List.mem_cons,List.not_mem_nil,or_false] at firstMember secondMember
    rcases firstMember with rfl | rfl | rfl <;>
      rcases secondMember with rfl | rfl | rfl <;>
      constructor <;>
      simp [routingStage,expertStage,combineStage,MoERouting.geometry,MoEExperts.geometry,
        MoECombine.geometry,MoERouting.memory,MoEExperts.memory,MoECombine.memory,
        expertArena,combineArena,expertDevice,combineDevice]

#print axioms routing_protocol
#print axioms expert_protocol
#print axioms combine_protocol
#print axioms three_stage_plan
end MoEPipeline
