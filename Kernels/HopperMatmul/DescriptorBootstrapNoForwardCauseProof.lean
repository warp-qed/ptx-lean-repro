import Common.PTX.CausalityOrderingEvidence
import Kernels.HopperMatmul.DescriptorBootstrapCtaOrderProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Exclude BOTH original TMA-to-WGMMA publication paths for the actual
first read. Each would order a real later stage1 wait before an operation
already preceding it,contradicting that same wait's original history rule.
The actual completion/proxy rules are retained without strengthening Pre. -/
theorem A1CompletionEvidence.no_bulk_to_first_read
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (read : FirstReadCompletion e w loop)
    (copy : A1CompletionEvidence e w) (constraints : CausalityOrderingEvidence e w)
    (effect : Nat) (owned : (w.graph e).asyncEffectOf copy.issue effect) (byte : PhysicalByte) :
    ¬(w.graph e).bulkToWgmmaCause w.mbarriers
      ((w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers) byte effect read.id:=by
  intro publication
  obtain ⟨wait,operation,ax,ay,acquiring,readOf,sourceAddress,destinationAddress,sourceProxy,paths⟩:=publication
  obtain ⟨thread,waitHere⟩:=copy.acquiring_wait_source profile initial a b pre answers two tail e same w
    constraints effect wait owned acquiring
  have before:=read.before_stage1 profile initial a b pre answers two tail e same w loop constraints thread wait waitHere
  have waitRecord : (w.graph e).mbarrier? wait=some (successfulAcquireRecord params thread 1):=by
    simp only [ExecutionGraph.mbarrier?,waitHere,successfulAcquireEvent]
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers wait (successfulAcquireRecord params thread 1) waitRecord
  have trans : Rel.Transitive ((w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers):=by
    intro x y z first last
    exact Rel.tc_trans first last
  have cycle : (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers wait wait:=by
    rcases paths with ⟨sameCTA,leg⟩ | ⟨fence,leg,bridge⟩
    · have back:=(w.graph e).genericProxyLeg_base _ trans wait operation ax ay leg
      exact Rel.tc_trans back (before.2 operation readOf)
    · have toFence:=(w.graph e).genericProxyLeg_base _ trans wait fence ax ay leg
      obtain ⟨event,proxy,destination,here,kind,destHere,mode,permits,sameCTA,covers,toRead⟩:=bridge
      exact Rel.tc_trans (Rel.tc_trans toFence toRead) before.1
  have impossible:=constraints.mbarrierSerialization object index index wait wait position position cycle
  exact (Nat.lt_irrefl index) impossible

theorem A1CompletionEvidence.no_bulk_completion_to_first_read
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (read : FirstReadCompletion e w loop)
    (copy : A1CompletionEvidence e w) (constraints : CausalityOrderingEvidence e w)
    (effect : Nat) (owned : (w.graph e).asyncEffectOf copy.issue effect) (byte : PhysicalByte) :
    ¬(w.graph e).bulkCompletionCause w.mbarriers
      ((w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers) byte effect read.id:=by

  intro publication
  obtain ⟨wait,ax,ay,acquiring,_,_,_,_,suffix⟩:=publication
  obtain ⟨thread,waitHere⟩:=copy.acquiring_wait_source profile initial a b pre answers two tail e same w
    constraints effect wait owned acquiring
  have before:=read.before_stage1 profile initial a b pre answers two tail e same w loop constraints thread wait waitHere
  have waitRecord : (w.graph e).mbarrier? wait=some (successfulAcquireRecord params thread 1):=by
    simp only [ExecutionGraph.mbarrier?,waitHere,successfulAcquireEvent]
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers wait (successfulAcquireRecord params thread 1) waitRecord
  have trans : Rel.Transitive ((w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers):=by
    intro x y z first last
    exact Rel.tc_trans first last
  have back:=(w.graph e).genericProxyLeg_base _ trans wait read.id ax ay suffix
  have cycle:=Rel.tc_trans back before.1
  have impossible:=constraints.mbarrierSerialization object index index wait wait position position cycle
  exact (Nat.lt_irrefl index) impossible

#print axioms A1CompletionEvidence.no_bulk_completion_to_first_read

/-- For one actual conflicting pair,forward BYTE causality is now excluded,
not just forward base causality. Reverse byte causality still requires an
actual path back to the copy issue and is not assumed impossible here. -/
theorem A1CompletionEvidence.pair_without_forward_cause
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (read : FirstReadCompletion e w loop)
    (copy : A1CompletionEvidence e w) (constraints : CausalityOrderingEvidence e w)
    (admitted : KernelAdmitted (kernel params profile initial)) :
    ∃ pair : AccessPair (w.graph e),pair.readId=read.id ∧
      (w.graph e).asyncEffectOf copy.issue pair.writeId ∧
      ¬(w.graph e).wgmmaAwareCause w.barriers w.mbarriers ⟨6,4098⟩ pair.writeId pair.readId ∧
      ((w.graph e).wgmmaAwareCause w.barriers w.mbarriers ⟨6,4098⟩ pair.readId pair.writeId →
        (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers pair.readId copy.issue):=by
  obtain ⟨pair,readId,owned,noBase,forward,reverse⟩:=copy.pair_remaining_causes read constraints admitted
  refine ⟨pair,readId,owned,?_,reverse⟩
  intro cause
  rcases forward cause with bulk | bulk
  · rw [readId] at bulk
    exact copy.no_bulk_completion_to_first_read profile initial a b pre answers two tail e same w loop read constraints
      pair.writeId owned ⟨6,4098⟩ bulk
  · rw [readId] at bulk
    exact copy.no_bulk_to_first_read profile initial a b pre answers two tail e same w loop read constraints
      pair.writeId owned ⟨6,4098⟩ bulk

#print axioms A1CompletionEvidence.no_bulk_to_first_read
#print axioms A1CompletionEvidence.pair_without_forward_cause
end HopperMatmul.DescriptorBootstrap
