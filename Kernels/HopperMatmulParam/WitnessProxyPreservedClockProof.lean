import Kernels.HopperMatmulParam.WitnessMemorySCPerLocationProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
  (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
  (w : ConsistencyWitness) (empty : w.sc = fun _ _ => False)
local notation "g" => w.graph (matrixObserved p profile initial a b pre)
local notation "base" => ExecutionGraph.wgmmaAwareBaseCausality (w.graph (matrixObserved p profile initial a b pre))
  (matrixCtaMatching p profile initial a b pre w) (matrixMBarrierMatching p profile initial a b pre)
local notation "key" => matrixGraphClockKey p profile initial a b pre w

include empty
/-- Key preservation for the original alias-aware generic path. -/
theorem matrix_generic_leg_clock_key (first last : Nat) (ax ay : ByteAddress)
    (edge : (g).genericProxyLeg base first last ax ay) :
    (key first).Before (key last) := by
  rcases edge with ⟨same,path⟩ | ⟨f,event,here,kind,before,after⟩
  · exact matrix_base_clock_key p profile initial a b pre w empty first last path
  · exact clock_key_before_transitive
      (matrix_base_clock_key p profile initial a b pre w empty first f before)
      (matrix_base_clock_key p profile initial a b pre w empty f last after)

theorem matrix_proxy_preserved_clock_key (byte : PhysicalByte) (first last : Nat)
    (edge : (g).proxyPreservedBaseFor base byte first last) :
    (key first).Before (key last) := by
  have ordered := matrix_base_clock_key p profile initial a b pre w empty
  have leg := matrix_generic_leg_clock_key p profile initial a b pre w empty
  rcases edge with explicit | completion
  · rcases explicit with bidirectional | directional
    · obtain ⟨ax,ay,px,py,hx,hy,hpx,hpy,path⟩ := bidirectional
      rcases path with direct | same | source | destination | both
      · exact ordered first last direct.2.2.2
      · exact ordered first last same.2.2.2
      · obtain ⟨generic,f,bridge,suffix⟩ := source
        obtain ⟨event,fence,actual,here,kind,found,mode,permits,cta,covers,before⟩ := bridge
        exact clock_key_before_transitive (ordered first f before) (leg f last ax ay suffix)
      · obtain ⟨generic,f,bridge,prefixPath⟩ := destination
        obtain ⟨event,fence,actual,here,kind,found,mode,permits,cta,covers,after⟩ := bridge
        exact clock_key_before_transitive (leg first f ax ay prefixPath) (ordered f last after)
      · obtain ⟨f,h,source,destination,middle⟩ := both
        obtain ⟨event,fence,actual,here,kind,found,mode,permits,cta,covers,before⟩ := source
        obtain ⟨event2,fence2,actual2,here2,kind2,found2,mode2,permits2,cta2,covers2,after⟩ := destination
        exact clock_key_before_transitive (ordered first f before)
          (clock_key_before_transitive (leg f h ax ay middle) (ordered h last after))
    · obtain ⟨ax,ay,release,acquire,hx,hy,hpx,hpy,fences,cta,before,communication,aliases,after⟩ := directional
      rcases communication with middle | ⟨write,read,relay⟩
      · exact clock_key_before_transitive (ordered first release before)
          (clock_key_before_transitive (ordered release acquire middle) (ordered acquire last after))
      · exact False.elim (graph_source_no_strong_write p profile initial a b pre
          (matrixObserved p profile initial a b pre) (matrix_observed_complete p profile initial a b pre)
          w write relay.1)
  · obtain ⟨ax,ay,px,py,finish,observe,hx,hy,hpx,hpy,proxy,before,sync,after⟩ := completion
    have middle := matrix_api_completion_clock_key p profile initial a b pre w finish observe sync
    have firstPart : (key first).Before (key observe) := by
      rcases before with same | path
      · subst finish
        exact middle
      · exact clock_key_before_transitive (ordered first finish path) middle
    rcases after with same | path
    · subst observe
      exact firstPart
    · exact clock_key_before_transitive firstPart (ordered observe last path)
end
#print axioms matrix_generic_leg_clock_key
#print axioms matrix_proxy_preserved_clock_key
end HopperMatmulParam.Witness
