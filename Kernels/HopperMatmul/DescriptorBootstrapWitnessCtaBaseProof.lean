import Kernels.HopperMatmul.DescriptorBootstrapWitnessBaseProof
import Kernels.HopperMatmul.SourceProgramIdentityOutputProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def diagnosticCtaPoint (thread : ThreadCoord (geometry params)) (generation : Fin 3) : ProgramPoint:=
  (sourceCtaPoint params thread (if generation.val=0 then firstBarrierSteps params thread+1
    else prefillSteps params thread+(if generation.val=1 then 25 else 50))).1

theorem diagnosticCtaPoint_thread (thread : ThreadCoord (geometry params)) (generation : Fin 3) :
    (diagnosticCtaPoint thread generation).thread=(geometry params).threadId thread:=rfl

theorem diagnosticCtaPoint_slot (thread : ThreadCoord (geometry params)) (generation : Fin 3) :
    (diagnosticCtaPoint thread generation).slot=0 ∧ (diagnosticCtaPoint thread generation).phase=0:=⟨rfl,rfl⟩

theorem diagnosticCtaPoint_clock_order (thread : ThreadCoord (geometry params)) (first last : Fin 3) :
    (diagnosticCtaPoint thread first).instruction<(diagnosticCtaPoint thread last).instruction ↔ first.val<last.val:=by
  fin_cases first <;> fin_cases last <;> cases flag : producerFlag params thread <;>
    simp [diagnosticCtaPoint,sourceCtaPoint,firstBarrierSteps,prefillSteps,flag]

theorem diagnosticCtaMatching_at_point (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (thread : ThreadCoord (geometry params)) (generation : Fin 3)
    (here : graph.programPoint id=some point)
    (clock : point.instruction=(diagnosticCtaPoint thread generation).instruction) :
    (diagnosticCtaMatching graph).generation id=generation.val:=by
  simp only [diagnosticCtaMatching,here]
  rw [clock]
  fin_cases generation <;> cases flag : producerFlag params thread <;>
    simp [diagnosticCtaPoint,sourceCtaPoint,firstBarrierSteps,prefillSteps,flag]

theorem diagnosticWitness_program_points {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) (complete : e.execution.Complete)
    (mbarriers : MBarrierMatching) : ((diagnosticWitness e mbarriers).graph e).uniqueProgramPoints:=
  observed_program_points_unique params profile initial e complete (diagnosticWitness e mbarriers)

theorem graph_cta_return_in_source_thread
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : (w.graph e).barrierReturn? id=some (point,use)) :
    ∃ thread : ThreadCoord (geometry p),
      point.thread=(geometry p).threadId thread ∧ point.slot=1 ∧ point.phase=1 ∧
      (⟨point.thread,point.instruction,0,0⟩,use)∈sourceCtaPoints true (e.execution.finalState thread).events:=by
  obtain ⟨event,here,origin,kind⟩:=(w.graph e).return_info id point use found
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw:=observed_program_event_in_execution e event point observed origin
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  have projected : (⟨point.thread,point.instruction,0,0⟩,use)∈
      sourceCtaPoints true (e.execution.finalState thread).events:=
    List.mem_filterMap.mpr ⟨event,member,by simp [sourceCta?,origin,kind]⟩
  have emitter:=(complete_source_cta_metadata p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) true _ use projected).1
  have property:=complete_thread_program_identity p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)
  have shape:=property.returns event member point use (by cases event;cases origin;cases kind;rfl)
  exact ⟨thread,emitter,shape.1,shape.2,projected⟩

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem diagnostic_cta_source_member (thread : ThreadCoord (geometry params)) (returning : Bool)
    (point : ProgramPoint) (use : BarrierUse) :
    (point,use)∈sourceCtaPoints returning (e.execution.finalState thread).events ↔
      ∃ generation : Fin 3,point=diagnosticCtaPoint thread generation ∧ use=⟨0,none,true⟩:=by
  rw [investigation_thread_cta_points profile initial a b pre answers two tail e same thread returning]
  constructor
  · intro member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with first | second | third
    · exact ⟨0,congrArg Prod.fst first,congrArg Prod.snd first⟩
    · exact ⟨1,congrArg Prod.fst second,congrArg Prod.snd second⟩
    · exact ⟨2,congrArg Prod.fst third,congrArg Prod.snd third⟩
  · rintro ⟨generation,rfl,rfl⟩
    fin_cases generation <;> simp [diagnosticCtaPoint,sourceCtaPoint]

theorem diagnostic_cta_arrival_data (mbarriers : MBarrierMatching) (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : ((diagnosticWitness e mbarriers).graph e).barrierArrival? id=some (point,use)) :
    ∃ thread : ThreadCoord (geometry params),∃ generation : Fin 3,
      point=diagnosticCtaPoint thread generation ∧ use=⟨0,none,true⟩ ∧
      (diagnosticWitness e mbarriers).barriers.generation id=generation.val:=by
  have complete : e.execution.Complete:=by rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
  obtain ⟨thread,owner,member⟩:=graph_cta_arrival_in_source_thread params profile initial e (diagnosticWitness e mbarriers) complete id point use found
  obtain ⟨generation,equal,useEq⟩:=(diagnostic_cta_source_member profile initial a b pre answers two tail e same thread false point use).mp member
  obtain ⟨event,here,origin,kind⟩:=((diagnosticWitness e mbarriers).graph e).arrival_info id point use found
  have pointHere : (diagnosticGraph e).programPoint id=some point:=by
    change ((diagnosticWitness e mbarriers).graph e).programPoint id=some point
    simp [ExecutionGraph.programPoint,here,Event.programPoint,origin,EventOrigin.programPoint]
  exact ⟨thread,generation,equal,useEq,diagnosticCtaMatching_at_point _ id point thread generation pointHere (by simpa only [] using congrArg (fun normalized : ProgramPoint=>normalized.instruction) equal)⟩

theorem diagnostic_cta_return_data (mbarriers : MBarrierMatching) (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : ((diagnosticWitness e mbarriers).graph e).barrierReturn? id=some (point,use)) :
    ∃ thread : ThreadCoord (geometry params),∃ generation : Fin 3,
      ⟨point.thread,point.instruction,0,0⟩=diagnosticCtaPoint thread generation ∧
      point.slot=1 ∧ point.phase=1 ∧ use=⟨0,none,true⟩ ∧
      (diagnosticWitness e mbarriers).barriers.generation id=generation.val:=by
  have complete : e.execution.Complete:=by rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
  obtain ⟨thread,owner,slot,phase,member⟩:=graph_cta_return_in_source_thread params profile initial e (diagnosticWitness e mbarriers) complete id point use found
  obtain ⟨generation,equal,useEq⟩:=(diagnostic_cta_source_member profile initial a b pre answers two tail e same thread true _ use).mp member
  obtain ⟨event,here,origin,kind⟩:=((diagnosticWitness e mbarriers).graph e).return_info id point use found
  have pointHere : (diagnosticGraph e).programPoint id=some point:=by
    change ((diagnosticWitness e mbarriers).graph e).programPoint id=some point
    simp [ExecutionGraph.programPoint,here,Event.programPoint,origin,EventOrigin.programPoint]
  exact ⟨thread,generation,equal,slot,phase,useEq,diagnosticCtaMatching_at_point _ id point thread generation pointHere (by simpa only [] using congrArg (fun normalized : ProgramPoint=>normalized.instruction) equal)⟩
end Actual
#print axioms diagnosticCtaPoint_clock_order
#print axioms diagnosticCtaMatching_at_point
#print axioms diagnosticWitness_program_points
#print axioms graph_cta_return_in_source_thread
#print axioms diagnostic_cta_source_member
#print axioms diagnostic_cta_arrival_data
#print axioms diagnostic_cta_return_data
end HopperMatmul.DescriptorBootstrap
