import Kernels.AmpereTiledMatmul.BootstrapEventLookup
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem graph_property (profile : MachineProfile) (P : Event SymbolicByte → Prop)
    (start : P ⟨.boundary params.launch,.boundary .kernelStart⟩)
    (finish : P ⟨.boundary params.launch,.boundary .kernelEnd⟩)
    (threads : ∀ cta lane,∀ e∈threadSequence cta lane,P e)
    (observers : ∀ site,P (observerEvent params.launch site ((observed profile).observed site.physical))) :
    ∀ id e,(graph profile).event? id=some e → P e := by
  have root : ∀ e∈([⟨.boundary params.launch,.boundary .kernelStart⟩] : List (Event SymbolicByte)),P e := by
    intro e he
    simp only [List.mem_singleton] at he
    subst e
    exact start
  have done : ∀ e∈([⟨.boundary params.launch,.boundary .kernelEnd⟩] : List (Event SymbolicByte)),P e := by
    intro e he
    simp only [List.mem_singleton] at he
    subst e
    exact finish
  have raw : ∀ e∈(List.finRange 2).flatMap (fun cta=>
      (List.finRange 32).flatMap (fun lane=>threadSequence cta lane)),P e := by
    intro e member
    obtain ⟨cta,_,member⟩:=List.mem_flatMap.mp member
    obtain ⟨lane,_,member⟩:=List.mem_flatMap.mp member
    exact threads cta lane e member
  have observer : ∀ e∈(observed profile).observerEvents,P e := by
    intro e member
    change e∈(observed profile).domain.sites.map
      (fun site=>observerEvent params.launch site ((observed profile).observed site.physical)) at member
    obtain ⟨site,_,eq⟩:=List.mem_map.mp member
    rw [←eq]
    exact observers site
  have all : ∀ e∈(graph profile).events,P e := by
    rw [graph_events]
    simp only [List.forall_mem_append]
    aesop
  intro id e he
  exact all e (List.mem_of_getElem? he)

def activePoint (lane : Fin 32) (clock slot phase : Nat) : ProgramPoint :=
  ⟨(geometry params).threadId (thread 1 lane),clock,slot,phase⟩
def copyRecord (lane : Fin 32) (clock : Nat) : AsyncIssueRecord :=
  ⟨⟨(geometry params).threadId (thread 1 lane),clock,0⟩,.group .copy⟩

theorem copy_a_issue (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).asyncIssue? (activeEventId lane 7)=some (activePoint lane 78 0 0,copyRecord lane 78) := by
  unfold ExecutionGraph.asyncIssue?
  rw [active_event_lookup profile lane 7 (by decide)]
  rfl
theorem copy_b_issue (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).asyncIssue? (activeEventId lane 10)=some (activePoint lane 79 0 0,copyRecord lane 79) := by
  unfold ExecutionGraph.asyncIssue?
  rw [active_event_lookup profile lane 10 (by decide)]
  rfl
theorem copy_wait (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).asyncWait? (activeEventId lane 14)=some (activePoint lane 81 0 0,⟨.copy,0,.full⟩) := by
  unfold ExecutionGraph.asyncWait?
  rw [active_event_lookup profile lane 14 (by decide)]
  rfl

def barrierUse : BarrierUse := ⟨0,none,true⟩
theorem first_barrier_arrival (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).barrierArrival? (activeEventId lane 15)=some (activePoint lane 82 0 0,barrierUse) := by
  unfold ExecutionGraph.barrierArrival?
  rw [active_event_lookup profile lane 15 (by decide)]
  rfl
theorem first_barrier_return (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).barrierReturn? (activeEventId lane 16)=some (activePoint lane 82 1 1,barrierUse) := by
  unfold ExecutionGraph.barrierReturn?
  rw [active_event_lookup profile lane 16 (by decide)]
  rfl
theorem second_barrier_arrival (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).barrierArrival? (activeEventId lane 32)=some (activePoint lane 86 0 0,barrierUse) := by
  unfold ExecutionGraph.barrierArrival?
  rw [active_event_lookup profile lane 32 (by decide)]
  rfl
theorem second_barrier_return (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).barrierReturn? (activeEventId lane 33)=some (activePoint lane 86 1 1,barrierUse) := by
  unfold ExecutionGraph.barrierReturn?
  rw [active_event_lookup profile lane 33 (by decide)]
  rfl

noncomputable def recordA (lane : Fin 32) : LdMatrixRecord := (dataA lane).record {pc:=82}
noncomputable def recordB (lane : Fin 32) : LdMatrixRecord := (dataB lane).record {pc:=83}
noncomputable def recordMma : Mma16816Record := mmaData.record {pc:=84} mmaInstruction

theorem matrix_a_event (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).ldMatrix? (activeEventId lane 17)=some (activePoint lane 83 0 0,recordA lane) := by
  unfold ExecutionGraph.ldMatrix?
  rw [active_event_lookup profile lane 17 (by decide)]
  rfl
theorem matrix_b_event (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).ldMatrix? (activeEventId lane 26)=some (activePoint lane 84 0 0,recordB lane) := by
  unfold ExecutionGraph.ldMatrix?
  rw [active_event_lookup profile lane 26 (by decide)]
  rfl
theorem mma_event (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).mma16816? (activeEventId lane 31)=some (activePoint lane 85 0 0,recordMma) := by
  unfold ExecutionGraph.mma16816?
  rw [active_event_lookup profile lane 31 (by decide)]
  rfl

#print axioms graph_property
#print axioms copy_a_issue
#print axioms copy_b_issue
#print axioms copy_wait
#print axioms first_barrier_arrival
#print axioms first_barrier_return
#print axioms second_barrier_arrival
#print axioms second_barrier_return
#print axioms matrix_a_event
#print axioms matrix_b_event
#print axioms mma_event
end AmpereTiledMatmul.ParameterDependencyForward
