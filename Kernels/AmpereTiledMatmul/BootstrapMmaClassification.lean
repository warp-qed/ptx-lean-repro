import Kernels.AmpereTiledMatmul.BootstrapAsyncIdentities
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def mmaShape (event : Event SymbolicByte) : Prop :=
  ∀ record,event.kind=.mma16816 record →
    ∃ lane : Fin 32,event.origin=.program (activePoint lane 85 0 0) ∧ record=recordMma

theorem thread_mma_shape (cta : Fin 2) (lane : Fin 32) :
    ∀ event∈threadSequence cta lane,mmaShape event := by
  fin_cases cta <;>
    simp only [threadSequence,parameterSequence,parameterEvent,activeSequence,
      publicationSequence,cpAsyncEvents,matrixEvents,matrixMultiplyEvent,storeSequence,
      outputWriteEvent,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_nil,
      List.forall_mem_map]
  all_goals simp [mmaShape,or_imp,forall_and]
  exact ⟨⟨lane,rfl⟩,rfl⟩

theorem graph_mma_shape (profile : MachineProfile) :
    ∀ id event,(graph profile).event? id=some event → mmaShape event := by
  apply graph_property profile mmaShape
  · simp [mmaShape]
  · simp [mmaShape]
  · exact thread_mma_shape
  · intro site
    simp [mmaShape,observerEvent]

theorem mma_info (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (record : Mma16816Record) (h : (graph profile).mma16816? id=some (point,record)) :
    (graph profile).programPoint id=some point ∧
      ∃ lane : Fin 32,point=activePoint lane 85 0 0 ∧ record=recordMma := by
  unfold ExecutionGraph.mma16816? at h
  cases he : (graph profile).event? id with
  | none=>simp only [he,reduceCtorEq] at h
  | some event=>
    have shape:=graph_mma_shape profile id event he
    rw [he] at h
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp only [ho,hk,reduceCtorEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨lane,origin,recordEq⟩:=shape _ hk
    exact ⟨by simp [ExecutionGraph.programPoint,he,Event.programPoint,ho,EventOrigin.programPoint],
      lane,EventOrigin.program.inj (ho.symm.trans origin),recordEq⟩

theorem mma_classification (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (record : Mma16816Record) (h : (graph profile).mma16816? id=some (point,record)) :
    ∃ lane : Fin 32,id=activeEventId lane 31 ∧
      point=activePoint lane 85 0 0 ∧ record=recordMma := by
  obtain ⟨hp,lane,rfl,rfl⟩:=mma_info profile id point record h
  have known:=(mma_info profile _ _ _ (mma_event profile lane)).1
  exact ⟨lane,graph_program_points profile _ _ _ hp known,rfl,rfl⟩

#print axioms thread_mma_shape
#print axioms graph_mma_shape
#print axioms mma_info
#print axioms mma_classification
end AmpereTiledMatmul.ParameterDependencyForward
