import Kernels.AmpereTiledMatmul.BootstrapMmaProtocol
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def ldShape (event : Event SymbolicByte) : Prop :=
  ∀ record,event.kind=.ldMatrix record →
    ∃ lane : Fin 32,
      (event.origin=.program (activePoint lane 83 0 0) ∧ record=recordA lane) ∨
      (event.origin=.program (activePoint lane 84 0 0) ∧ record=recordB lane)

theorem thread_ld_shape (cta : Fin 2) (lane : Fin 32) :
    ∀ event∈threadSequence cta lane,ldShape event := by
  fin_cases cta <;>
    simp only [threadSequence,parameterSequence,parameterEvent,activeSequence,
      publicationSequence,cpAsyncEvents,matrixEvents,matrixMultiplyEvent,storeSequence,
      outputWriteEvent,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_nil,
      List.forall_mem_map]
  all_goals simp [ldShape,or_imp,forall_and]
  all_goals repeat' first
    | exact ⟨lane,Or.inl ⟨rfl,rfl⟩⟩
    | exact ⟨lane,Or.inr ⟨rfl,rfl⟩⟩
    | constructor

theorem graph_ld_shape (profile : MachineProfile) :
    ∀ id event,(graph profile).event? id=some event → ldShape event := by
  apply graph_property profile ldShape
  · simp [ldShape]
  · simp [ldShape]
  · exact thread_ld_shape
  · intro site
    simp [ldShape,observerEvent]

theorem ld_info (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (record : LdMatrixRecord) (h : (graph profile).ldMatrix? id=some (point,record)) :
    (graph profile).programPoint id=some point ∧
      ∃ lane : Fin 32,
        (point=activePoint lane 83 0 0 ∧ record=recordA lane) ∨
        (point=activePoint lane 84 0 0 ∧ record=recordB lane) := by
  unfold ExecutionGraph.ldMatrix? at h
  cases he : (graph profile).event? id with
  | none=>simp only [he,reduceCtorEq] at h
  | some event=>
    have shape:=graph_ld_shape profile id event he
    rw [he] at h
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp only [ho,hk,reduceCtorEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨lane,first | second⟩:=shape _ hk
    · exact ⟨by simp [ExecutionGraph.programPoint,he,Event.programPoint,ho,EventOrigin.programPoint],
        lane,Or.inl ⟨EventOrigin.program.inj (ho.symm.trans first.1),first.2⟩⟩
    · exact ⟨by simp [ExecutionGraph.programPoint,he,Event.programPoint,ho,EventOrigin.programPoint],
        lane,Or.inr ⟨EventOrigin.program.inj (ho.symm.trans second.1),second.2⟩⟩

theorem ld_classification (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (record : LdMatrixRecord) (h : (graph profile).ldMatrix? id=some (point,record)) :
    ∃ lane : Fin 32,
      (id=activeEventId lane 17 ∧ point=activePoint lane 83 0 0 ∧ record=recordA lane) ∨
      (id=activeEventId lane 26 ∧ point=activePoint lane 84 0 0 ∧ record=recordB lane) := by
  obtain ⟨hp,lane,first | second⟩:=ld_info profile id point record h
  · rcases first with ⟨rfl,rfl⟩
    have known:=(ld_info profile _ _ _ (matrix_a_event profile lane)).1
    exact ⟨lane,Or.inl ⟨graph_program_points profile _ _ _ hp known,rfl,rfl⟩⟩
  · rcases second with ⟨rfl,rfl⟩
    have known:=(ld_info profile _ _ _ (matrix_b_event profile lane)).1
    exact ⟨lane,Or.inr ⟨graph_program_points profile _ _ _ hp known,rfl,rfl⟩⟩

#print axioms thread_ld_shape
#print axioms graph_ld_shape
#print axioms ld_info
#print axioms ld_classification
end AmpereTiledMatmul.ParameterDependencyForward
