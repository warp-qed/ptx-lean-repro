import Kernels.AmpereTiledMatmul.BootstrapLdProtocol
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def arrivalShape (event : Event SymbolicByte) : Prop :=
  ∀ use,event.kind=.barrierArrive use → use=barrierUse ∧
    ∃ lane : Fin 32,event.origin=.program (activePoint lane 82 0 0) ∨
      event.origin=.program (activePoint lane 86 0 0)
def returnShape (event : Event SymbolicByte) : Prop :=
  ∀ use,event.kind=.barrierReturn use → use=barrierUse ∧
    ∃ lane : Fin 32,event.origin=.program (activePoint lane 82 1 1) ∨
      event.origin=.program (activePoint lane 86 1 1)

theorem thread_arrival_shape (cta : Fin 2) (lane : Fin 32) :
    ∀ event∈threadSequence cta lane,arrivalShape event := by
  fin_cases cta <;>
    simp only [threadSequence,parameterSequence,parameterEvent,activeSequence,
      publicationSequence,cpAsyncEvents,matrixEvents,matrixMultiplyEvent,storeSequence,
      outputWriteEvent,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_nil,
      List.forall_mem_map]
  all_goals simp [arrivalShape,barrierUse,or_imp,forall_and]
  all_goals repeat' first
    | exact ⟨lane,Or.inl rfl⟩
    | exact ⟨lane,Or.inr rfl⟩
    | constructor

theorem thread_return_shape (cta : Fin 2) (lane : Fin 32) :
    ∀ event∈threadSequence cta lane,returnShape event := by
  fin_cases cta <;>
    simp only [threadSequence,parameterSequence,parameterEvent,activeSequence,
      publicationSequence,cpAsyncEvents,matrixEvents,matrixMultiplyEvent,storeSequence,
      outputWriteEvent,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_nil,
      List.forall_mem_map]
  all_goals simp [returnShape,barrierUse,or_imp,forall_and]
  all_goals repeat' first
    | exact ⟨lane,Or.inl rfl⟩
    | exact ⟨lane,Or.inr rfl⟩
    | constructor

theorem graph_arrival_shape (profile : MachineProfile) :
    ∀ id event,(graph profile).event? id=some event → arrivalShape event := by
  apply graph_property profile arrivalShape
  · simp [arrivalShape]
  · simp [arrivalShape]
  · exact thread_arrival_shape
  · intro site
    simp [arrivalShape,observerEvent]

theorem graph_return_shape (profile : MachineProfile) :
    ∀ id event,(graph profile).event? id=some event → returnShape event := by
  apply graph_property profile returnShape
  · simp [returnShape]
  · simp [returnShape]
  · exact thread_return_shape
  · intro site
    simp [returnShape,observerEvent]

theorem arrival_point (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (use : BarrierUse) (h : (graph profile).barrierArrival? id=some (point,use)) :
    (graph profile).programPoint id=some point := by
  obtain ⟨event,he,ho,_⟩:=(graph profile).arrival_info id point use h
  simp [ExecutionGraph.programPoint,he,Event.programPoint,ho,EventOrigin.programPoint]
theorem return_point (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (use : BarrierUse) (h : (graph profile).barrierReturn? id=some (point,use)) :
    (graph profile).programPoint id=some point := by
  obtain ⟨event,he,ho,_⟩:=(graph profile).return_info id point use h
  simp [ExecutionGraph.programPoint,he,Event.programPoint,ho,EventOrigin.programPoint]

theorem arrival_classification (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (use : BarrierUse) (h : (graph profile).barrierArrival? id=some (point,use)) :
    use=barrierUse ∧ ∃ lane : Fin 32,
      (id=activeEventId lane 15 ∧ point=activePoint lane 82 0 0) ∨
      (id=activeEventId lane 32 ∧ point=activePoint lane 86 0 0) := by
  obtain ⟨event,he,ho,hk⟩:=(graph profile).arrival_info id point use h
  obtain ⟨useEq,lane,first | second⟩:=graph_arrival_shape profile id event he use hk
  · have pointEq:=EventOrigin.program.inj (ho.symm.trans first)
    subst point
    exact ⟨useEq,lane,Or.inl ⟨graph_program_points profile _ _ _
      (arrival_point profile _ _ _ h) (arrival_point profile _ _ _ (first_barrier_arrival profile lane)),rfl⟩⟩
  · have pointEq:=EventOrigin.program.inj (ho.symm.trans second)
    subst point
    exact ⟨useEq,lane,Or.inr ⟨graph_program_points profile _ _ _
      (arrival_point profile _ _ _ h) (arrival_point profile _ _ _ (second_barrier_arrival profile lane)),rfl⟩⟩

theorem return_classification (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (use : BarrierUse) (h : (graph profile).barrierReturn? id=some (point,use)) :
    use=barrierUse ∧ ∃ lane : Fin 32,
      (id=activeEventId lane 16 ∧ point=activePoint lane 82 1 1) ∨
      (id=activeEventId lane 33 ∧ point=activePoint lane 86 1 1) := by
  obtain ⟨event,he,ho,hk⟩:=(graph profile).return_info id point use h
  obtain ⟨useEq,lane,first | second⟩:=graph_return_shape profile id event he use hk
  · have pointEq:=EventOrigin.program.inj (ho.symm.trans first)
    subst point
    exact ⟨useEq,lane,Or.inl ⟨graph_program_points profile _ _ _
      (return_point profile _ _ _ h) (return_point profile _ _ _ (first_barrier_return profile lane)),rfl⟩⟩
  · have pointEq:=EventOrigin.program.inj (ho.symm.trans second)
    subst point
    exact ⟨useEq,lane,Or.inr ⟨graph_program_points profile _ _ _
      (return_point profile _ _ _ h) (return_point profile _ _ _ (second_barrier_return profile lane)),rfl⟩⟩

#print axioms thread_arrival_shape
#print axioms thread_return_shape
#print axioms graph_arrival_shape
#print axioms graph_return_shape
#print axioms arrival_point
#print axioms return_point
#print axioms arrival_classification
#print axioms return_classification
end AmpereTiledMatmul.ParameterDependencyForward
