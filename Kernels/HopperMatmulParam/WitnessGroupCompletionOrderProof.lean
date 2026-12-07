import Kernels.HopperMatmulParam.WitnessApiCausalOrderProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_source_key_instruction_increase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) (first last firstPhase lastPhase : Nat)
    (firstAsync lastAsync : Bool) (before : first < last) :
    (matrixSourceClockKey p profile initial a b pre thread first firstPhase firstAsync).Before
      (matrixSourceClockKey p profile initial a b pre thread last lastPhase lastAsync) := by
  let clocks := matrixCtaClocks p profile initial a b pre thread
  let firstAdvance := !firstAsync && decide (0 < firstPhase)
  let lastAdvance := !lastAsync && decide (0 < lastPhase)
  let firstEpoch := instructionEpoch clocks first firstAdvance
  let lastEpoch := instructionEpoch clocks last lastAdvance
  have targets : first+(if firstAdvance then 1 else 0) ≤ last+(if lastAdvance then 1 else 0) := by
    cases firstAdvance <;> cases lastAdvance <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  have epochs : firstEpoch ≤ lastEpoch := instruction_epoch_mono clocks first last (by omega) _ _ targets
  change firstEpoch < lastEpoch ∨ firstEpoch = lastEpoch ∧
    ((first : Int)-((clocks[firstEpoch]?.getD 0 : Nat) : Int) <
      (last : Int)-((clocks[lastEpoch]?.getD 0 : Nat) : Int) ∨ _)
  rcases Nat.lt_or_eq_of_le epochs with earlier | same
  · exact Or.inl earlier
  · refine Or.inr ⟨same,Or.inl ?_⟩
    rw [same]
    omega

theorem matrix_async_wait_event
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : AsyncWait)
    (found : (w.graph (matrixObserved p profile initial a b pre)).asyncWait? id = some (point,record)) :
    (w.graph (matrixObserved p profile initial a b pre)).event? id = some ⟨.program point,.asyncWait record⟩ := by
  unfold ExecutionGraph.asyncWait? at found
  cases here : (w.graph (matrixObserved p profile initial a b pre)).event? id with
  | none => simp [here] at found
  | some event =>
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all

theorem matrix_async_wait_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : AsyncWait)
    (found : (w.graph (matrixObserved p profile initial a b pre)).asyncWait? id = some (point,record)) :
    point.phase = 1 := by
  have here := matrix_async_wait_event p profile initial a b pre w id point record found
  obtain ⟨actual,origin,slot,phase,family,pending,full⟩ := graph_source_event_form p profile initial a b pre
    (matrixObserved p profile initial a b pre) (matrix_observed_complete p profile initial a b pre) w id _ here
  have equal := EventOrigin.program.inj origin
  cases equal
  exact phase

theorem matrix_commit_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (id : Nat) (event : Event SymbolicByte)
    (point : ProgramPoint) (family : AsyncFamily)
    (here : (w.graph (matrixObserved p profile initial a b pre)).event? id = some event)
    (origin : event.origin = .program point) (kind : event.kind = .asyncCommit family) :
    point.phase = 1 := by
  have forms := graph_source_event_form p profile initial a b pre
    (matrixObserved p profile initial a b pre) (matrix_observed_complete p profile initial a b pre) w id event here
  rw [SourceEventForm,kind] at forms
  obtain ⟨actual,actualOrigin,slot,phase,familyEq⟩ := forms
  have equal := EventOrigin.program.inj (origin.symm.trans actualOrigin)
  rw [equal]
  exact phase

theorem matrix_async_effect_origin
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (issue id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (found : (w.graph (matrixObserved p profile initial a b pre)).asyncIssue? issue = some (point,record))
    (effect : (w.graph (matrixObserved p profile initial a b pre)).asyncEffectOf issue id) :
    ∃ event agent slot,(w.graph (matrixObserved p profile initial a b pre)).event? id = some event ∧
      event.origin = .asynchronous point.thread point.instruction agent slot := by
  obtain ⟨actualPoint,actualRecord,event,actualIssue,eventHere,identity⟩ := effect
  have records := Option.some.inj (actualIssue.symm.trans found)
  cases records
  have owner := (graph_source_async_identity_rules p profile initial a b pre
    (matrixObserved p profile initial a b pre) (matrix_observed_complete p profile initial a b pre) w).issueOwner issue point record found
  cases actual : event.origin with
  | asynchronous issuer instruction agent slot =>
    have equal : (⟨issuer,instruction,agent⟩ : AsyncIdentity) = record.identity := by
      simpa only [actual,EventOrigin.asyncIdentity?,Option.some.injEq] using identity
    have issuerEq : issuer = point.thread := (congrArg AsyncIdentity.issuer equal).trans owner.1
    have instructionEq : instruction = point.instruction := (congrArg AsyncIdentity.instruction equal).trans owner.2
    exact ⟨event,agent,slot,eventHere,by rw [actual,issuerEq,instructionEq]⟩
  | program _ => simp [actual,EventOrigin.asyncIdentity?] at identity
  | observer _ _ => simp [actual,EventOrigin.asyncIdentity?] at identity
  | boundary _ => simp [actual,EventOrigin.asyncIdentity?] at identity

theorem matrix_group_completion_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (first last : Nat)
    (edge : (w.graph (matrixObserved p profile initial a b pre)).groupCompletionOrder first last) :
    (matrixGraphClockKey p profile initial a b pre w first).Before
      (matrixGraphClockKey p profile initial a b pre w last) := by
  let e := matrixObserved p profile initial a b pre
  let g := w.graph e
  obtain ⟨issue,waitPoint,waitRecord,operation,required,effect,waitHere,memoryHere,restriction⟩ := edge
  obtain ⟨point,record,requiredPoint,requiredRecord,commit,issueHere,requiredWait,completion,firstCommit,commitPo,rank⟩ := required
  have waits := Option.some.inj (requiredWait.symm.trans waitHere)
  cases waits
  obtain ⟨commitEvent,commitPoint,commitHere,commitOrigin,commitKind⟩ := firstCommit.1
  have commitPhase := matrix_commit_phase p profile initial a b pre w commit commitEvent commitPoint _
    commitHere commitOrigin commitKind
  have waitPhase := matrix_async_wait_phase p profile initial a b pre w last waitPoint waitRecord waitHere
  have issueEventHere := g.event_of_async_issue issue point record issueHere
  have waitEventHere := matrix_async_wait_event p profile initial a b pre w last waitPoint waitRecord waitHere
  have issuePointHere := g.program_point_of_event issue _ point issueEventHere rfl
  have commitPointHere := g.program_point_of_event commit commitEvent commitPoint commitHere commitOrigin
  have waitPointHere := g.program_point_of_event last _ waitPoint waitEventHere rfl
  obtain ⟨pi,pc,piHere,pcHere,ownerA,orderA⟩ := firstCommit.2.1
  have piEq := Option.some.inj (piHere.symm.trans issuePointHere)
  have pcEq := Option.some.inj (pcHere.symm.trans commitPointHere)
  rw [piEq,pcEq] at ownerA orderA
  obtain ⟨pc',pw,pcHere',pwHere,ownerB,orderB⟩ := commitPo
  have pcEq' := Option.some.inj (pcHere'.symm.trans commitPointHere)
  have pwEq := Option.some.inj (pwHere.symm.trans waitPointHere)
  rw [pcEq',pwEq] at ownerB orderB
  have sameThread : point.thread = waitPoint.thread := ownerA.trans ownerB
  have beforeClock : point.instruction < waitPoint.instruction := by
    rw [commitPhase,waitPhase] at orderB
    rcases orderA with earlier | ⟨same,phase⟩ <;>
      rcases orderB with later | ⟨same',bad⟩ <;> omega
  obtain ⟨event,agent,slot,eventHere,eventOrigin⟩ :=
    matrix_async_effect_origin p profile initial a b pre w issue first point record issueHere effect
  rw [matrix_graph_clock_key_async p profile initial a b pre w first event point.thread point.instruction agent slot eventHere eventOrigin,
    matrix_graph_clock_key_program p profile initial a b pre w last _ waitPoint waitEventHere rfl]
  change (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p point.thread)
      point.instruction 0 true).Before
    (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p waitPoint.thread)
      waitPoint.instruction waitPoint.phase false)
  rw [sameThread]
  exact matrix_source_key_instruction_increase p profile initial a b pre
    (matrixOwnerCoord p waitPoint.thread) _ _ _ _ true false beforeClock

#print axioms matrix_source_key_instruction_increase
#print axioms matrix_async_effect_origin
#print axioms matrix_group_completion_clock_key
end HopperMatmulParam.Witness
