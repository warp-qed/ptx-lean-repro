import Tests.Execution.TensorMapHistory.HistoryDomainProof
import Common.Proof.Composition.SequentialMemoryOrderingRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 4096

/-- One host input image at stream entry. The old tensor is initialized
separately to3 and7;the new tensor has arbitrary input words. No cached-descriptor
freshness, Oracle answer, memory-order relation or final output is assumed. -/
def inputImage (first second : BitVec 64) : InitialMemory := fun byte=>
  if byte.allocation=0 then
    if within : byte.offset<128 then .tensorMapFragment oldMap ⟨byte.offset,within⟩ else .bits 0
  else if byte.allocation=1 then
    if within : byte.offset<16 then
      integerBytes 8 (if byte.offset<8 then (3 : BitVec 64) else 7) ⟨byte.offset%8,by omega⟩
    else .bits 0
  else if byte.allocation=2 then
    if within : byte.offset<16 then
      integerBytes 8 (if byte.offset<8 then first else second) ⟨byte.offset%8,by omega⟩
    else .bits 0
  else .bits 0

/-- Actual immutable entry bytes for the launch-private parameter allocation.
The successor does not acquire a new persistent global W0. -/
def privateImage (grid : Nat) : InitialMemory := fun byte=>
  if byte.allocation=3+2*grid then
    if within : byte.offset<16 then
      integerBytes 8 (if byte.offset<8 then (256 : BitVec 64) else 1024) ⟨byte.offset%8,by omega⟩
    else .bits 0
  else .bits 0

def producerStage (profile : MachineProfile) : SequentialStage :=
  ⟨producerProgram,geometry 0,profile,memory 0,privateImage 0⟩
def consumerStage (profile : MachineProfile) : SequentialStage :=
  ⟨consumerProgram,geometry 1,profile,memory 1,privateImage 1⟩

/-- A proposed observation payload in an existential candidate, not a new
Observer rule. The SAME22 witness must still justify every one of its bytes. -/
def proposedOutput (first second : BitVec 64) : InitialMemory := fun byte=>
  if byte.allocation=0 then
    if within : byte.offset<128 then .tensorMapFragment newMap ⟨byte.offset,within⟩ else .bits 0
  else inputImage first second byte

noncomputable def producerObserved (profile : MachineProfile) (first second : BitVec 64) :
    ObservedExecution ((producerStage profile).launch (inputImage first second)) where
  execution:=producerCandidate profile ((producerStage profile).input (inputImage first second)) oldMap
  domain:=domain 0
  observed:=proposedOutput first second

noncomputable def consumerObserved (profile : MachineProfile) (first second : BitVec 64) :
    ObservedExecution ((consumerStage profile).launch (producerObserved profile first second).observe) where
  execution:=consumerCandidate profile
    ((consumerStage profile).input (producerObserved profile first second).observe) first second
  domain:=domain 1
  observed:=proposedOutput first second

/-- Raw real common runs are connected before source/admission or consistency
is proved. No separate per-launch Consistent is assumed or conjoined. -/
noncomputable def history (profile : MachineProfile) (first second : BitVec 64) :
    SequentialTrace [producerStage profile,consumerStage profile]
      (inputImage first second) (consumerObserved profile first second).observe :=
  .cons (producerObserved profile first second)
    (.cons (consumerObserved profile first second)
      (.nil (consumerObserved profile first second).observe))

theorem history_complete (profile : MachineProfile) (first second : BitVec 64) :
    (history profile first second).Complete :=
  ⟨producer_complete profile _ oldMap,consumer_complete profile _ first second,True.intro⟩

theorem history_actual_handoffs (profile : MachineProfile) (first second : BitVec 64) :
    (history profile first second).DirectHandoffs := ⟨rfl,rfl,True.intro⟩

theorem producer_candidate_event_count (profile : MachineProfile) (initial : InitialMemory)
    (old : TensorMap2D) : (producerCandidate profile initial old).events.length=6 := by
  change ((geometry 0).threadCoords.flatMap (fun t : ThreadCoord (geometry 0)=>
    (MachineState.run producerProgram (geometry 0) t profile (memory 0) (producerOracle old) 5).events)).length=6
  rw [show (geometry 0).threadCoords=[coord 0] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (MachineState.run producerProgram (geometry 0) (coord 0) profile (memory 0) (producerOracle old) 5).events.length=6
  rw [MachineState.run,producer_run_released]
  rfl

theorem producer_observed_event_count (profile : MachineProfile) (first second : BitVec 64) :
    (producerObserved profile first second).events.length=168 := by
  simp only [ObservedExecution.events,ObservedExecution.observerEvents,List.length_append,
    List.length_cons,List.length_nil,List.length_map]
  change 1+(producerCandidate profile ((producerStage profile).input (inputImage first second)) oldMap).events.length+1+globalSites.length=168
  rw [producer_candidate_event_count]
  rfl

/-- The literal end/start edge of the two REAL complete runs. This theorem
provides control synchronization only;it does not assert a proxy refresh or
accept the as-yet unchecked stream candidate. -/
theorem history_actual_api (profile : MachineProfile) (first second : BitVec 64) :
    (history profile first second).apiSW 7 168 := by
  have edge:=SequentialTrace.api_at_adjacent_snapshots (history profile first second) 0
    ⟨(producerStage profile).launch (inputImage first second),producerObserved profile first second⟩
    ⟨(consumerStage profile).launch (producerObserved profile first second).observe,
      consumerObserved profile first second⟩ rfl rfl (producer_complete profile _ oldMap) rfl
  change (history profile first second).apiSW
    (0+(1+(producerCandidate profile ((producerStage profile).input (inputImage first second)) oldMap).events.length))
    ((producerObserved profile first second).events.length+0) at edge
  rw [producer_candidate_event_count,producer_observed_event_count] at edge
  exact edge

#print axioms history_complete
#print axioms history_actual_handoffs
#print axioms history_actual_api
end PTX.Model.Tests.TensorMapHistory
