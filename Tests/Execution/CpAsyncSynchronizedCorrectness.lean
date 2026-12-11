import Common.Proof.Execution.Collectives.CpAsyncOrdinaryDataRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Common.Proof
import Tests.Execution.CpAsyncSynchronized

/- Universal finite-run correctness for the fixed-input synchronized copy
regression, using the existing common model without any new constraints.
Arbitrary oracle, step bound, legal Observer domain, RF/CO/SC and matching.
This remains a foundation regression under ComponentConsistent, not a migrated
paper application or a finalized/semantically certified Consistent theorem. -/

namespace PTX.Tests.CpAsyncSynchronizedExecution.UnknownOracle
open PTX.Model
open PTX.Tests.CpAsyncWeakExecution

def sourceAccess (bytes : Fin 8 → SymbolicByte) : MemoryAccess SymbolicByte :=
  ⟨CpAsyncWeakExecution.sourceAccess.footprint,bytes⟩
def copyAccess (bytes : Fin 8 → SymbolicByte) : MemoryAccess SymbolicByte :=
  ⟨CpAsyncWeakExecution.copyAccess.footprint,bytes⟩
def seed (bytes : Fin 8 → SymbolicByte) : MachineState :=
  let events := state.events++cpAsyncEvents thread 1 (some (sourceAccess bytes)) (copyAccess bytes)
  {state with query := 1,events := events}.advance
def committed (bytes : Fin 8 → SymbolicByte) : MachineState :=
  ((seed bytes).emitKinds geometry coord [.asyncCommit .copy]).advance
def waited (bytes : Fin 8 → SymbolicByte) : MachineState :=
  ((committed bytes).emitKinds geometry coord [.asyncWait ⟨.copy,0,.full⟩]).advance

theorem source_valid (bytes : Fin 8 → SymbolicByte) :
    MachineState.makeMemoryAccess memory thread .global 16 ⟨8,by decide,bytes⟩ 8=.ok (sourceAccess bytes) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .global 16 _ 8 ⟨.global 0,16⟩
  all_goals first | decide | (simp only [AddressModel.footprintMatches,Footprint.byteAt];clear bytes;decide)
theorem copy_valid (bytes : Fin 8 → SymbolicByte) :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0 ⟨8,by decide,bytes⟩ 8=.ok (copyAccess bytes) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (simp only [AddressModel.footprintMatches,Footprint.byteAt];clear bytes;decide)

theorem actual_copy_of_oracle (O : Oracle) (bytes : Fin 8 → SymbolicByte)
    (ho : O 0=.bytes 8 bytes) :
    state.evalCpAsync geometry coord memory O copySpec=.ok (seed bytes) := by
  have hp : paddedBytes bytes 8=bytes := by funext i;simp [paddedBytes]
  apply MachineState.evalCpAsync_nonempty (ordinary := by rfl) state geometry coord memory O copySpec 16 0 8 (by decide)
    ⟨8,by decide,bytes⟩ (sourceAccess bytes) (copyAccess bytes)
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · change MachineState.readOracleBytes O 0 8 (by decide)=.ok ⟨8,by decide,bytes⟩
    simp [MachineState.readOracleBytes,ho]
  · exact source_valid bytes
  · change MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨8,by decide,paddedBytes bytes 8⟩ 8=.ok (copyAccess bytes)
    rw [hp]
    exact copy_valid bytes

theorem successful_copy_has_actual_oracle_bytes (O : Oracle) (next : MachineState)
    (h : state.evalCpAsync geometry coord memory O copySpec=.ok next) :
    ∃ bytes : Fin 8 → SymbolicByte,O 0=.bytes 8 bytes ∧ next=seed bytes := by
  obtain ⟨source,destination,count,read,write,query,_,_,hc,_,hdata,_⟩ :=
    MachineState.evalCpAsync_inputs_and_data_provenance state next geometry coord memory O copySpec h
  change Except.ok 8=Except.ok count at hc
  cases hc
  obtain ⟨payload,access,hsize,horacle,_⟩ :=
    MachineState.CpAsyncDataEvidence.positive_ordinary_source state geometry coord memory O copySpec
      source destination 8 (by decide) read write query hdata (by rfl)
  rcases payload with ⟨size,positive,bytes⟩
  change size=8 at hsize
  subst size
  change O 0=.bytes 8 bytes at horacle
  refine ⟨bytes,horacle,?_⟩
  exact Except.ok.inj (h.symm.trans (actual_copy_of_oracle O bytes horacle))

theorem run_copy (profile : MachineProfile) (O : Oracle) (bytes : Fin 8 → SymbolicByte)
    (ho : O 0=.bytes 8 bytes) :
    MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 1=seed bytes := by
  change state.step geometry coord profile memory O ⟨none,.cpAsync copySpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_copy_of_oracle O bytes ho]
  rfl
theorem run_commit (profile : MachineProfile) (O : Oracle) (bytes : Fin 8 → SymbolicByte)
    (ho : O 0=.bytes 8 bytes) :
    MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 2=committed bytes := by
  change MachineState.tick CpAsyncSynchronizedExecution.program geometry coord profile memory O
    (MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 1)=_
  rw [run_copy profile O bytes ho]
  rfl
theorem run_wait (profile : MachineProfile) (O : Oracle) (bytes : Fin 8 → SymbolicByte)
    (ho : O 0=.bytes 8 bytes) :
    MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 3=waited bytes := by
  change MachineState.tick CpAsyncSynchronizedExecution.program geometry coord profile memory O
    (MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 2)=_
  rw [run_commit profile O bytes ho]
  rfl

theorem complete_run_supplies_source_bytes (profile : MachineProfile) (O : Oracle) (steps : Nat)
    (hexit : (MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O steps).status=.exited) :
    ∃ bytes : Fin 8 → SymbolicByte,O 0=.bytes 8 bytes := by
  have hbound : 0 < steps := by
    by_contra hn
    have he : steps=0 := by omega
    subst steps
    change MachineStatus.running=.exited at hexit
    cases hexit
  obtain ⟨next,hcopy,_⟩ :=
    MachineState.run_unconditional_opcode_success_of_exit CpAsyncSynchronizedExecution.program
      geometry coord profile memory O steps 0 (.cpAsync copySpec) hexit hbound rfl rfl
  change state.evalCpAsync geometry coord memory O copySpec=.ok next at hcopy
  obtain ⟨bytes,ho,_⟩ := successful_copy_has_actual_oracle_bytes O next hcopy
  exact ⟨bytes,ho⟩

#print axioms successful_copy_has_actual_oracle_bytes
#print axioms complete_run_supplies_source_bytes

def loadedAccess (value : BitVec 64) : MemoryAccess SymbolicByte :=
  ⟨CpAsyncWeakExecution.copyAccess.footprint,integerBytes 8 value⟩
def storedAccess (value : BitVec 64) : MemoryAccess SymbolicByte :=
  ⟨CpAsyncWeakExecution.storeAccess.footprint,integerBytes 8 value⟩
def loadEvent (value : BitVec 64) : Event SymbolicByte :=
  ⟨.program ⟨thread,4,0,0⟩,.memory
    ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (loadedAccess value),none⟩⟩
def storeEvent (value : BitVec 64) : Event SymbolicByte :=
  ⟨.program ⟨thread,5,0,0⟩,.memory
    ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (storedAccess value)⟩⟩
def loaded (bytes : Fin 8 → SymbolicByte) (value : BitVec 64) : MachineState :=
  ({waited bytes with query := 2,events := (waited bytes).events++[loadEvent value]}.advance).write 0 (.bits 64 value)
def stored (bytes : Fin 8 → SymbolicByte) (value : BitVec 64) : MachineState :=
  {loaded bytes value with events := (loaded bytes value).events++[storeEvent value]}.advance
def exited (bytes : Fin 8 → SymbolicByte) (value : BitVec 64) : MachineState :=
  { (stored bytes value).advance with
    status := .exited
    events := (stored bytes value).events++[⟨.program ⟨thread,6,0,0⟩,.threadExit⟩] }

theorem load_valid (value : BitVec 64) :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨8,by decide,integerBytes 8 value⟩ 8=.ok (loadedAccess value) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (simp only [AddressModel.footprintMatches,Footprint.byteAt];clear value;decide)
theorem store_valid (value : BitVec 64) :
    MachineState.makeMemoryAccess memory thread .global 0
      ⟨8,by decide,integerBytes 8 value⟩ 8=.ok (storedAccess value) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .global 0 _ 8 ⟨.global 0,0⟩
  all_goals first | decide | (simp only [AddressModel.footprintMatches,Footprint.byteAt];clear value;decide)

theorem actual_load_of_oracle (O : Oracle) (bytes : Fin 8 → SymbolicByte) (value : BitVec 64)
    (ho : O 1=.scalar (.bits 64 value)) :
    (waited bytes).evalLoad geometry coord memory O loadSpec=.ok (loaded bytes value) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 value)=some ⟨8,by decide,integerBytes 8 value⟩ := rfl
  have ha := load_valid value
  dsimp [thread] at ha
  simp [MachineState.evalLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.inputNextQuery,AddressModel.entryParameterAddress,loadSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.readOracle,MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,
    he,IntegerWidth.bits,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
    waited,committed,seed,state,MachineState.initial,MachineState.advance,MachineState.emitKinds,
    loadedAccess,ha,loaded,loadEvent,MachineState.emitMemory,MachineState.write,ho,Except.mapError,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem unsigned64_value_shape (value : Scalar)
    (h : (ScalarType.unsigned .w64).accepts value) :
    ∃ bits : BitVec 64,value=.bits 64 bits := by
  cases value with
  | predicate predicate => cases h
  | real format value => cases h
  | packedReal format lanes values => cases h
  | bits width bits =>
    change width=64 at h
    cases h
    exact ⟨bits,rfl⟩

theorem successful_load_has_actual_oracle_value (O : Oracle) (bytes : Fin 8 → SymbolicByte) (next : MachineState)
    (h : (waited bytes).evalLoad geometry coord memory O loadSpec=.ok next) :
    ∃ value : BitVec 64,O 1=.scalar (.bits 64 value) ∧ next=loaded bytes value := by
  obtain ⟨raw,value,_,_,_,ho,htype,_⟩ :=
    MachineState.evalLoad_data_provenance (waited bytes) next geometry coord memory O loadSpec h
  have ht : (ScalarType.unsigned .w64).accepts value := htype
  obtain ⟨bits,rfl⟩ := unsigned64_value_shape value ht
  have source:=MachineState.readLoadValue_oracle_of_nonparam memory (geometry.threadId coord)
    O (waited bytes).query loadSpec.space raw loadSpec.type (.bits 64 bits) (by decide) (by rfl) ho
  change O 1=.scalar (.bits 64 bits) at source
  exact ⟨bits,source,Except.ok.inj (h.symm.trans (actual_load_of_oracle O bytes bits source))⟩

theorem actual_store (_O : Oracle) (bytes : Fin 8 → SymbolicByte) (value : BitVec 64) :
    (loaded bytes value).evalStore geometry coord memory storeSpec=.ok (stored bytes value) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 value)=some ⟨8,by decide,integerBytes 8 value⟩ := rfl
  have ha := store_valid value
  dsimp [thread] at ha
  simp [MachineState.evalStore,storeSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.requireTransferType,ScalarType.acceptsRegister,ScalarType.accepts,he,IntegerWidth.bits,
    ordinaryMemorySemanticsIn,ordinaryStoreWritable,MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
    loaded,waited,committed,seed,state,MachineState.initial,MachineState.advance,MachineState.emitKinds,
    MachineState.write,put,storedAccess,ha,stored,storeEvent,MachineState.emitMemory,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem run_load (profile : MachineProfile) (O : Oracle) (bytes : Fin 8 → SymbolicByte) (value : BitVec 64)
    (hcopy : O 0=.bytes 8 bytes) (hload : O 1=.scalar (.bits 64 value)) :
    MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 4=loaded bytes value := by
  change MachineState.tick CpAsyncSynchronizedExecution.program geometry coord profile memory O
    (MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 3)=_
  rw [run_wait profile O bytes hcopy]
  change (waited bytes).step geometry coord profile memory O ⟨none,.load loadSpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_load_of_oracle O bytes value hload];rfl

theorem run_store (profile : MachineProfile) (O : Oracle) (bytes : Fin 8 → SymbolicByte) (value : BitVec 64)
    (hcopy : O 0=.bytes 8 bytes) (hload : O 1=.scalar (.bits 64 value)) :
    MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 5=stored bytes value := by
  change MachineState.tick CpAsyncSynchronizedExecution.program geometry coord profile memory O
    (MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 4)=_
  rw [run_load profile O bytes value hcopy hload]
  change (loaded bytes value).step geometry coord profile memory O ⟨none,.store storeSpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_store O bytes value];rfl

theorem run_exit (profile : MachineProfile) (O : Oracle) (bytes : Fin 8 → SymbolicByte) (value : BitVec 64)
    (hcopy : O 0=.bytes 8 bytes) (hload : O 1=.scalar (.bits 64 value)) :
    MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 6=exited bytes value := by
  change MachineState.tick CpAsyncSynchronizedExecution.program geometry coord profile memory O
    (MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 5)=_
  rw [run_store profile O bytes value hcopy hload]
  rfl

theorem complete_run_normal_form (profile : MachineProfile) (O : Oracle) (steps : Nat)
    (hexit : (MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O steps).status=.exited) :
    ∃ (bytes : Fin 8 → SymbolicByte) (value : BitVec 64),
      O 0=.bytes 8 bytes ∧ O 1=.scalar (.bits 64 value) ∧ 6 ≤ steps ∧
      MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O steps=exited bytes value := by
  obtain ⟨bytes,hcopy⟩ := complete_run_supplies_source_bytes profile O steps hexit
  have hbound : 3 < steps := by
    by_contra hn
    have hc : steps=0 ∨ steps=1 ∨ steps=2 ∨ steps=3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · change MachineStatus.running=.exited at hexit
      cases hexit
    · rw [run_copy profile O bytes hcopy] at hexit
      cases hexit
    · rw [run_commit profile O bytes hcopy] at hexit
      cases hexit
    · rw [run_wait profile O bytes hcopy] at hexit
      cases hexit
  obtain ⟨next,hload,_⟩ :=
    MachineState.run_unconditional_load_success_of_exit CpAsyncSynchronizedExecution.program
      geometry coord profile memory O steps 3 loadSpec hexit hbound
      (by rw [run_wait profile O bytes hcopy];rfl)
      (by rw [run_wait profile O bytes hcopy];rfl)
  rw [run_wait profile O bytes hcopy] at hload
  obtain ⟨value,hvalue,_⟩ := successful_load_has_actual_oracle_value O bytes next hload
  have hsix : 6 ≤ steps := by
    by_contra hn
    have hc : steps=4 ∨ steps=5 := by omega
    rcases hc with rfl | rfl
    · rw [run_load profile O bytes value hcopy hvalue] at hexit
      cases hexit
    · rw [run_store profile O bytes value hcopy hvalue] at hexit
      cases hexit
  refine ⟨bytes,value,hcopy,hvalue,hsix,?_⟩
  have hexit6 : (MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory O 6).status=.exited := by
    rw [run_exit profile O bytes value hcopy hvalue]
    rfl
  have hfreeze := MachineState.run_after_exit CpAsyncSynchronizedExecution.program geometry coord profile memory O
    6 (steps-6) hexit6
  have hsum : 6+(steps-6)=steps := by omega
  rw [hsum,run_exit profile O bytes value hcopy hvalue] at hfreeze
  exact hfreeze

#print axioms successful_load_has_actual_oracle_value
#print axioms complete_run_normal_form


def rawEvents (bytes : Fin 8 → SymbolicByte) (value : BitVec 64) : List (Event SymbolicByte) :=
  (exited bytes value).events
def prefixEvents (bytes : Fin 8 → SymbolicByte) (value : BitVec 64) : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++rawEvents bytes value++
    [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]

theorem complete_candidate_event_normal_form (profile : MachineProfile)
    (e : ExecutionCandidate (CpAsyncSynchronizedExecution.kernel profile)) (complete : e.Complete) :
    ∃ (bytes : Fin 8 → SymbolicByte) (value : BitVec 64),
      e.oracle coord 0=.bytes 8 bytes ∧ e.oracle coord 1=.scalar (.bits 64 value) ∧
      e.events=rawEvents bytes value := by
  obtain ⟨bytes,value,hcopy,hvalue,_,hstate⟩ :=
    complete_run_normal_form profile (e.oracle coord) (e.steps coord) (complete coord)
  refine ⟨bytes,value,hcopy,hvalue,?_⟩
  have ht : geometry.threadCoords=[coord] := rfl
  change geometry.threadCoords.flatMap (fun t : ThreadCoord geometry => e.threadEvents t)=_
  rw [ht]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (MachineState.run CpAsyncSynchronizedExecution.program geometry coord profile memory
    (e.oracle coord) (e.steps coord)).events=_
  rw [hstate]
  rfl

theorem complete_observed_event_normal_form (profile : MachineProfile)
    (e : ObservedExecution (CpAsyncSynchronizedExecution.kernel profile)) (complete : e.execution.Complete) :
    ∃ (bytes : Fin 8 → SymbolicByte) (value : BitVec 64),
      e.execution.oracle coord 0=.bytes 8 bytes ∧ e.execution.oracle coord 1=.scalar (.bits 64 value) ∧
      e.events=prefixEvents bytes value++
        e.domain.sites.map (fun site => observerEvent geometry.launch site (e.observed site.physical)) := by
  obtain ⟨bytes,value,hcopy,hvalue,he⟩ :=
    complete_candidate_event_normal_form profile e.execution complete
  refine ⟨bytes,value,hcopy,hvalue,?_⟩
  simp only [ObservedExecution.events,ObservedExecution.observerEvents]
  rw [he]
  rfl

theorem prefix_inventory (bytes : Fin 8 → SymbolicByte) (value : BitVec 64) :
    prefixEvents bytes value=[
    ⟨.boundary geometry.launch,.boundary .kernelStart⟩,
    ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,
    ⟨.program ⟨thread,1,0,0⟩,.asyncIssue ⟨⟨thread,1,0⟩,.group .copy⟩⟩,
    ⟨.asynchronous thread 1 0 0,.memory
      ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (sourceAccess bytes),none⟩⟩,
    ⟨.asynchronous thread 1 0 1,.memory
      ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (copyAccess bytes)⟩⟩,
    ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
    ⟨.program ⟨thread,3,0,0⟩,.asyncWait ⟨.copy,0,.full⟩⟩,
    loadEvent value,storeEvent value,⟨.program ⟨thread,6,0,0⟩,.threadExit⟩,
    ⟨.boundary geometry.launch,.boundary .kernelEnd⟩] := rfl

theorem prefix_length (bytes : Fin 8 → SymbolicByte) (value : BitVec 64) :
    (prefixEvents bytes value).length=11 := rfl

#print axioms complete_candidate_event_normal_form
#print axioms complete_observed_event_normal_form

namespace Graph
section Shape
variable (profile : MachineProfile) (e : ObservedExecution (CpAsyncSynchronizedExecution.kernel profile))
  (bytes : Fin 8 → SymbolicByte) (value : BitVec 64)
  (hshape : e.events=prefixEvents bytes value++
    e.domain.sites.map (fun site => observerEvent geometry.launch site (e.observed site.physical)))
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => e.toGraph rf co sc
include hshape

theorem prefix_event (id : Nat) (hi : id < 11) :
    (g).event? id=(prefixEvents bytes value)[id]? := by
  change e.events[id]?=_
  rw [hshape]
  exact List.getElem?_append_left hi

theorem event_partition (id : Nat) (event : Event SymbolicByte)
    (he : (g).event? id=some event) :
    (id < 11 ∧ (prefixEvents bytes value)[id]?=some event) ∨
      (11 ≤ id ∧ ∃ site ∈ e.domain.sites,
        event=observerEvent geometry.launch site (e.observed site.physical)) := by
  by_cases hi : id < 11
  · exact Or.inl ⟨hi,by rwa [prefix_event profile e bytes value hshape rf co sc id hi] at he⟩
  · change e.events[id]?=some event at he
    rw [hshape,List.getElem?_append_right (by exact Nat.le_of_not_gt hi)] at he
    obtain ⟨site,hs,hsite⟩ := List.mem_map.mp (List.mem_of_getElem? he)
    exact Or.inr ⟨by omega,site,hs,hsite.symm⟩

theorem actual_memory_operations (id : Nat)
    (operation : MemoryOperation SymbolicByte) (hm : (g).memory? id=some operation) :
    (id=3 ∧ operation=⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (sourceAccess bytes),none⟩) ∨
    (id=4 ∧ operation=⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (copyAccess bytes)⟩) ∨
    (id=7 ∧ operation=⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (loadedAccess value),none⟩) ∨
    (id=8 ∧ operation=⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (storedAccess value)⟩) ∨
    (∃ site ∈ e.domain.sites,
      (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical)) ∧
      operation=⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _ => e.observed site.physical⟩,none⟩) := by
  obtain ⟨event,he,hop⟩ : ∃ event,(g).event? id=some event ∧ event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  rcases event_partition profile e bytes value hshape rf co sc id event he with ⟨hi,hprefix⟩ | ⟨_,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [prefix_inventory,List.getElem?_cons_zero,List.getElem?_cons_succ] at hprefix
    all_goals cases hprefix
    all_goals simp only [Event.memory?,loadEvent,storeEvent] at hop
    all_goals cases hop
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  · cases hop
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨site,hs,he,rfl⟩)))

theorem actual_write_cases (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (g).toByteGraph.writes id byte written) :
    (id=4 ∧ (copyAccess bytes).atPhysical memory.layout byte written) ∨
    (id=8 ∧ (storedAccess value).atPhysical memory.layout byte written) := by
  obtain ⟨operation,hm,access,hwrite,hphysical⟩ := hw
  change (g).memory? id=some operation at hm
  rcases actual_memory_operations profile e bytes value hshape rf co sc id operation hm with ⟨_,rfl⟩ | ⟨hid,rfl⟩ |
      ⟨_,rfl⟩ | ⟨hid,rfl⟩ | ⟨site,hs,he,rfl⟩
  · cases hwrite
  · cases hwrite
    exact Or.inl ⟨hid,hphysical⟩
  · cases hwrite
  · cases hwrite
    exact Or.inr ⟨hid,hphysical⟩
  · cases hwrite

theorem actual_read_cases (id : Nat) (byte : PhysicalByte) (readValue : SymbolicByte)
    (hr : (g).toByteGraph.reads id byte readValue) :
    (id=3 ∧ (sourceAccess bytes).atPhysical memory.layout byte readValue) ∨
    (id=7 ∧ (loadedAccess value).atPhysical memory.layout byte readValue) ∨
    (∃ site ∈ e.domain.sites,
      (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical)) ∧
      (MemoryAccess.mk (singletonFootprint site.address) (fun _ => e.observed site.physical)).atPhysical
        memory.layout byte readValue) := by
  obtain ⟨operation,hm,access,hread,hphysical⟩ := hr
  change (g).memory? id=some operation at hm
  rcases actual_memory_operations profile e bytes value hshape rf co sc id operation hm with ⟨hid,rfl⟩ | ⟨_,rfl⟩ |
      ⟨hid,rfl⟩ | ⟨_,rfl⟩ | ⟨site,hs,he,rfl⟩
  · cases hread
    exact Or.inl ⟨hid,hphysical⟩
  · cases hread
  · cases hread
    exact Or.inr (Or.inl ⟨hid,hphysical⟩)
  · cases hread
  · cases hread
    exact Or.inr (Or.inr ⟨site,hs,he,hphysical⟩)



omit hshape in
theorem source_physical_index (byte : PhysicalByte) (readValue : SymbolicByte)
    (h : (sourceAccess bytes).atPhysical memory.layout byte readValue) :
    ∃ i : Fin 8,byte=⟨0,i.val⟩ ∧ readValue=bytes i := by
  obtain ⟨i,hl,hv⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  change memory.layout (CpAsyncWeakExecution.sourceAccess.footprint.byteAt i)=some byte at hl
  rw [source_byte_resolves i] at hl
  exact ⟨i,(Option.some.inj hl).symm,hv.symm⟩

omit hshape in
theorem copy_physical_index (byte : PhysicalByte) (written : SymbolicByte)
    (h : (copyAccess bytes).atPhysical memory.layout byte written) :
    ∃ i : Fin 8,byte=⟨1,i.val⟩ ∧ written=bytes i := by
  obtain ⟨i,hl,hv⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  change memory.layout (CpAsyncWeakExecution.copyAccess.footprint.byteAt i)=some byte at hl
  rw [shared_byte_resolves i] at hl
  exact ⟨i,(Option.some.inj hl).symm,hv.symm⟩

omit hshape in
theorem load_physical_index (byte : PhysicalByte) (readValue : SymbolicByte)
    (h : (loadedAccess value).atPhysical memory.layout byte readValue) :
    ∃ i : Fin 8,byte=⟨1,i.val⟩ ∧ readValue=integerBytes 8 value i := by
  obtain ⟨i,hl,hv⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  change memory.layout (CpAsyncWeakExecution.copyAccess.footprint.byteAt i)=some byte at hl
  rw [shared_byte_resolves i] at hl
  exact ⟨i,(Option.some.inj hl).symm,hv.symm⟩

omit hshape in
theorem store_physical_index (byte : PhysicalByte) (written : SymbolicByte)
    (h : (storedAccess value).atPhysical memory.layout byte written) :
    ∃ i : Fin 8,byte=⟨2,i.val⟩ ∧ written=integerBytes 8 value i := by
  obtain ⟨i,hl,hv⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  change memory.layout (CpAsyncWeakExecution.storeAccess.footprint.byteAt i)=some byte at hl
  rw [output_byte_resolves i] at hl
  exact ⟨i,(Option.some.inj hl).symm,hv.symm⟩

theorem actual_write_location (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (h : (g).toByteGraph.writes id byte written) :
    (id=4 ∧ ∃ i : Fin 8,byte=⟨1,i.val⟩ ∧ written=bytes i) ∨
    (id=8 ∧ ∃ i : Fin 8,byte=⟨2,i.val⟩ ∧ written=integerBytes 8 value i) := by
  rcases actual_write_cases profile e bytes value hshape rf co sc id byte written h with ⟨hid,hp⟩ | ⟨hid,hp⟩
  · exact Or.inl ⟨hid,copy_physical_index bytes byte written hp⟩
  · exact Or.inr ⟨hid,store_physical_index value byte written hp⟩

theorem no_source_write (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hb : byte.allocation=0) : ¬ (g).toByteGraph.writes id byte written := by
  intro hw
  rcases actual_write_location profile e bytes value hshape rf co sc id byte written hw with
    ⟨_,i,hbyte,_⟩ | ⟨_,i,hbyte,_⟩
  all_goals have ha:=congrArg PhysicalByte.allocation hbyte
  all_goals simp only at ha
  all_goals omega

theorem source_untainted (barriers : BarrierMatching) (matching : MBarrierMatching)
    (id : Nat) (byte : PhysicalByte) (hb : byte.allocation=0) :
    ¬ (g).toByteGraph.tainted (g).po ((g).wgmmaAwareCause barriers matching) id byte := by
  rintro (⟨write,written,hw,_⟩ | ⟨first,last,a,b,hw,_⟩)
  · exact no_source_write profile e bytes value hshape rf co sc write byte written hb hw
  · exact no_source_write profile e bytes value hshape rf co sc first byte a hb hw

theorem actual_source_byte (i : Fin 8) :
    (g).toByteGraph.reads 3 ⟨0,i.val⟩ (bytes i) := by
  refine ⟨⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (sourceAccess bytes),none⟩,?_,
    sourceAccess bytes,rfl,(sourceAccess bytes).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (sourceAccess bytes) i,source_byte_resolves i⟩
  change ((g).event? 3).bind Event.memory?=_
  rw [prefix_event profile e bytes value hshape rf co sc 3 (by decide)]
  rfl

theorem source_bytes_from_enabled_memory (barriers : BarrierMatching) (matching : MBarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers matching)) :
    bytes=inputBytes := by
  funext i
  have hv := ByteGraph.observer_value_of_no_write (g).toByteGraph (g).po
    ((g).wgmmaAwareCause barriers matching) laws.sources laws.values
    3 ⟨0,i.val⟩ (bytes i) (actual_source_byte profile e bytes value hshape rf co sc i)
    (source_untainted profile e bytes value hshape rf co sc barriers matching 3 ⟨0,i.val⟩ rfl)
    (fun id written => no_source_write profile e bytes value hshape rf co sc id ⟨0,i.val⟩ written rfl)
  change bytes i=initialBytes ⟨0,i.val⟩ at hv
  simpa [initialBytes,i.isLt,inputBytes] using hv

#print axioms source_bytes_from_enabled_memory


omit hshape in
theorem observer_allocation (site : GlobalObservationSite) (hs : site ∈ e.domain.sites) :
    site.physical.allocation=0 ∨ site.physical.allocation=2 := by
  obtain ⟨device,hglobal⟩ := e.domain.global site hs
  have hr : memory.layout site.address=some site.physical := e.domain.resolved site hs
  cases site with
  | mk address physical =>
    cases address with
    | mk space offset =>
      dsimp only at hglobal hr ⊢
      subst space
      by_cases hd : device=0
      · subst device
        by_cases ho : offset.toNat<8
        · have he : physical=⟨2,offset.toNat⟩ := by simpa [memory,ho] using hr.symm
          subst physical
          exact Or.inr rfl
        · by_cases hi : 16 ≤ offset.toNat ∧ offset.toNat<24
          · have he : physical=⟨0,offset.toNat-16⟩ := by simpa [memory,ho,hi] using hr.symm
            subst physical
            exact Or.inl rfl
          · simp [memory,ho,hi] at hr
      · simp [memory,hd] at hr

theorem store_memory :
    (g).memory? 8=some
      ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (storedAccess value)⟩ := by
  unfold ExecutionGraph.memory?
  rw [prefix_event profile e bytes value hshape rf co sc 8 (by decide)]
  rfl

theorem exit_event :
    (g).event? 9=some ⟨.program ⟨thread,6,0,0⟩,.threadExit⟩ := by
  rw [prefix_event profile e bytes value hshape rf co sc 9 (by decide)]
  rfl

theorem end_event :
    (g).event? 10=some ⟨.boundary geometry.launch,.boundary .kernelEnd⟩ := by
  rw [prefix_event profile e bytes value hshape rf co sc 10 (by decide)]
  rfl

theorem store_to_observer (barriers : BarrierMatching) (matching : MBarrierMatching)
    (id : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical)))
    (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (storedAccess value).atPhysical memory.layout byte written) (hsite : byte=site.physical) :
    (g).wgmmaAwareCause barriers matching byte 8 id := by
  obtain ⟨address,hv,hl⟩ := hw
  have hc : (storedAccess value).footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hm := store_memory profile e bytes value hshape rf co sc
  have hr : (g).memory? id=some
      ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _ => e.observed site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  have hsiteLayout : memory.layout site.address=some byte := by
    rw [hsite]
    exact e.domain.resolved site hs
  have hcontains : (singletonFootprint site.address).contains site.address := by
    simp [Footprint.contains,singletonFootprint]
  have hstoreAddress : (g).accessesAddress 8 address byte :=
    ⟨hl,_,storedAccess value,hm,Or.inr rfl,hc⟩
  have hreadAddress : (g).accessesAddress id site.address byte :=
    ⟨hsiteLayout,_,⟨singletonFootprint site.address,fun _ => e.observed site.physical⟩,
      hr,Or.inl rfl,hcontains⟩
  have hpo : (g).po 8 9 := by
    refine ⟨⟨thread,5,0,0⟩,⟨thread,6,0,0⟩,?_,?_,rfl,by decide⟩
    · unfold ExecutionGraph.programPoint
      rw [prefix_event profile e bytes value hshape rf co sc 8 (by decide)]
      rfl
    · simp [ExecutionGraph.programPoint,exit_event profile e bytes value hshape rf co sc,Event.programPoint,EventOrigin.programPoint]
  have hfinish : (g).completionSW 9 10 :=
    Or.inl ⟨_,_,⟨thread,6,0,0⟩,geometry.launch,exit_event profile e bytes value hshape rf co sc,end_event profile e bytes value hshape rf co sc,rfl,rfl,rfl,rfl,rfl⟩
  have hobserve : (g).completionSW 10 id :=
    Or.inr (Or.inl ⟨_,_,geometry.launch,site.address,end_event profile e bytes value hshape rf co sc,he,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  have hord := (g).completion_cause_from_exit barriers byte 8 9 10 id address site.address .generic .generic
    hstoreAddress hreadAddress ⟨_,hm,rfl⟩ ⟨_,hr,rfl⟩ (by decide) hpo hfinish hobserve
  exact (g).copy_aware_cause_subset_wgmma_cause barriers matching byte
    ((g).ordinary_cause_subset_copy_aware_cause barriers matching byte hord)

theorem observer_not_racing (barriers : BarrierMatching) (matching : MBarrierMatching)
    (id : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical))) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po
        ((g).wgmmaAwareCause barriers matching) id other ∧
      ¬(g).toByteGraph.dataRace (g).po
        ((g).wgmmaAwareCause barriers matching) other id := by
  have hm : (g).memory? id=some
      ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _ => e.observed site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  apply ByteGraph.readonly_no_race_of_incoming_causes
  · intro byte written hw
    obtain ⟨operation,hop,access,hwrite,_⟩ := hw
    have heq := Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hwrite
  · intro byte readValue hr write written hw
    obtain ⟨operation,hop,access,hread,hphysical⟩ := hr
    have heq := Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hread
    have hphysical := observer_access_physical_unique memory.layout site (e.observed site.physical) byte readValue (e.domain.resolved site hs) hphysical
    rcases actual_write_cases profile e bytes value hshape rf co sc write byte written hw with ⟨rfl,hcopy⟩ | ⟨rfl,hstore⟩
    · obtain ⟨i,hi,_⟩ := copy_physical_index bytes byte written hcopy
      have ha := congrArg PhysicalByte.allocation hi
      have hb := congrArg PhysicalByte.allocation hphysical.1
      change byte.allocation=1 at ha
      change byte.allocation=site.physical.allocation at hb
      have hg := observer_allocation profile e site hs
      omega
    · exact store_to_observer profile e bytes value hshape rf co sc barriers matching id site hs he byte written hstore hphysical.1

theorem words_or_observers (id : Nat) (operation : MemoryOperation SymbolicByte)
    (hm : (g).memory? id=some operation) :
    WordOperation operation ∨
      (∃ site ∈ e.domain.sites,(g).event? id=some
        (observerEvent geometry.launch site (e.observed site.physical))) := by
  rcases actual_memory_operations profile e bytes value hshape rf co sc id operation hm with ⟨_,rfl⟩ | ⟨_,rfl⟩ |
      ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨site,hs,he,rfl⟩
  · exact Or.inl (word_load (sourceAccess bytes) rfl (by change 16%8=0;decide))
  · exact Or.inl (word_store (copyAccess bytes) rfl rfl)
  · exact Or.inl (word_load (loadedAccess value) rfl rfl)
  · exact Or.inl (word_store (storedAccess value) rfl rfl)
  · exact Or.inr ⟨site,hs,he⟩

theorem no_mixed_size_race (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (g).toByteGraph.noMixedSizeRace (g).po
      ((g).wgmmaAwareCause barriers matching) := by
  intro x y hrace
  have hcopy := hrace
  obtain ⟨byte,hconflict,_,_,_⟩ := hcopy
  obtain ⟨mx,ny,ax,ay,hm,hn,_,_,_⟩ := hconflict.2.1
  rcases words_or_observers profile e bytes value hshape rf co sc x mx hm with hx | ⟨site,hs,he⟩
  · rcases words_or_observers profile e bytes value hshape rf co sc y ny hn with hy | ⟨site,hs,he⟩
    · exact ByteGraph.uniformSize_of_aligned_overlap (g).toByteGraph x y mx ny 8
        hm hn hx.1 hy.1 hx.2 hy.2 hconflict.2.1
    · exact False.elim ((observer_not_racing profile e bytes value hshape rf co sc barriers matching y site hs he x).2 hrace)
  · exact False.elim ((observer_not_racing profile e bytes value hshape rf co sc barriers matching x site hs he y).1 hrace)


theorem prefix_program_point (id : Nat) (hi : id < 11) :
    (g).programPoint id=((prefixEvents bytes value)[id]?).bind Event.programPoint := by
  unfold ExecutionGraph.programPoint
  rw [prefix_event profile e bytes value hshape rf co sc id hi]

theorem po_of_prefix (x y : Nat) (px py : ProgramPoint)
    (hx : x < 11) (hy : y < 11)
    (hpx : ((prefixEvents bytes value)[x]?).bind Event.programPoint=some px)
    (hpy : ((prefixEvents bytes value)[y]?).bind Event.programPoint=some py)
    (ht : px.thread=py.thread)
    (hb : px.instruction < py.instruction ∨ px.instruction=py.instruction ∧ px.phase < py.phase) : (g).po x y :=
  ⟨px,py,(prefix_program_point profile e bytes value hshape rf co sc x hx).trans hpx,
    (prefix_program_point profile e bytes value hshape rf co sc y hy).trans hpy,ht,hb⟩

theorem issue_present :
    (g).asyncIssue? 2=some (⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩) := by
  unfold ExecutionGraph.asyncIssue?
  rw [prefix_event profile e bytes value hshape rf co sc 2 (by decide)]
  rfl
theorem wait_present :
    (g).asyncWait? 6=some (⟨thread,3,0,0⟩,⟨.copy,0,.full⟩) := by
  unfold ExecutionGraph.asyncWait?
  rw [prefix_event profile e bytes value hshape rf co sc 6 (by decide)]
  rfl
theorem copy_memory :
    (g).memory? 4=some
      ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (copyAccess bytes)⟩ := by
  unfold ExecutionGraph.memory?
  rw [prefix_event profile e bytes value hshape rf co sc 4 (by decide)]
  rfl
theorem load_memory :
    (g).memory? 7=some
      ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (loadedAccess value),none⟩ := by
  unfold ExecutionGraph.memory?
  rw [prefix_event profile e bytes value hshape rf co sc 7 (by decide)]
  rfl
theorem commit_present : (g).isCommit 5 .copy :=
  ⟨_,⟨thread,2,0,0⟩,prefix_event profile e bytes value hshape rf co sc 5 (by decide),rfl,rfl⟩
theorem commit_before_wait : (g).po 5 6 :=
  po_of_prefix profile e bytes value hshape rf co sc 5 6 ⟨thread,2,0,0⟩ ⟨thread,3,0,0⟩ (by decide) (by decide) rfl rfl rfl (by decide)

theorem write_effect : (g).asyncEffectOf 2 4 := by
  refine ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩,
    ⟨.asynchronous thread 1 0 1,.memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (copyAccess bytes)⟩⟩,?_,?_,rfl⟩
  · unfold ExecutionGraph.asyncIssue?
    rw [prefix_event profile e bytes value hshape rf co sc 2 (by decide)]
    rfl
  · rw [prefix_event profile e bytes value hshape rf co sc 4 (by decide)]
    rfl

theorem only_commit (id : Nat)
    (h : (g).isCommit id .copy) : id=5 := by
  obtain ⟨event,point,he,ho,hk⟩ := h
  rcases event_partition profile e bytes value hshape rf co sc id event he with ⟨hi,hp⟩ | ⟨_,site,_,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [prefix_inventory,List.getElem?_cons_zero,List.getElem?_cons_succ] at hp
    all_goals cases hp
    all_goals first | rfl | cases hk
  · cases hk

theorem copy_first_commit : (g).firstCommit .copy 2 5 := by
  refine ⟨commit_present profile e bytes value hshape rf co sc,
    po_of_prefix profile e bytes value hshape rf co sc 2 5 ⟨thread,1,0,0⟩ ⟨thread,2,0,0⟩ (by decide) (by decide) rfl rfl rfl (by decide),?_⟩
  rintro ⟨middle,hcommit,_,hafter⟩
  have hm := only_commit profile e bytes value hshape rf co sc middle hcommit
  subst middle
  exact (g).po_irreflexive 5 hafter

theorem commit_ranks :
    (g).commitsBefore .copy 5=0 ∧
    (g).commitsBefore .copy 6=1 := by
  classical
  have hlen : 6 ≤ (g).events.length := by
    change 6 ≤ e.events.length
    rw [hshape,List.length_append,prefix_length]
    omega
  have hfilter : ∀ k : Nat,((List.range (6+k)).filter (fun id => decide (id=5))).length=1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 6+(k+1)=(6+k)+1 by omega,List.range_succ,List.filter_append]
      have hn : ¬6+k=5 := by omega
      simp [hn,ih]
  have hzero : ∀ id,decide ((g).isCommit id .copy ∧ (g).po id 5)=false := by
    intro id
    apply decide_eq_false
    rintro ⟨hc,hpo⟩
    have he := only_commit profile e bytes value hshape rf co sc id hc
    subst id
    exact (g).po_irreflexive 5 hpo
  have hone : ∀ id,decide ((g).isCommit id .copy ∧ (g).po id 6)=decide (id=5) := by
    intro id
    congr 1
    apply propext
    constructor
    · intro h
      exact only_commit profile e bytes value hshape rf co sc id h.1
    · rintro rfl
      exact ⟨commit_present profile e bytes value hshape rf co sc,commit_before_wait profile e bytes value hshape rf co sc⟩
  constructor
  · simp only [ExecutionGraph.commitsBefore,hzero,List.filter_false,List.length_nil]
  · simp only [ExecutionGraph.commitsBefore,hone]
    have hn : (g).events.length=6+((g).events.length-6) := by omega
    rw [hn]
    exact hfilter _

theorem wait_requires_copy : (g).requiredGroup 2 6 := by
  refine ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩,
    ⟨thread,3,0,0⟩,⟨.copy,0,.full⟩,5,issue_present profile e bytes value hshape rf co sc,wait_present profile e bytes value hshape rf co sc,rfl,
    copy_first_commit profile e bytes value hshape rf co sc,commit_before_wait profile e bytes value hshape rf co sc,?_⟩
  rw [(commit_ranks profile e bytes value hshape rf co sc).1,(commit_ranks profile e bytes value hshape rf co sc).2]
  decide

theorem copy_completed : (g).copyGroupCompletionOrder 4 6 :=
  ⟨⟨2,⟨thread,3,0,0⟩,⟨.copy,0,.full⟩,
    ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (copyAccess bytes)⟩,
    wait_requires_copy profile e bytes value hshape rf co sc,write_effect profile e bytes value hshape rf co sc,wait_present profile e bytes value hshape rf co sc,copy_memory profile e bytes value hshape rf co sc,Or.inl rfl⟩,
    ⟨thread,3,0,0⟩,⟨.copy,0,.full⟩,wait_present profile e bytes value hshape rf co sc,rfl⟩

theorem completed_copy_to_load (barriers : BarrierMatching)
    (matching : MBarrierMatching) (i : Fin 8) :
    (g).wgmmaAwareCause barriers matching ⟨1,i.val⟩ 4 7 := by
  have hm : (g).memory? 4=some
      ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (copyAccess bytes)⟩ := copy_memory profile e bytes value hshape rf co sc
  have hn : (g).memory? 7=some
      ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (loadedAccess value),none⟩ := load_memory profile e bytes value hshape rf co sc
  have hw : (g).accessesAddress 4 ((copyAccess bytes).footprint.byteAt i) ⟨1,i.val⟩ :=
    ⟨shared_byte_resolves i,_,copyAccess bytes,hm,Or.inr rfl,(copyAccess bytes).footprint.at_mem i⟩
  have hr : (g).accessesAddress 7 ((copyAccess bytes).footprint.byteAt i) ⟨1,i.val⟩ :=
    ⟨shared_byte_resolves i,_,loadedAccess value,hn,Or.inl rfl,(copyAccess bytes).footprint.at_mem i⟩
  have hc := (g).copy_cause_after_group_wait barriers ⟨1,i.val⟩ 4 6 7
    ((copyAccess bytes).footprint.byteAt i) hw hr ⟨_,hm,rfl⟩ ⟨_,hn,rfl⟩
    (copy_completed profile e bytes value hshape rf co sc) (po_of_prefix profile e bytes value hshape rf co sc 6 7 ⟨thread,3,0,0⟩ ⟨thread,4,0,0⟩
      (by decide) (by decide) rfl rfl rfl (by decide))
  exact (g).copy_aware_cause_subset_wgmma_cause barriers matching _
    ((g).copy_cause_subset_copy_aware_cause barriers matching _ hc)


theorem writes_unique_per_byte (x y : Nat) (byte : PhysicalByte) (a b : SymbolicByte)
    (hx : (g).toByteGraph.writes x byte a)
    (hy : (g).toByteGraph.writes y byte b) : x=y := by
  rcases actual_write_location profile e bytes value hshape rf co sc x byte a hx with ⟨rfl,i,hi,_⟩ | ⟨rfl,i,hi,_⟩
  all_goals
    rcases actual_write_location profile e bytes value hshape rf co sc y byte b hy with ⟨rfl,j,hj,_⟩ | ⟨rfl,j,hj,_⟩
    all_goals first | rfl | (have h:=congrArg PhysicalByte.allocation (hi.symm.trans hj); cases h)





theorem actual_store_byte (i : Fin 8) :
    (g).toByteGraph.writes 8 ⟨2,i.val⟩ (integerBytes 8 value i) := by
  refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (storedAccess value)⟩,?_,
    storedAccess value,rfl,(storedAccess value).footprint.byteAt i,MemoryAccess.atAddress_byteAt (storedAccess value) i,output_byte_resolves i⟩
  change ((g).event? 8).bind Event.memory?=_
  rw [prefix_event profile e bytes value hshape rf co sc 8 (by decide)]
  rfl

theorem actual_copy_byte (i : Fin 8) :
    (g).toByteGraph.writes 4 ⟨1,i.val⟩ (bytes i) := by
  refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (copyAccess bytes)⟩,?_,
    copyAccess bytes,rfl,(copyAccess bytes).footprint.byteAt i,MemoryAccess.atAddress_byteAt (copyAccess bytes) i,shared_byte_resolves i⟩
  change ((g).event? 4).bind Event.memory?=_
  rw [prefix_event profile e bytes value hshape rf co sc 4 (by decide)]
  rfl

theorem actual_load_byte (i : Fin 8) :
    (g).toByteGraph.reads 7 ⟨1,i.val⟩ (integerBytes 8 value i) := by
  refine ⟨⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (loadedAccess value),none⟩,?_,
    loadedAccess value,rfl,(loadedAccess value).footprint.byteAt i,MemoryAccess.atAddress_byteAt (loadedAccess value) i,shared_byte_resolves i⟩
  change ((g).event? 7).bind Event.memory?=_
  rw [prefix_event profile e bytes value hshape rf co sc 7 (by decide)]
  rfl



theorem load_not_racing (barriers : BarrierMatching) (matching : MBarrierMatching) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers matching) 7 other ∧
      ¬(g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers matching) other 7 := by
  have hm := load_memory profile e bytes value hshape rf co sc
  apply ByteGraph.readonly_no_race_of_incoming_causes
  · intro byte written hw
    obtain ⟨operation,hop,access,hw,_⟩ := hw
    have heq := Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hw
  · intro byte readValue hr write written hw
    obtain ⟨operation,hop,access,hr,hphysical⟩ := hr
    have heq := Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hr
    obtain ⟨i,hbyte,_⟩ := load_physical_index value byte readValue hphysical
    rcases actual_write_location profile e bytes value hshape rf co sc write byte written hw with
      ⟨rfl,j,hshared,_⟩ | ⟨rfl,j,hglobal,_⟩
    · rw [hbyte]
      exact completed_copy_to_load profile e bytes value hshape rf co sc barriers matching i
    · have ha := congrArg PhysicalByte.allocation (hbyte.symm.trans hglobal)
      cases ha

theorem no_write_write_race (barriers : BarrierMatching) (matching : MBarrierMatching)
    (x y : Nat) (byte : PhysicalByte) (a b : SymbolicByte)
    (hx : (g).toByteGraph.writes x byte a) (hy : (g).toByteGraph.writes y byte b) :
    ¬ (g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers matching) x y := by
  have heq := writes_unique_per_byte profile e bytes value hshape rf co sc x y byte a b hx hy
  subst y
  rintro ⟨other,hconflict,_⟩
  exact hconflict.1 rfl

theorem load_untainted (barriers : BarrierMatching) (matching : MBarrierMatching) (i : Fin 8) :
    ¬ (g).toByteGraph.tainted (g).po ((g).wgmmaAwareCause barriers matching) 7 ⟨1,i.val⟩ := by
  rintro (⟨write,written,hw,hr,_⟩ | ⟨first,last,a,b,hw,hz,hr,_⟩)
  · exact (load_not_racing profile e bytes value hshape rf co sc barriers matching write).1 hr
  · exact no_write_write_race profile e bytes value hshape rf co sc barriers matching
      first last ⟨1,i.val⟩ a b hw hz hr

theorem copy_write_value_unique (i : Fin 8) (written : SymbolicByte)
    (hw : (g).toByteGraph.writes 4 ⟨1,i.val⟩ written) : written=bytes i := by
  rcases actual_write_location profile e bytes value hshape rf co sc 4 ⟨1,i.val⟩ written hw with
    ⟨_,j,hbyte,hvalue⟩ | ⟨heq,_⟩
  · have hij : i=j := Fin.ext (congrArg PhysicalByte.offset hbyte)
    subst j
    exact hvalue
  · cases heq

theorem copy_latest (laws : (g).toByteGraph.CoherenceStructure) (i : Fin 8)
    (source : WriteSource) (hs : (g).toByteGraph.sourceExists ⟨1,i.val⟩ source) :
    source=.event 4 ∨ (g).co ⟨1,i.val⟩ source (.event 4) := by
  cases source with
  | initial =>
    exact Or.inr (laws.2.2.2 ⟨1,i.val⟩ 4 (bytes i)
      (actual_copy_byte profile e bytes value hshape rf co sc i))
  | event write =>
    obtain ⟨written,hw⟩ := hs
    have hid := writes_unique_per_byte profile e bytes value hshape rf co sc write 4 ⟨1,i.val⟩ written
      (bytes i) hw (actual_copy_byte profile e bytes value hshape rf co sc i)
    exact Or.inl (congrArg WriteSource.event hid)

theorem loaded_bytes_from_enabled_memory (barriers : BarrierMatching) (matching : MBarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers matching))
    (i : Fin 8) : integerBytes 8 value i=bytes i :=
  ByteGraph.observer_value_of_latest (g).toByteGraph (g).po
    ((g).wgmmaAwareCause barriers matching) laws.sources laws.values laws.writeBeforeRead
    7 4 ⟨1,i.val⟩ (integerBytes 8 value i) (bytes i)
    (actual_load_byte profile e bytes value hshape rf co sc i)
    (load_untainted profile e bytes value hshape rf co sc barriers matching i)
    (actual_copy_byte profile e bytes value hshape rf co sc i)
    (copy_write_value_unique profile e bytes value hshape rf co sc i)
    (completed_copy_to_load profile e bytes value hshape rf co sc barriers matching i)
    (copy_latest profile e bytes value hshape rf co sc laws.coherenceStructure i)

theorem load_value_from_memory (barriers : BarrierMatching) (matching : MBarrierMatching)
    (laws : (g).toByteGraph.MemoryAxioms (g).po ((g).wgmmaAwareCause barriers matching)) :
    value=0 := by
  have enabled := laws (no_mixed_size_race profile e bytes value hshape rf co sc barriers matching)
  have hsource := source_bytes_from_enabled_memory profile e bytes value hshape rf co sc barriers matching enabled
  apply integerBytes_injective 8 value 0
  intro i
  exact (loaded_bytes_from_enabled_memory profile e bytes value hshape rf co sc barriers matching enabled i).trans
    (congrFun hsource i)

#print axioms no_mixed_size_race
#print axioms completed_copy_to_load
#print axioms load_value_from_memory


theorem actual_observer_read (site : GlobalObservationSite) (hs : site ∈ e.domain.sites) :
    ∃ id,(g).event? id=some (observerEvent geometry.launch site (e.observed site.physical)) ∧
      (g).toByteGraph.reads id site.physical (e.observed site.physical) := by
  have hm : observerEvent geometry.launch site (e.observed site.physical) ∈ e.events := by
    rw [hshape]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨site,hs,rfl⟩)
  obtain ⟨id,hid⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨operation,access,hop,hr,hphysical⟩ := e.observer_reads_site site hs
  refine ⟨id,hid,operation,?_,access,hr,hphysical⟩
  change e.events[id]?.bind Event.memory?=some operation
  rw [hid]
  exact hop

theorem observer_untainted (barriers : BarrierMatching) (matching : MBarrierMatching)
    (id : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical)))
    (byte : PhysicalByte) :
    ¬ (g).toByteGraph.tainted (g).po ((g).wgmmaAwareCause barriers matching) id byte := by
  rintro (⟨write,written,hw,hr,_⟩ | ⟨first,last,a,b,hw,hz,hr,_⟩)
  · exact (observer_not_racing profile e bytes value hshape rf co sc barriers matching id site hs he write).1 hr
  · exact no_write_write_race profile e bytes value hshape rf co sc barriers matching first last byte a b hw hz hr

theorem store_write_value_unique (i : Fin 8) (written : SymbolicByte)
    (hw : (g).toByteGraph.writes 8 ⟨2,i.val⟩ written) : written=integerBytes 8 value i := by
  rcases actual_write_location profile e bytes value hshape rf co sc 8 ⟨2,i.val⟩ written hw with
    ⟨heq,_⟩ | ⟨_,j,hbyte,hvalue⟩
  · cases heq
  · have hij : i=j := Fin.ext (congrArg PhysicalByte.offset hbyte)
    subst j
    exact hvalue

theorem store_latest (laws : (g).toByteGraph.CoherenceStructure) (i : Fin 8)
    (source : WriteSource) (hs : (g).toByteGraph.sourceExists ⟨2,i.val⟩ source) :
    source=.event 8 ∨ (g).co ⟨2,i.val⟩ source (.event 8) := by
  cases source with
  | initial =>
    exact Or.inr (laws.2.2.2 ⟨2,i.val⟩ 8 (integerBytes 8 value i)
      (actual_store_byte profile e bytes value hshape rf co sc i))
  | event write =>
    obtain ⟨written,hw⟩ := hs
    have hid := writes_unique_per_byte profile e bytes value hshape rf co sc write 8 ⟨2,i.val⟩ written
      (integerBytes 8 value i) hw (actual_store_byte profile e bytes value hshape rf co sc i)
    exact Or.inl (congrArg WriteSource.event hid)

theorem output_matches_actual_store (barriers : BarrierMatching) (matching : MBarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers matching))
    (i : Fin 8) : e.observe ⟨2,i.val⟩=integerBytes 8 value i := by
  have hc := e.domain.covers 0 (BitVec.ofNat 64 i.val) ⟨2,i.val⟩ (output_site_resolves i)
  obtain ⟨site,hs,hphysical⟩ := List.mem_map.mp hc
  obtain ⟨id,he,hr⟩ := actual_observer_read profile e bytes value hshape rf co sc site hs
  have hread : (g).toByteGraph.reads id ⟨2,i.val⟩ (e.observed ⟨2,i.val⟩) := by
    simpa only [hphysical] using hr
  have hw := actual_store_byte profile e bytes value hshape rf co sc i
  have haccess : (storedAccess value).atPhysical memory.layout ⟨2,i.val⟩ (integerBytes 8 value i) :=
    ⟨(storedAccess value).footprint.byteAt i,MemoryAccess.atAddress_byteAt (storedAccess value) i,
      output_byte_resolves i⟩
  have hv := ByteGraph.observer_value_of_latest (g).toByteGraph (g).po
    ((g).wgmmaAwareCause barriers matching) laws.sources laws.values laws.writeBeforeRead
    id 8 ⟨2,i.val⟩ (e.observed ⟨2,i.val⟩) (integerBytes 8 value i) hread
    (observer_untainted profile e bytes value hshape rf co sc barriers matching id site hs he _)
    hw (store_write_value_unique profile e bytes value hshape rf co sc i)
    (store_to_observer profile e bytes value hshape rf co sc barriers matching id site hs he _ _ haccess hphysical.symm)
    (store_latest profile e bytes value hshape rf co sc laws.coherenceStructure i)
  rw [e.observe_allocated 0 (BitVec.ofNat 64 i.val) ⟨2,i.val⟩ (output_site_resolves i)]
  exact hv

theorem input_observer_frame (barriers : BarrierMatching) (matching : MBarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers matching))
    (i : Fin 8) : e.observe ⟨0,i.val⟩=initialBytes ⟨0,i.val⟩ := by
  have hc := e.domain.covers 0 (BitVec.ofNat 64 (16+i.val)) ⟨0,i.val⟩ (input_site_resolves i)
  obtain ⟨site,hs,hphysical⟩ := List.mem_map.mp hc
  obtain ⟨id,he,hr⟩ := actual_observer_read profile e bytes value hshape rf co sc site hs
  have hread : (g).toByteGraph.reads id ⟨0,i.val⟩ (e.observed ⟨0,i.val⟩) := by
    simpa only [hphysical] using hr
  have hv := ByteGraph.observer_value_of_no_write (g).toByteGraph (g).po
    ((g).wgmmaAwareCause barriers matching) laws.sources laws.values
    id ⟨0,i.val⟩ (e.observed ⟨0,i.val⟩) hread
    (source_untainted profile e bytes value hshape rf co sc barriers matching id _ rfl)
    (fun write written => no_source_write profile e bytes value hshape rf co sc write _ written rfl)
  rw [e.observe_allocated 0 (BitVec.ofNat 64 (16+i.val)) ⟨0,i.val⟩ (input_site_resolves i)]
  exact hv

#print axioms output_matches_actual_store
#print axioms input_observer_frame

end Shape
end Graph


theorem complete_constraints_no_mixed (profile : MachineProfile)
    (e : ObservedExecution (CpAsyncSynchronizedExecution.kernel profile))
    (w : ConsistencyWitness) (complete : e.execution.Complete) :
    (w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e) := by
  obtain ⟨bytes,value,_,_,hshape⟩ := complete_observed_event_normal_form profile e complete
  exact Graph.no_mixed_size_race profile e bytes value hshape w.rf w.co w.sc w.barriers w.mbarriers

theorem complete_constraints_load_zero (profile : MachineProfile)
    (e : ObservedExecution (CpAsyncSynchronizedExecution.kernel profile))
    (w : ConsistencyWitness) (complete : e.execution.Complete) (constraints : CandidateConstraints e w) :
    e.execution.oracle coord 0=.bytes 8 inputBytes ∧ e.execution.oracle coord 1=.scalar (.bits 64 0) := by
  obtain ⟨bytes,value,hcopy,hload,hshape⟩ := complete_observed_event_normal_form profile e complete
  have laws := constraints.memory (complete_constraints_no_mixed profile e w complete)
  have hb := Graph.source_bytes_from_enabled_memory profile e bytes value hshape w.rf w.co w.sc
    w.barriers w.mbarriers laws
  have hv := Graph.load_value_from_memory profile e bytes value hshape w.rf w.co w.sc
    w.barriers w.mbarriers constraints.memory
  exact ⟨hb ▸ hcopy,hv ▸ hload⟩

theorem complete_constraints_observed_output_zero (profile : MachineProfile)
    (e : ObservedExecution (CpAsyncSynchronizedExecution.kernel profile))
    (w : ConsistencyWitness) (complete : e.execution.Complete) (constraints : CandidateConstraints e w)
    (i : Fin 8) : e.observe ⟨2,i.val⟩=inputBytes i := by
  obtain ⟨bytes,value,_,_,hshape⟩ := complete_observed_event_normal_form profile e complete
  have hv := Graph.load_value_from_memory profile e bytes value hshape w.rf w.co w.sc
    w.barriers w.mbarriers constraints.memory
  have laws := constraints.memory (complete_constraints_no_mixed profile e w complete)
  have hout := Graph.output_matches_actual_store profile e bytes value hshape w.rf w.co w.sc
    w.barriers w.mbarriers laws i
  simpa only [hv,inputBytes] using hout

theorem complete_component_observed_output_zero (profile : MachineProfile)
    (e : ObservedExecution (CpAsyncSynchronizedExecution.kernel profile))
    (complete : e.execution.Complete) (consistent : ComponentConsistent e) (i : Fin 8) :
    e.observe ⟨2,i.val⟩=inputBytes i := by
  obtain ⟨w,hw⟩ := consistent
  exact complete_constraints_observed_output_zero profile e w complete hw i

theorem complete_component_input_frame (profile : MachineProfile)
    (e : ObservedExecution (CpAsyncSynchronizedExecution.kernel profile))
    (complete : e.execution.Complete) (consistent : ComponentConsistent e) (i : Fin 8) :
    e.observe ⟨0,i.val⟩=initialBytes ⟨0,i.val⟩ := by
  obtain ⟨w,hw⟩ := consistent
  obtain ⟨bytes,value,_,_,hshape⟩ := complete_observed_event_normal_form profile e complete
  exact Graph.input_observer_frame profile e bytes value hshape w.rf w.co w.sc w.barriers w.mbarriers
    (hw.memory (complete_constraints_no_mixed profile e w complete)) i

#print axioms complete_constraints_load_zero
#print axioms complete_component_observed_output_zero
#print axioms complete_component_input_frame


/-- Universal correctness and a constructive joint witness refer to the
same decoded program and the same finite layout. The input is fixed to zero;
oracle results, finite run length and legal observation domain are arbitrary. -/
theorem component_correct_and_nonvacuous (profile : MachineProfile) :
    (∀ e : ObservedExecution (CpAsyncSynchronizedExecution.kernel profile),
      e.execution.Complete → ComponentConsistent e → ∀ i : Fin 8,
        e.observe ⟨2,i.val⟩=inputBytes i ∧ e.observe ⟨0,i.val⟩=initialBytes ⟨0,i.val⟩) ∧
    (∃ e : ObservedExecution (CpAsyncSynchronizedExecution.kernel profile),
      e.execution.Complete ∧ ComponentConsistent e ∧ ∀ i : Fin 8,e.observe ⟨2,i.val⟩=inputBytes i) := by
  constructor
  · intro e complete consistent i
    exact ⟨complete_component_observed_output_zero profile e complete consistent i,
      complete_component_input_frame profile e complete consistent i⟩
  · obtain ⟨e,w,complete,constraints,_,hout,_⟩ :=
      CpAsyncSynchronizedExecution.complete_joint_synchronized_output_exists profile
    exact ⟨e,complete,⟨w,constraints⟩,fun i => (hout i).2.2⟩

#print axioms component_correct_and_nonvacuous

end PTX.Tests.CpAsyncSynchronizedExecution.UnknownOracle
