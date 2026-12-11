import Common.Proof
import Tests.Execution.CpAsyncWeak
import Common.Proof.Execution.Collectives.CpAsyncVisibility

namespace PTX.Tests.CpAsyncWaitExecution
open PTX.Model
open PTX.Tests.CpAsyncWeakExecution

def program : List Instruction :=
  [⟨none,.cpAsync copySpec⟩,⟨none,.asyncCommit .copy⟩,
   ⟨none,.asyncWait ⟨.copy,0,.full⟩⟩,⟨none,.load loadSpec⟩,⟨none,.scalar .exit⟩]
def afterCommit : MachineState :=
  (afterCopy.emitKinds geometry coord [.asyncCommit .copy]).advance
def afterWait : MachineState :=
  (afterCommit.emitKinds geometry coord [.asyncWait ⟨.copy,0,.full⟩]).advance
def loadEvent : Event SymbolicByte :=
  ⟨.program ⟨thread,4,0,0⟩,.memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩⟩
def afterLoad : MachineState :=
  ({afterWait with query := 2,events := afterWait.events++[loadEvent]}.advance).write 0 (.bits 64 staleValue)
def afterExit : MachineState :=
  { afterLoad.advance with
    status := .exited
    events := afterLoad.events++[⟨.program ⟨thread,5,0,0⟩,.threadExit⟩]}

theorem actual_load : afterWait.evalLoad geometry coord memory oracle loadSpec=.ok afterLoad := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 staleValue)=some ⟨8,by decide,staleBytes⟩ := rfl
  have ha := load_access_valid
  dsimp [thread] at ha
  simp [MachineState.evalLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.inputNextQuery,AddressModel.entryParameterAddress,loadSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.readOracle,MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,
    he,IntegerWidth.bits,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,afterWait,afterCommit,afterCopy,state,MachineState.initial,MachineState.advance,
    MachineState.emitKinds,oracle,loadAccess,ha,afterLoad,loadEvent,MachineState.emitMemory,MachineState.write,
    Except.mapError,pure,bind,Except.bind,Except.pure]
  rfl

theorem run_copy (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 1=afterCopy := by
  change state.step geometry coord profile memory oracle ⟨none,.cpAsync copySpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_copy]
  rfl

theorem run_commit (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 2=afterCommit := by
  change MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 1)=_
  rw [run_copy]
  rfl

theorem run_wait (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 3=afterWait := by
  change MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 2)=_
  rw [run_commit]
  rfl

theorem run_load (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 4=afterLoad := by
  change MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 3)=_
  rw [run_wait]
  change afterWait.step geometry coord profile memory oracle ⟨none,.load loadSpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_load]
  rfl

theorem run_exit (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 5=afterExit := by
  change MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 4)=_
  rw [run_load]
  rfl

noncomputable def graph (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) : ExecutionGraph SymbolicByte :=
  ⟨afterExit.events,memory.layout,initialBytes,rf,co,(fun _ _ => False),none⟩

variable (rf : PhysicalByte → WriteSource → Nat → Prop)
variable (co : PhysicalByte → WriteSource → WriteSource → Prop)

theorem event_inventory : (graph rf co).events=[
    ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,
    ⟨.program ⟨thread,1,0,0⟩,.asyncIssue ⟨⟨thread,1,0⟩,.group .copy⟩⟩,
    ⟨.asynchronous thread 1 0 0,
      .memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some sourceAccess,none⟩⟩,
    ⟨.asynchronous thread 1 0 1,
      .memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩⟩,
    ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
    ⟨.program ⟨thread,3,0,0⟩,.asyncWait ⟨.copy,0,.full⟩⟩,
    loadEvent,⟨.program ⟨thread,5,0,0⟩,.threadExit⟩] := rfl

theorem only_commit (id : Nat) (h : (graph rf co).isCommit id .copy) : id=4 := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))))
  all_goals simp_all [ExecutionGraph.isCommit,ExecutionGraph.event?,event_inventory,loadEvent]

theorem first_commit : (graph rf co).firstCommit .copy 1 4 := by
  refine ⟨⟨⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl⟩,
    ⟨⟨thread,1,0,0⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rintro ⟨middle,hcommit,_,hafter⟩
  have hm := only_commit rf co middle hcommit
  subst middle
  exact (graph rf co).po_irreflexive 4 hafter

theorem commit_ranks : (graph rf co).commitsBefore .copy 4=0 ∧
    (graph rf co).commitsBefore .copy 5=1 := by
  classical
  constructor <;> norm_num [ExecutionGraph.commitsBefore,ExecutionGraph.isCommit,
    ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,event_inventory,
    Event.programPoint,EventOrigin.programPoint,ProgramPoint.before,List.range_succ,loadEvent]

theorem wait_requires_copy : (graph rf co).requiredGroup 1 5 := by
  refine ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩,
    ⟨thread,3,0,0⟩,⟨.copy,0,.full⟩,4,rfl,rfl,rfl,first_commit rf co,
    ⟨⟨thread,2,0,0⟩,⟨thread,3,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rw [(commit_ranks rf co).1,(commit_ranks rf co).2]
  decide

theorem write_completed : (graph rf co).copyGroupCompletionOrder 3 5 :=
  ExecutionGraph.cpAsyncEvents_full_wait_in_context (graph rf co)
    thread 1 (some sourceAccess) copyAccess state.events
    [⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
     ⟨.program ⟨thread,3,0,0⟩,.asyncWait ⟨.copy,0,.full⟩⟩,
     loadEvent,⟨.program ⟨thread,5,0,0⟩,.threadExit⟩] rfl
    5 ⟨thread,3,0,0⟩ 0 rfl (wait_requires_copy rf co)

#print axioms actual_load
#print axioms run_exit
#print axioms write_completed

theorem copy_memory : (graph rf co).memory? 3=some
    ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩ := rfl
theorem load_memory : (graph rf co).memory? 6=some
    ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩ := rfl

theorem copy_to_load (barriers : BarrierMatching) (matching : MBarrierMatching) (i : Fin 8) :
    (graph rf co).wgmmaAwareCause barriers matching ⟨1,i.val⟩ 3 6 := by
  have hw : (graph rf co).accessesAddress 3 (copyAccess.footprint.byteAt i) ⟨1,i.val⟩ :=
    ⟨shared_byte_resolves i,_,copyAccess,copy_memory rf co,Or.inr rfl,copyAccess.footprint.at_mem i⟩
  have hr : (graph rf co).accessesAddress 6 (copyAccess.footprint.byteAt i) ⟨1,i.val⟩ :=
    ⟨shared_byte_resolves i,_,loadAccess,load_memory rf co,Or.inl rfl,copyAccess.footprint.at_mem i⟩
  have hc := (graph rf co).copy_cause_after_group_wait barriers ⟨1,i.val⟩ 3 5 6
    (copyAccess.footprint.byteAt i) hw hr ⟨_,copy_memory rf co,rfl⟩ ⟨_,load_memory rf co,rfl⟩
    (write_completed rf co) ⟨⟨thread,3,0,0⟩,⟨thread,4,0,0⟩,rfl,rfl,rfl,by decide⟩
  exact (graph rf co).copy_aware_cause_subset_wgmma_cause barriers matching _
    ((graph rf co).copy_cause_subset_copy_aware_cause barriers matching _ hc)

theorem actual_memory_operations (id : Nat) (operation : MemoryOperation SymbolicByte)
    (hm : (graph rf co).memory? id=some operation) :
    (id=2 ∧ operation=⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some sourceAccess,none⟩) ∨
    (id=3 ∧ operation=⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩) ∨
    (id=6 ∧ operation=⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩) := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))))
  all_goals simp_all [ExecutionGraph.memory?,ExecutionGraph.event?,event_inventory,loadEvent,Event.memory?]

theorem write_location (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (graph rf co).toByteGraph.writes id byte v) :
    id=3 ∧ ∃ i : Fin 8,byte=⟨1,i.val⟩ ∧ v=inputBytes i := by
  obtain ⟨operation,hm,access,ha,hp⟩ := hw
  rcases actual_memory_operations rf co id operation hm with ⟨_,rfl⟩ | ⟨rfl,rfl⟩ | ⟨_,rfl⟩
  · cases ha
  · cases ha
    exact ⟨rfl,copy_physical_index byte v hp⟩
  · cases ha

theorem actual_copy_byte (i : Fin 8) :
    (graph rf co).toByteGraph.writes 3 ⟨1,i.val⟩ (inputBytes i) :=
  ⟨_,copy_memory rf co,copyAccess,rfl,copyAccess.footprint.byteAt i,
    MemoryAccess.atAddress_byteAt copyAccess i,shared_byte_resolves i⟩
theorem actual_load_byte (i : Fin 8) :
    (graph rf co).toByteGraph.reads 6 ⟨1,i.val⟩ (staleBytes i) :=
  ⟨_,load_memory rf co,loadAccess,rfl,loadAccess.footprint.byteAt i,
    MemoryAccess.atAddress_byteAt loadAccess i,shared_byte_resolves i⟩

theorem words (id : Nat) (op : MemoryOperation SymbolicByte)
    (hm : (graph rf co).memory? id=some op) : WordOperation op := by
  rcases actual_memory_operations rf co id op hm with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact word_load sourceAccess rfl (by decide)
  · exact word_store copyAccess rfl (by decide)
  · exact word_load loadAccess rfl (by decide)

theorem no_mixed_size_race (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph rf co).toByteGraph.noMixedSizeRace (graph rf co).po
      ((graph rf co).wgmmaAwareCause barriers matching) := by
  intro x y hrace
  obtain ⟨_,hconflict,_,_,_⟩ := hrace
  obtain ⟨mx,ny,ax,ay,hm,hn,_,_,_⟩ := hconflict.2.1
  have hx := words rf co x mx hm
  have hy := words rf co y ny hn
  exact ByteGraph.uniformSize_of_aligned_overlap (graph rf co).toByteGraph x y mx ny 8
    hm hn hx.1 hy.1 hx.2 hy.2 hconflict.2.1

theorem no_load_copy_race (barriers : BarrierMatching) (matching : MBarrierMatching) :
    ¬(graph rf co).toByteGraph.dataRace (graph rf co).po
      ((graph rf co).wgmmaAwareCause barriers matching) 6 3 := by
  rintro ⟨byte,hconflict,_,hback,_⟩
  have hw : ∃ v,(graph rf co).toByteGraph.writes 3 byte v := by
    rcases hconflict.2.2 with ⟨_,h⟩ | ⟨_,h⟩
    · rcases h with ⟨v,hr⟩ | hw
      · obtain ⟨op,hm,access,ha,_⟩ := hr
        change (graph rf co).memory? 3=some op at hm
        rw [copy_memory rf co] at hm
        cases hm
        cases ha
      · exact hw
    · exact h
  obtain ⟨v,hw⟩ := hw
  obtain ⟨_,i,hbyte,_⟩ := write_location rf co 3 byte v hw
  subst byte
  exact hback (copy_to_load rf co barriers matching i)

theorem load_untainted (barriers : BarrierMatching) (matching : MBarrierMatching) (i : Fin 8) :
    ¬(graph rf co).toByteGraph.tainted (graph rf co).po
      ((graph rf co).wgmmaAwareCause barriers matching) 6 ⟨1,i.val⟩ := by
  rintro (⟨w,v,hw,hrace,_⟩ | ⟨w,z,v,u,hw,hz,hrace,_⟩)
  · have hid := (write_location rf co w _ v hw).1
    subst w
    exact no_load_copy_race rf co barriers matching hrace
  · have hid := (write_location rf co w _ v hw).1
    have hjd := (write_location rf co z _ u hz).1
    subst w
    subst z
    obtain ⟨_,hc,_⟩ := hrace
    exact hc.1 rfl

/-- The actual stale oracle still executes to exit locally, but no choice of
rf/co can satisfy the memory axioms after the computed full group wait. -/
theorem stale_execution_rejected (barriers : BarrierMatching) (matching : MBarrierMatching) :
    ¬(graph rf co).toByteGraph.MemoryAxioms (graph rf co).po
      ((graph rf co).wgmmaAwareCause barriers matching) := by
  intro axioms
  have laws := axioms (no_mixed_size_race rf co barriers matching)
  have hv := ByteGraph.observer_value_of_latest (graph rf co).toByteGraph (graph rf co).po
    ((graph rf co).wgmmaAwareCause barriers matching) laws.sources laws.values laws.writeBeforeRead
    6 3 ⟨1,0⟩ (staleBytes ⟨0,by decide⟩) (inputBytes ⟨0,by decide⟩)
    (actual_load_byte rf co ⟨0,by decide⟩) (load_untainted rf co barriers matching ⟨0,by decide⟩)
    (actual_copy_byte rf co ⟨0,by decide⟩) ?_ (copy_to_load rf co barriers matching ⟨0,by decide⟩) ?_
  · exact stale_output_nonzero hv
  · intro v hw
    obtain ⟨_,i,hbyte,hvalue⟩ := write_location rf co 3 ⟨1,0⟩ v hw
    have hi : i.val=0 := (congrArg PhysicalByte.offset hbyte).symm
    have heq : i=(⟨0,by decide⟩ : Fin 8) := Fin.ext hi
    simpa only [heq] using hvalue
  · intro source hs
    cases source with
    | initial => exact Or.inr (laws.coherenceStructure.2.2.2 _ _ _ (actual_copy_byte rf co ⟨0,by decide⟩))
    | event w =>
      obtain ⟨v,hw⟩ := hs
      have hid := (write_location rf co w _ v hw).1
      exact Or.inl (by rw [hid])

#print axioms copy_to_load
#print axioms no_mixed_size_race
#print axioms stale_execution_rejected

end PTX.Tests.CpAsyncWaitExecution
