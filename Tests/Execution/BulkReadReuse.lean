import Common.Proof
import Tests.Execution.BulkGroup

namespace PTX.Tests.BulkReadReuse
open PTX.Model
open PTX.Tests.CpAsyncExecution


def zeroValue : BitVec 64 := 0
def overwriteAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,0,8,by decide,by decide⟩,integerBytes 8 zeroValue⟩
def overwriteSpec : ScalarStore :=
  ⟨.unsigned .w64,.sharedCTA,⟨.weak,none,.generic⟩,
    .register 0,⟨.immediate (.bits 64 0),0⟩⟩
def overwriteEvent : Event SymbolicByte :=
  ⟨.program ⟨thread,5,0,0⟩,.memory
    ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some overwriteAccess⟩⟩
def moveInstruction : Instruction :=
  ⟨none,.scalar (.move (.unsigned .w64) 0 (.immediate (.bits 64 zeroValue)))⟩
def afterMove (bytes : Fin 16 → SymbolicByte) : MachineState :=
  (PTX.Tests.BulkGroupExecution.afterWait .read bytes).advance.write 0 (.bits 64 zeroValue)
def afterOverwrite (bytes : Fin 16 → SymbolicByte) : MachineState :=
  {afterMove bytes with events := (afterMove bytes).events++[overwriteEvent]}.advance
def afterExit (bytes : Fin 16 → SymbolicByte) : MachineState :=
  { (afterOverwrite bytes).advance with
    status := .exited
    events := (afterOverwrite bytes).events++[⟨.program ⟨thread,6,0,0⟩,.threadExit⟩] }
def program : List Instruction :=
  [⟨none,.bulkCopy PTX.Tests.BulkGroupExecution.spec⟩,⟨none,.asyncCommit .bulkCopy⟩,
    ⟨none,.asyncWait ⟨.bulkCopy,0,.read⟩⟩,moveInstruction,⟨none,.store overwriteSpec⟩,⟨none,.scalar .exit⟩]

theorem overwrite_access_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨8,by decide,integerBytes 8 zeroValue⟩ 8=.ok overwriteAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches;decide)

theorem actual_overwrite (bytes : Fin 16 → SymbolicByte) :
    (afterMove bytes).evalStore geometry coord memory overwriteSpec=.ok (afterOverwrite bytes) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 zeroValue)=
      some ⟨8,by decide,integerBytes 8 zeroValue⟩ := rfl
  have ha := overwrite_access_valid
  dsimp [thread] at ha
  simp [MachineState.evalStore,overwriteSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.requireTransferType,ScalarType.acceptsRegister,ScalarType.accepts,he,IntegerWidth.bits,
    ordinaryMemorySemanticsIn,ordinaryStoreWritable,MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
    PTX.Tests.BulkGroupExecution.afterWait,PTX.Tests.BulkGroupExecution.afterCommit,PTX.Tests.BulkGroupExecution.afterCopy,state,MachineState.initial,MachineState.advance,MachineState.emitKinds,
    overwriteAccess,ha,afterOverwrite,afterMove,overwriteEvent,MachineState.emitMemory,MachineState.write,put,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem run_copy (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run program geometry coord profile memory (oracle16 bytes) 1=PTX.Tests.BulkGroupExecution.afterCopy bytes := by
  change state.step geometry coord profile memory (oracle16 bytes) ⟨none,.bulkCopy PTX.Tests.BulkGroupExecution.spec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,PTX.Tests.BulkGroupExecution.actual_copy];rfl
theorem run_commit (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run program geometry coord profile memory (oracle16 bytes) 2=PTX.Tests.BulkGroupExecution.afterCommit bytes := by
  change MachineState.tick program geometry coord profile memory (oracle16 bytes)
    (MachineState.run program geometry coord profile memory (oracle16 bytes) 1)=_
  rw [run_copy];rfl
theorem run_wait (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run program geometry coord profile memory (oracle16 bytes) 3=PTX.Tests.BulkGroupExecution.afterWait .read bytes := by
  change MachineState.tick program geometry coord profile memory (oracle16 bytes)
    (MachineState.run program geometry coord profile memory (oracle16 bytes) 2)=_
  rw [run_commit];rfl
theorem run_move (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run program geometry coord profile memory (oracle16 bytes) 4=afterMove bytes := by
  change MachineState.tick program geometry coord profile memory (oracle16 bytes)
    (MachineState.run program geometry coord profile memory (oracle16 bytes) 3)=_
  rw [run_wait]
  rfl
theorem run_overwrite (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run program geometry coord profile memory (oracle16 bytes) 5=afterOverwrite bytes := by
  change MachineState.tick program geometry coord profile memory (oracle16 bytes)
    (MachineState.run program geometry coord profile memory (oracle16 bytes) 4)=_
  rw [run_move]
  change (afterMove bytes).step geometry coord profile memory (oracle16 bytes) ⟨none,.store overwriteSpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_overwrite];rfl
theorem run_exit (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run program geometry coord profile memory (oracle16 bytes) 6=afterExit bytes := by
  change MachineState.tick program geometry coord profile memory (oracle16 bytes)
    (MachineState.run program geometry coord profile memory (oracle16 bytes) 5)=_
  rw [run_overwrite];rfl

noncomputable def graph (bytes : Fin 16 → SymbolicByte) : ExecutionGraph SymbolicByte :=
  ⟨(afterExit bytes).events,memory.layout,(fun _ => .bits 0),
    (fun _ _ _ => False),(fun _ _ _ => False),(fun _ _ => False),none⟩
theorem event_inventory (bytes : Fin 16 → SymbolicByte) : (graph bytes).events=[
    ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,
    ⟨.program ⟨thread,1,0,0⟩,.asyncIssue ⟨⟨thread,1,0⟩,.group .bulkCopy⟩⟩]++
    PTX.Tests.BulkGroupExecution.effects bytes++[
    ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .bulkCopy⟩,
    ⟨.program ⟨thread,3,0,0⟩,.asyncWait ⟨.bulkCopy,0,.read⟩⟩,
    overwriteEvent,⟨.program ⟨thread,6,0,0⟩,.threadExit⟩] := rfl

theorem only_commit (bytes : Fin 16 → SymbolicByte) (id : Nat)
    (h : (graph bytes).isCommit id .bulkCopy) : id=4 := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))))
  all_goals simp_all [ExecutionGraph.isCommit,ExecutionGraph.event?,event_inventory,PTX.Tests.BulkGroupExecution.effects,overwriteEvent]
theorem first_commit (bytes : Fin 16 → SymbolicByte) : (graph bytes).firstCommit .bulkCopy 1 4 := by
  refine ⟨⟨⟨.program ⟨thread,2,0,0⟩,.asyncCommit .bulkCopy⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl⟩,
    ⟨⟨thread,1,0,0⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rintro ⟨middle,hcommit,_,hafter⟩
  have hm := only_commit bytes middle hcommit
  subst middle
  exact (graph bytes).po_irreflexive 4 hafter
theorem commit_ranks (bytes : Fin 16 → SymbolicByte) :
    (graph bytes).commitsBefore .bulkCopy 4=0 ∧ (graph bytes).commitsBefore .bulkCopy 5=1 := by
  classical
  constructor <;> norm_num [ExecutionGraph.commitsBefore,ExecutionGraph.isCommit,
    ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,event_inventory,PTX.Tests.BulkGroupExecution.effects,overwriteEvent,
    Event.programPoint,EventOrigin.programPoint,ProgramPoint.before,List.range_succ]
theorem wait_requires_copy (bytes : Fin 16 → SymbolicByte) : (graph bytes).requiredGroup 1 5 := by
  refine ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .bulkCopy⟩,
    ⟨thread,3,0,0⟩,⟨.bulkCopy,0,.read⟩,4,rfl,rfl,rfl,first_commit bytes,
    ⟨⟨thread,2,0,0⟩,⟨thread,3,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rw [(commit_ranks bytes).1,(commit_ranks bytes).2]
  decide

theorem source_completed (bytes : Fin 16 → SymbolicByte) : (graph bytes).groupCompletionOrder 2 5 :=
  ⟨1,⟨thread,3,0,0⟩,⟨.bulkCopy,0,.read⟩,
    ⟨.gpuThread thread,.load,⟨.weak,none,.async⟩,some (write16 bytes),none⟩,
    wait_requires_copy bytes,
    ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .bulkCopy⟩,
      ⟨.asynchronous thread 1 0 0,.memory
        ⟨.gpuThread thread,.load,⟨.weak,none,.async⟩,some (write16 bytes),none⟩⟩,rfl,rfl,rfl⟩,
    rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩
theorem destination_not_completed (bytes : Fin 16 → SymbolicByte) :
    ¬(graph bytes).groupCompletionOrder 3 5 :=
  ExecutionGraph.read_wait_does_not_complete_write (graph bytes) 3 5
    ⟨thread,3,0,0⟩ ⟨.bulkCopy,0,.read⟩
    ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some (read16 bytes)⟩ rfl rfl rfl rfl

#print axioms actual_overwrite
#print axioms run_exit
#print axioms source_completed
#print axioms destination_not_completed

theorem source_byte_resolves (bytes : Fin 16 → SymbolicByte) (i : Fin 16) :
    memory.layout ((write16 bytes).footprint.byteAt i)=some ⟨1,i.val⟩ := by
  have hi := i.isLt
  have hm : i.val%18446744073709551616=i.val := Nat.mod_eq_of_lt (by omega)
  simp [memory,write16,Footprint.byteAt,BitVec.toNat_ofNat,hm,hi]

theorem source_read_before_overwrite (bytes : Fin 16 → SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (i : Fin 8) :
    (graph bytes).wgmmaAwareCause barriers matching ⟨1,i.val⟩ 2 6 := by
  let j : Fin 16 := ⟨i.val,by have hi := i.isLt;omega⟩
  have heq : overwriteAccess.footprint.byteAt i=(write16 bytes).footprint.byteAt j := rfl
  have hl : memory.layout ((write16 bytes).footprint.byteAt j)=some ⟨1,i.val⟩ :=
    source_byte_resolves bytes j
  have hm : (graph bytes).memory? 2=some
      ⟨.gpuThread thread,.load,⟨.weak,none,.async⟩,some (write16 bytes),none⟩ := rfl
  have hn : (graph bytes).memory? 6=some
      ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some overwriteAccess⟩ := rfl
  have hsource : (graph bytes).accessesAddress 2 ((write16 bytes).footprint.byteAt j) ⟨1,i.val⟩ :=
    ⟨hl,_,write16 bytes,hm,Or.inl rfl,(write16 bytes).footprint.at_mem j⟩
  have hdest : (graph bytes).accessesAddress 6 ((write16 bytes).footprint.byteAt j) ⟨1,i.val⟩ :=
    ⟨hl,_,overwriteAccess,hn,Or.inr rfl,heq ▸ overwriteAccess.footprint.at_mem i⟩
  have hpo : (graph bytes).po 5 6 :=
    ⟨⟨thread,3,0,0⟩,⟨thread,5,0,0⟩,rfl,rfl,rfl,by decide⟩
  have hpublication : (graph bytes).bulkGroupCompletionCause
      ((graph bytes).wgmmaAwareBaseCausality barriers matching) ⟨1,i.val⟩ 2 6 :=
    ⟨5,⟨thread,3,0,0⟩,⟨.bulkCopy,0,.read⟩,_,_,rfl,rfl,source_completed bytes,
      hsource,hdest,Or.inl ⟨_,hm,rfl⟩,⟨_,hn,rfl⟩,
      Or.inl ⟨rfl,(graph bytes).po_into_wgmma_base barriers matching hpo⟩⟩
  exact Or.inl (Or.inr (Or.inr (Or.inl hpublication)))

theorem source_and_overwrite_not_racing (bytes : Fin 16 → SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (i : Fin 8) :
    ¬(graph bytes).toByteGraph.raceAt (graph bytes).po
      ((graph bytes).wgmmaAwareCause barriers matching) ⟨1,i.val⟩ 2 6 := by
  intro h
  exact h.2.1 (source_read_before_overwrite bytes barriers matching i)

theorem actual_read_wait_buffer_reuse (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    (MachineState.run program geometry coord profile memory (oracle16 bytes) 6).status=.exited ∧
    (graph bytes).groupCompletionOrder 2 5 ∧ ¬(graph bytes).groupCompletionOrder 3 5 ∧
    ∀ (barriers : BarrierMatching) (matching : MBarrierMatching) (i : Fin 8),
      (graph bytes).wgmmaAwareCause barriers matching ⟨1,i.val⟩ 2 6 ∧
      ¬(graph bytes).toByteGraph.raceAt (graph bytes).po
        ((graph bytes).wgmmaAwareCause barriers matching) ⟨1,i.val⟩ 2 6 := by
  refine ⟨?_,source_completed bytes,destination_not_completed bytes,?_⟩
  · rw [run_exit]
    rfl
  · intro barriers matching i
    exact ⟨source_read_before_overwrite bytes barriers matching i,
      source_and_overwrite_not_racing bytes barriers matching i⟩

#print axioms source_read_before_overwrite
#print axioms actual_read_wait_buffer_reuse

end PTX.Tests.BulkReadReuse
