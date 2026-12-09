import Common.Proof
import Tests.Execution.CpAsyncData

namespace PTX.Tests.BulkGroupExecution
open PTX.Model
open PTX.Tests.CpAsyncExecution

def zeroAddress : BitVec 64 := 0
def spec : BulkCopyInstruction :=
  ⟨.ctaToGlobal,.weak,⟨.immediate (.bits 64 zeroAddress),0⟩,⟨.immediate (.bits 64 zeroAddress),0⟩,
    .immediate (.bits 32 16),none,none⟩
def effects (bytes : Fin 16 → SymbolicByte) : List (Event SymbolicByte) :=
  [⟨.asynchronous thread 1 0 0,
    .memory ⟨.gpuThread thread,.load,⟨.weak,none,.async⟩,some (write16 bytes),none⟩⟩,
   ⟨.asynchronous thread 1 0 1,
    .memory ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some (read16 bytes)⟩⟩]
def afterCopy (bytes : Fin 16 → SymbolicByte) : MachineState :=
  let events : List (Event SymbolicByte) := state.events++
    [⟨.program ⟨thread,1,0,0⟩,.asyncIssue ⟨⟨thread,1,0⟩,.group .bulkCopy⟩⟩]++effects bytes
  {state with query := 1,events := events}.advance

theorem actual_chunk (bytes : Fin 16 → SymbolicByte) :
    state.bulkCopyChunk geometry coord memory (oracle16 bytes) spec zeroAddress zeroAddress 0 0=.ok (effects bytes) := by
  have hr : MachineState.makeMemoryAccess memory (geometry.threadId coord) .sharedCTA zeroAddress
      ⟨16,by decide,bytes⟩ 16=.ok (write16 bytes) := write16_valid bytes
  have hw : MachineState.makeMemoryAccess memory (geometry.threadId coord) .global zeroAddress
      ⟨16,by decide,bytes⟩ 16=.ok (read16 bytes) := read16_valid bytes
  have hp : MachineState.readOracleBytes (oracle16 bytes) 0 16 (by decide)=
      .ok ⟨16,by decide,bytes⟩ := rfl
  have inputBytes : MachineState.readMemoryBytes memory (geometry.threadId coord) (oracle16 bytes)
      0 .sharedCTA zeroAddress 16 (by decide)=.ok (⟨16,by decide,bytes⟩,1):=by
    rw [MachineState.readMemoryBytes_ordinary _ _ _ _ _ _ _ _ (by rfl),hp]
    rfl
  have writable : MachineState.checkEntryParameterWrite memory (geometry.threadId coord)
      (read16 bytes).footprint=.ok ():=by
    rw [MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl]
    rfl
  dsimp only [read16] at writable
  simp [MachineState.bulkCopyChunk,spec,BulkCopyRoute.source,BulkCopyRoute.destination,
    BulkCopySemantics.attributes,state,MachineState.initial,inputBytes,hr,hw,writable,
    effects,write16,read16,thread,pure,bind,Except.bind,Except.pure]
  all_goals rfl

theorem actual_chunks (bytes : Fin 16 → SymbolicByte) :
    state.bulkCopyChunks geometry coord memory (oracle16 bytes) spec zeroAddress zeroAddress 1=.ok (1,effects bytes) := by
  have plan : state.bulkCopyQueryPlan geometry coord memory spec zeroAddress 1=(1,[(0,0)]):=rfl
  simp [MachineState.bulkCopyChunks,plan,List.mapM_cons,List.mapM_nil,
    actual_chunk,pure,bind,Except.bind,Except.pure]

theorem actual_copy (bytes : Fin 16 → SymbolicByte) :
    state.evalBulkCopy geometry coord memory (oracle16 bytes) spec=.ok (afterCopy bytes) := by
  have hz : zeroAddress.toNat=0 := rfl
  have hs : state.uint32Operand geometry coord spec.size=.ok 16 := rfl
  have hsource : state.memoryPointer geometry coord spec.source=.ok zeroAddress := rfl
  have hdestination : state.memoryPointer geometry coord spec.destination=.ok zeroAddress := rfl
  have hroute : (spec.route==.ctaToGlobal)=true := rfl
  have hsem : spec.semantics=.weak := rfl
  have hbarrier : spec.barrier=none := rfl
  have hcache : spec.cachePolicy=none := rfl
  simp [MachineState.evalBulkCopy,hs,hsource,hdestination,hz,hroute,hsem,hbarrier,hcache,
    actual_chunks,afterCopy,pure,bind,Except.bind,Except.pure]
  all_goals rfl

def program (completion : AsyncCompletionKind) : List Instruction :=
  [⟨none,.bulkCopy spec⟩,⟨none,.asyncCommit .bulkCopy⟩,
    ⟨none,.asyncWait ⟨.bulkCopy,0,completion⟩⟩,⟨none,.scalar .exit⟩]
def afterCommit (bytes : Fin 16 → SymbolicByte) : MachineState :=
  ((afterCopy bytes).emitKinds geometry coord [.asyncCommit .bulkCopy]).advance
def afterWait (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) : MachineState :=
  ((afterCommit bytes).emitKinds geometry coord [.asyncWait ⟨.bulkCopy,0,completion⟩]).advance
def afterExit (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) : MachineState :=
  { (afterWait completion bytes).advance with
    status := .exited
    events := (afterWait completion bytes).events++[⟨.program ⟨thread,4,0,0⟩,.threadExit⟩] }

theorem run_copy (profile : MachineProfile) (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run (program completion) geometry coord profile memory (oracle16 bytes) 1=afterCopy bytes := by
  change state.step geometry coord profile memory (oracle16 bytes) ⟨none,.bulkCopy spec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_copy]
  rfl
theorem run_commit (profile : MachineProfile) (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run (program completion) geometry coord profile memory (oracle16 bytes) 2=afterCommit bytes := by
  change MachineState.tick (program completion) geometry coord profile memory (oracle16 bytes)
    (MachineState.run (program completion) geometry coord profile memory (oracle16 bytes) 1)=_
  rw [run_copy]
  rfl
theorem run_wait (profile : MachineProfile) (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run (program completion) geometry coord profile memory (oracle16 bytes) 3=afterWait completion bytes := by
  change MachineState.tick (program completion) geometry coord profile memory (oracle16 bytes)
    (MachineState.run (program completion) geometry coord profile memory (oracle16 bytes) 2)=_
  rw [run_commit]
  cases completion <;> rfl
theorem run_exit (profile : MachineProfile) (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run (program completion) geometry coord profile memory (oracle16 bytes) 4=afterExit completion bytes := by
  change MachineState.tick (program completion) geometry coord profile memory (oracle16 bytes)
    (MachineState.run (program completion) geometry coord profile memory (oracle16 bytes) 3)=_
  rw [run_wait]
  rfl

noncomputable def graph (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) : ExecutionGraph SymbolicByte :=
  ⟨(afterExit completion bytes).events,memory.layout,(fun _ => .bits 0),
    (fun _ _ _ => False),(fun _ _ _ => False),(fun _ _ => False),none⟩
theorem event_inventory (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    (graph completion bytes).events=[
      ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,
      ⟨.program ⟨thread,1,0,0⟩,.asyncIssue ⟨⟨thread,1,0⟩,.group .bulkCopy⟩⟩]++
      effects bytes++[
      ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .bulkCopy⟩,
      ⟨.program ⟨thread,3,0,0⟩,.asyncWait ⟨.bulkCopy,0,completion⟩⟩,
      ⟨.program ⟨thread,4,0,0⟩,.threadExit⟩] := rfl

#print axioms actual_chunk
#print axioms actual_copy
#print axioms run_exit

theorem only_commit (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte)
    (id : Nat) (h : (graph completion bytes).isCommit id .bulkCopy) : id=4 := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))
  all_goals simp_all [ExecutionGraph.isCommit,ExecutionGraph.event?,event_inventory,effects]
theorem first_commit (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    (graph completion bytes).firstCommit .bulkCopy 1 4 := by
  refine ⟨⟨⟨.program ⟨thread,2,0,0⟩,.asyncCommit .bulkCopy⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl⟩,
    ⟨⟨thread,1,0,0⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rintro ⟨middle,hcommit,_,hafter⟩
  have hm := only_commit completion bytes middle hcommit
  subst middle
  exact (graph completion bytes).po_irreflexive 4 hafter
theorem commit_ranks (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    (graph completion bytes).commitsBefore .bulkCopy 4=0 ∧
    (graph completion bytes).commitsBefore .bulkCopy 5=1 := by
  classical
  constructor <;> norm_num [ExecutionGraph.commitsBefore,ExecutionGraph.isCommit,
    ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,event_inventory,effects,
    Event.programPoint,EventOrigin.programPoint,ProgramPoint.before,List.range_succ]
theorem wait_requires_copy (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    (graph completion bytes).requiredGroup 1 5 := by
  refine ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .bulkCopy⟩,
    ⟨thread,3,0,0⟩,⟨.bulkCopy,0,completion⟩,4,rfl,rfl,rfl,first_commit completion bytes,
    ⟨⟨thread,2,0,0⟩,⟨thread,3,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rw [(commit_ranks completion bytes).1,(commit_ranks completion bytes).2]
  change 0+0 < 1
  decide

theorem actual_source_effect (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    (graph completion bytes).asyncEffectOf 1 2 :=
  ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .bulkCopy⟩,
    ⟨.asynchronous thread 1 0 0,.memory
      ⟨.gpuThread thread,.load,⟨.weak,none,.async⟩,some (write16 bytes),none⟩⟩,rfl,rfl,rfl⟩
theorem actual_destination_effect (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    (graph completion bytes).asyncEffectOf 1 3 :=
  ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .bulkCopy⟩,
    ⟨.asynchronous thread 1 0 1,.memory
      ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some (read16 bytes)⟩⟩,rfl,rfl,rfl⟩
theorem source_completed_at_read_wait (bytes : Fin 16 → SymbolicByte) :
    (graph .read bytes).groupCompletionOrder 2 5 :=
  ⟨1,⟨thread,3,0,0⟩,⟨.bulkCopy,0,.read⟩,
    ⟨.gpuThread thread,.load,⟨.weak,none,.async⟩,some (write16 bytes),none⟩,
    wait_requires_copy .read bytes,actual_source_effect .read bytes,rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩
theorem destination_not_completed_at_read_wait (bytes : Fin 16 → SymbolicByte) :
    ¬(graph .read bytes).groupCompletionOrder 3 5 :=
  ExecutionGraph.read_wait_does_not_complete_write (graph .read bytes) 3 5
    ⟨thread,3,0,0⟩ ⟨.bulkCopy,0,.read⟩
    ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some (read16 bytes)⟩ rfl rfl rfl rfl
theorem source_completed_at_full_wait (bytes : Fin 16 → SymbolicByte) :
    (graph .full bytes).groupCompletionOrder 2 5 :=
  ⟨1,⟨thread,3,0,0⟩,⟨.bulkCopy,0,.full⟩,
    ⟨.gpuThread thread,.load,⟨.weak,none,.async⟩,some (write16 bytes),none⟩,
    wait_requires_copy .full bytes,actual_source_effect .full bytes,rfl,rfl,Or.inl rfl⟩
theorem destination_completed_at_full_wait (bytes : Fin 16 → SymbolicByte) :
    (graph .full bytes).groupCompletionOrder 3 5 :=
  ⟨1,⟨thread,3,0,0⟩,⟨.bulkCopy,0,.full⟩,
    ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some (read16 bytes)⟩,
    wait_requires_copy .full bytes,actual_destination_effect .full bytes,rfl,rfl,Or.inl rfl⟩

theorem source_outside_po (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    (∀ other,¬(graph completion bytes).po 2 other) ∧
      (∀ other,¬(graph completion bytes).po other 2) :=
  (graph completion bytes).async_not_in_po 2 _ thread 1 0 0 rfl rfl
theorem destination_outside_po (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte) :
    (∀ other,¬(graph completion bytes).po 3 other) ∧
      (∀ other,¬(graph completion bytes).po other 3) :=
  (graph completion bytes).async_not_in_po 3 _ thread 1 0 1 rfl rfl
theorem no_mbarrier_events (completion : AsyncCompletionKind) (bytes : Fin 16 → SymbolicByte)
    (id : Nat) : (graph completion bytes).mbarrier? id=none := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))
  all_goals rfl

theorem actual_completion_boundary (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    (MachineState.run (program .read) geometry coord profile memory (oracle16 bytes) 4).status=.exited ∧
    (graph .read bytes).groupCompletionOrder 2 5 ∧
    ¬(graph .read bytes).groupCompletionOrder 3 5 ∧
    (graph .full bytes).groupCompletionOrder 3 5 := by
  refine ⟨?_,source_completed_at_read_wait bytes,destination_not_completed_at_read_wait bytes,
    destination_completed_at_full_wait bytes⟩
  rw [run_exit]
  rfl

#print axioms source_completed_at_read_wait
#print axioms destination_not_completed_at_read_wait
#print axioms actual_completion_boundary

end PTX.Tests.BulkGroupExecution
