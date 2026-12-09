import Common.Proof
set_option maxHeartbeats 400000

namespace PTX.Tests.CpAsyncExecution
open PTX.Model

def geometry : LaunchGeometry := ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩
def coord : ThreadCoord geometry :=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
   ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
def thread : ThreadId := geometry.threadId coord
def state : MachineState := MachineState.initial geometry coord
def memory : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun a =>
    if a.offset.toNat < 16 then
      match a.space with
      | .global 0 => some ⟨0,a.offset.toNat⟩
      | .shared owner => if owner=thread.cta then some ⟨1,a.offset.toNat⟩ else none
      | _ => none
    else none,fun _ => none⟩
def read16 (bytes : Fin 16 → SymbolicByte) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,0,16,by decide,by decide⟩,bytes⟩
def read7 (bytes : Fin 7 → SymbolicByte) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,0,7,by decide,by decide⟩,bytes⟩
def write16 (bytes : Fin 16 → SymbolicByte) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,0,16,by decide,by decide⟩,bytes⟩
def spec : CpAsyncInstruction :=
  ⟨.b16,.global,⟨.immediate (.bits 64 0),0⟩,⟨.immediate (.bits 64 0),0⟩,.full⟩

theorem read16_valid (bytes : Fin 16 → SymbolicByte) :
    MachineState.makeMemoryAccess memory thread .global 0 ⟨16,by decide,bytes⟩ 16=.ok (read16 bytes) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .global 0 _ 16 ⟨.global 0,0⟩
  all_goals first | decide | (simp only [AddressModel.footprintMatches,Footprint.byteAt]; clear bytes; decide)

theorem read7_valid (bytes : Fin 7 → SymbolicByte) :
    MachineState.makeMemoryAccess memory thread .global 0 ⟨7,by decide,bytes⟩ 16=.ok (read7 bytes) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .global 0 _ 16 ⟨.global 0,0⟩
  all_goals first | decide | (simp only [AddressModel.footprintMatches,Footprint.byteAt]; clear bytes; decide)

theorem write16_valid (bytes : Fin 16 → SymbolicByte) :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0 ⟨16,by decide,bytes⟩ 16=.ok (write16 bytes) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ 16 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (simp only [AddressModel.footprintMatches,Footprint.byteAt]; clear bytes; decide)

def oracle16 (bytes : Fin 16 → SymbolicByte) : Oracle := fun _ => .bytes 16 bytes
def oracle7 (bytes : Fin 7 → SymbolicByte) : Oracle := fun _ => .bytes 7 bytes
def afterCopy (bytes : Fin 16 → SymbolicByte) : MachineState :=
  {state with query := 1,events := state.events++
    cpAsyncEvents thread 1 (some (read16 bytes)) (write16 bytes)}.advance

theorem full_copy_actual (bytes : Fin 16 → SymbolicByte) :
    state.evalCpAsync geometry coord memory (oracle16 bytes) spec=.ok (afterCopy bytes) := by
  have hp : paddedBytes bytes 16=bytes := by
    funext i
    simp [paddedBytes]
  apply MachineState.evalCpAsync_nonempty (ordinary := by rfl) state geometry coord memory (oracle16 bytes) spec 0 0 16 (by decide)
    ⟨16,by decide,bytes⟩ (read16 bytes) (write16 bytes)
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · rfl
  · exact read16_valid bytes
  · change MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨16,by decide,paddedBytes bytes 16⟩ 16=.ok (write16 bytes)
    rw [hp]
    exact write16_valid bytes

theorem partial_source_actual (bytes : Fin 7 → SymbolicByte) :
    state.evalCpAsync geometry coord memory (oracle7 bytes)
      {spec with extent := .bytes (.immediate (.bits 32 7))} =
      .ok ({state with query := 1,events := state.events++cpAsyncEvents thread 1 (some (read7 bytes)) (write16 (paddedBytes bytes 16))}.advance) := by
  apply MachineState.evalCpAsync_nonempty (ordinary := by rfl) state geometry coord memory (oracle7 bytes) _ 0 0 7 (by decide)
    ⟨7,by decide,bytes⟩ (read7 bytes) (write16 (paddedBytes bytes 16))
  all_goals first | rfl | decide | exact read7_valid bytes | exact write16_valid (paddedBytes bytes 16)

theorem partial_source_prefix_preserved (bytes : Fin 7 → SymbolicByte) (i : Fin 16) (hi : i.val < 7) :
    (write16 (paddedBytes bytes 16)).payload i=bytes ⟨i.val,hi⟩ :=
  paddedBytes_prefix bytes i hi

theorem partial_source_tail_zero (bytes : Fin 7 → SymbolicByte) (i : Fin 16) (hi : 7 ≤ i.val) :
    (write16 (paddedBytes bytes 16)).payload i=.bits 0 :=
  paddedBytes_zero bytes i hi

theorem zero_source_actual (O : Oracle) :
    state.evalCpAsync geometry coord memory O
      {spec with source := ⟨.immediate (.bits 64 4095),0⟩,extent := .bytes (.immediate (.bits 32 0))} =
      .ok ({state with events := state.events++cpAsyncEvents thread 1 none (write16 (fun _ => .bits 0))}.advance) := by
  apply MachineState.evalCpAsync_zero_source state geometry coord memory O _ 4095 0 (write16 (fun _ => .bits 0))
  all_goals first | rfl | exact write16_valid (fun _ => .bits 0)

theorem source_extent_overflow_rejected (O : Oracle) :
    state.evalCpAsync geometry coord memory O
      {spec with extent := .bytes (.immediate (.bits 32 17))} =
      .error (.memory "cp.async source extent exceeds copy size") := rfl

theorem cg_small_size_rejected (O : Oracle) :
    state.evalCpAsync geometry coord memory O {spec with size := .b8} =
      .error (.memory "cp.async.cg requires copy size 16") := rfl

def program : List Instruction :=
  [⟨none,.cpAsync spec⟩,⟨none,.asyncCommit .copy⟩,
    ⟨none,.asyncWait ⟨.copy,0,.full⟩⟩,⟨none,.scalar .exit⟩]
def afterCommit (bytes : Fin 16 → SymbolicByte) : MachineState :=
  ((afterCopy bytes).emitKinds geometry coord [.asyncCommit .copy]).advance
def afterWait (bytes : Fin 16 → SymbolicByte) : MachineState :=
  ((afterCommit bytes).emitKinds geometry coord [.asyncWait ⟨.copy,0,.full⟩]).advance
def afterExit (bytes : Fin 16 → SymbolicByte) : MachineState :=
  {(afterWait bytes).advance with status := .exited, events := (afterWait bytes).events++
    [⟨.program ⟨thread,4,0,0⟩,.threadExit⟩]}

theorem run_copy (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run program geometry coord profile memory (oracle16 bytes) 1=afterCopy bytes := by
  change state.step geometry coord profile memory (oracle16 bytes) ⟨none,.cpAsync spec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,full_copy_actual]
  rfl

theorem run_commit (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run program geometry coord profile memory (oracle16 bytes) 2=afterCommit bytes := by
  change MachineState.tick program geometry coord profile memory (oracle16 bytes)
    (MachineState.run program geometry coord profile memory (oracle16 bytes) 1)=_
  rw [run_copy]
  rfl

theorem run_wait (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run program geometry coord profile memory (oracle16 bytes) 3=afterWait bytes := by
  change MachineState.tick program geometry coord profile memory (oracle16 bytes)
    (MachineState.run program geometry coord profile memory (oracle16 bytes) 2)=_
  rw [run_commit]
  rfl


def programWithPending (pending : Nat) : List Instruction :=
  [⟨none,.cpAsync spec⟩,⟨none,.asyncCommit .copy⟩,
   ⟨none,.asyncWait ⟨.copy,pending,.full⟩⟩,⟨none,.scalar .exit⟩]
def waitedState (pending : Nat) (bytes : Fin 16 → SymbolicByte) : MachineState :=
  ((afterCommit bytes).emitKinds geometry coord [.asyncWait ⟨.copy,pending,.full⟩]).advance

theorem run_exit (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    (MachineState.run program geometry coord profile memory (oracle16 bytes) 4).status=.exited := by
  change (MachineState.tick program geometry coord profile memory (oracle16 bytes)
    (MachineState.run program geometry coord profile memory (oracle16 bytes) 3)).status=_
  rw [run_wait]
  rfl

theorem run_with_pending_wait (profile : MachineProfile) (pending : Nat) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run (programWithPending pending) geometry coord profile memory (oracle16 bytes) 3=
      waitedState pending bytes := by
  have h1 : MachineState.run (programWithPending pending) geometry coord profile memory (oracle16 bytes) 1=
      afterCopy bytes := by
    change state.step geometry coord profile memory (oracle16 bytes) ⟨none,.cpAsync spec⟩=_
    simp only [MachineState.step,MachineState.evalOpcode,full_copy_actual]
    rfl
  have h2 : MachineState.run (programWithPending pending) geometry coord profile memory (oracle16 bytes) 2=
      afterCommit bytes := by
    change MachineState.tick (programWithPending pending) geometry coord profile memory (oracle16 bytes)
      (MachineState.run (programWithPending pending) geometry coord profile memory (oracle16 bytes) 1)=_
    rw [h1]
    rfl
  change MachineState.tick (programWithPending pending) geometry coord profile memory (oracle16 bytes)
    (MachineState.run (programWithPending pending) geometry coord profile memory (oracle16 bytes) 2)=_
  rw [h2]
  rfl

/-- Local group-completion graph from the checked instruction execution.
False rf/co are only placeholders here; no Consistent witness is claimed. -/
noncomputable def graph (pending : Nat) (bytes : Fin 16 → SymbolicByte) : ExecutionGraph SymbolicByte :=
  ⟨(waitedState pending bytes).events,memory.layout,(fun _ => .bits 0),
    (fun _ _ _ => False),(fun _ _ _ => False),(fun _ _ => False),none⟩

theorem actual_event_inventory (pending : Nat) (bytes : Fin 16 → SymbolicByte) :
    (graph pending bytes).events=[
      ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,
      ⟨.program ⟨thread,1,0,0⟩,.asyncIssue ⟨⟨thread,1,0⟩,.group .copy⟩⟩,
      ⟨.asynchronous thread 1 0 0,
        .memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (read16 bytes),none⟩⟩,
      ⟨.asynchronous thread 1 0 1,
        .memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (write16 bytes)⟩⟩,
      ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
      ⟨.program ⟨thread,3,0,0⟩,.asyncWait ⟨.copy,pending,.full⟩⟩] := rfl

theorem source_read_outside_po (pending : Nat) (bytes : Fin 16 → SymbolicByte) :
    (∀ other,¬(graph pending bytes).po 2 other) ∧
      (∀ other,¬(graph pending bytes).po other 2) :=
  (graph pending bytes).async_not_in_po 2 _ thread 1 0 0 rfl rfl

theorem destination_write_outside_po (pending : Nat) (bytes : Fin 16 → SymbolicByte) :
    (∀ other,¬(graph pending bytes).po 3 other) ∧
      (∀ other,¬(graph pending bytes).po other 3) :=
  (graph pending bytes).async_not_in_po 3 _ thread 1 0 1 rfl rfl

theorem own_read_write_order (pending : Nat) (bytes : Fin 16 → SymbolicByte) :
    (graph pending bytes).copyReadWriteOrder 2 3 := by
  exact ExecutionGraph.cpAsyncEvents_read_write_order_in_context
    (graph pending bytes) thread 1 (read16 bytes) (write16 bytes)
    state.events [
      ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
      ⟨.program ⟨thread,3,0,0⟩,.asyncWait ⟨.copy,pending,.full⟩⟩] rfl

theorem only_commit (pending : Nat) (bytes : Fin 16 → SymbolicByte) (id : Nat)
    (h : (graph pending bytes).isCommit id .copy) : id=4 := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | id)))))
  all_goals simp_all [ExecutionGraph.isCommit,ExecutionGraph.event?,actual_event_inventory]

theorem copy_first_commit (pending : Nat) (bytes : Fin 16 → SymbolicByte) :
    (graph pending bytes).firstCommit .copy 1 4 := by
  refine ⟨⟨⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl⟩,
    ⟨⟨thread,1,0,0⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rintro ⟨middle,hcommit,_,hafter⟩
  have hm := only_commit pending bytes middle hcommit
  subst middle
  exact (graph pending bytes).po_irreflexive 4 hafter

theorem commit_ranks (pending : Nat) (bytes : Fin 16 → SymbolicByte) :
    (graph pending bytes).commitsBefore .copy 4=0 ∧
      (graph pending bytes).commitsBefore .copy 5=1 := by
  classical
  constructor <;>
    norm_num [ExecutionGraph.commitsBefore,ExecutionGraph.isCommit,
      ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
      actual_event_inventory,Event.programPoint,EventOrigin.programPoint,
      ProgramPoint.before,List.range_succ]

theorem wait_zero_requires_copy (bytes : Fin 16 → SymbolicByte) :
    (graph 0 bytes).requiredGroup 1 5 := by
  refine ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩,
    ⟨thread,3,0,0⟩,⟨.copy,0,.full⟩,4,rfl,rfl,rfl,copy_first_commit 0 bytes,
    ⟨⟨thread,2,0,0⟩,⟨thread,3,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rw [(commit_ranks 0 bytes).1,(commit_ranks 0 bytes).2]
  decide

theorem actual_write_completed_at_zero (bytes : Fin 16 → SymbolicByte) :
    (graph 0 bytes).copyGroupCompletionOrder 3 5 :=
  ExecutionGraph.cpAsyncEvents_full_wait_in_context
    (graph 0 bytes) thread 1 (some (read16 bytes)) (write16 bytes)
    state.events [
      ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
      ⟨.program ⟨thread,3,0,0⟩,.asyncWait ⟨.copy,0,.full⟩⟩] rfl
    5 ⟨thread,3,0,0⟩ 0 rfl (wait_zero_requires_copy bytes)

#print axioms actual_write_completed_at_zero



theorem only_issue (pending : Nat) (bytes : Fin 16 → SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord)
    (h : (graph pending bytes).asyncIssue? id=some (point,record)) : id=1 := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | id)))))
  all_goals simp_all [ExecutionGraph.asyncIssue?,ExecutionGraph.event?,actual_event_inventory]

theorem wait_one_does_not_require_copy (bytes : Fin 16 → SymbolicByte) :
    ¬(graph 1 bytes).requiredGroup 1 5 := by
  rintro ⟨point,record,waitPoint,waitRecord,commit,hi,hw,hfamily,hfirst,hpo,hrank⟩
  change some (⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩)=some (point,record) at hi
  cases hi
  change some (⟨thread,3,0,0⟩,⟨.copy,1,.full⟩)=some (waitPoint,waitRecord) at hw
  cases hw
  have hc := only_commit 1 bytes commit hfirst.1
  subst commit
  rw [(commit_ranks 1 bytes).1,(commit_ranks 1 bytes).2] at hrank
  exact (by decide : ¬(0+1<1)) hrank

theorem actual_write_not_completed_at_one (bytes : Fin 16 → SymbolicByte) :
    ¬(graph 1 bytes).copyGroupCompletionOrder 3 5 := by
  rintro ⟨⟨issue,point,waitRecord,operation,hreq,_⟩,_⟩
  have hcopy := hreq
  obtain ⟨p,r,_,_,_,hi,_⟩ := hreq
  have hid := only_issue 1 bytes issue p r hi
  subst issue
  exact wait_one_does_not_require_copy bytes hcopy

def uncommittedProgram : List Instruction :=
  [⟨none,.cpAsync spec⟩,⟨none,.asyncWait ⟨.copy,0,.full⟩⟩,⟨none,.scalar .exit⟩]
def uncommittedWaitedState (bytes : Fin 16 → SymbolicByte) : MachineState :=
  ((afterCopy bytes).emitKinds geometry coord [.asyncWait ⟨.copy,0,.full⟩]).advance
noncomputable def uncommittedGraph (bytes : Fin 16 → SymbolicByte) : ExecutionGraph SymbolicByte :=
  ⟨(uncommittedWaitedState bytes).events,memory.layout,(fun _ => .bits 0),
    (fun _ _ _ => False),(fun _ _ _ => False),(fun _ _ => False),none⟩

theorem uncommitted_run_wait (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run uncommittedProgram geometry coord profile memory (oracle16 bytes) 2=
      uncommittedWaitedState bytes := by
  have h1 : MachineState.run uncommittedProgram geometry coord profile memory (oracle16 bytes) 1=
      afterCopy bytes := by
    change state.step geometry coord profile memory (oracle16 bytes) ⟨none,.cpAsync spec⟩=_
    simp only [MachineState.step,MachineState.evalOpcode,full_copy_actual]
    rfl
  change MachineState.tick uncommittedProgram geometry coord profile memory (oracle16 bytes)
    (MachineState.run uncommittedProgram geometry coord profile memory (oracle16 bytes) 1)=_
  rw [h1]
  rfl

theorem uncommitted_has_no_commit (bytes : Fin 16 → SymbolicByte) (id : Nat) (family : AsyncFamily) :
    ¬(uncommittedGraph bytes).isCommit id family := by
  rcases id with _ | (_ | (_ | (_ | (_ | id))))
  all_goals simp [ExecutionGraph.isCommit,ExecutionGraph.event?,uncommittedGraph,
    uncommittedWaitedState,afterCopy,MachineState.emitKinds,MachineState.advance,
    state,MachineState.initial,cpAsyncEvents]

theorem uncommitted_requires_no_group (bytes : Fin 16 → SymbolicByte) (issue wait : Nat) :
    ¬(uncommittedGraph bytes).requiredGroup issue wait := by
  rintro ⟨_,_,_,waitRecord,commit,_,_,_,hfirst,_⟩
  exact uncommitted_has_no_commit bytes commit waitRecord.family hfirst.1

theorem uncommitted_write_not_completed (bytes : Fin 16 → SymbolicByte) (wait : Nat) :
    ¬(uncommittedGraph bytes).copyGroupCompletionOrder 3 wait := by
  rintro ⟨⟨issue,_,_,_,hreq,_⟩,_⟩
  exact uncommitted_requires_no_group bytes issue wait hreq

#print axioms wait_one_does_not_require_copy
#print axioms actual_write_not_completed_at_one
#print axioms uncommitted_write_not_completed



def sizedRead (size : CopySize) (bytes : Fin size.bytes → SymbolicByte) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,0,size.bytes,size.positive,by cases size <;> decide⟩,bytes⟩
def sizedWrite (size : CopySize) (bytes : Fin size.bytes → SymbolicByte) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,0,size.bytes,size.positive,by cases size <;> decide⟩,bytes⟩
def allSpec (size : CopySize) : CpAsyncInstruction :=
  {spec with size := size,cache := .all}
def sizedOracle (size : CopySize) (bytes : Fin size.bytes → SymbolicByte) : Oracle :=
  fun _ => .bytes size.bytes bytes

theorem sized_read_valid (size : CopySize) (bytes : Fin size.bytes → SymbolicByte) :
    MachineState.makeMemoryAccess memory thread .global 0
      ⟨size.bytes,size.positive,bytes⟩ size.bytes=.ok (sizedRead size bytes) := by
  cases size
  all_goals
    apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .global 0 _ _ ⟨.global 0,0⟩
    all_goals first | decide | (simp only [AddressModel.footprintMatches,Footprint.byteAt]; clear bytes; decide)

theorem sized_write_valid (size : CopySize) (bytes : Fin size.bytes → SymbolicByte) :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨size.bytes,size.positive,bytes⟩ size.bytes=.ok (sizedWrite size bytes) := by
  cases size
  all_goals
    apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ _ ⟨.shared thread.cta,0⟩
    all_goals first | decide | (simp only [AddressModel.footprintMatches,Footprint.byteAt]; clear bytes; decide)

theorem ca_all_sizes_actual (size : CopySize) (bytes : Fin size.bytes → SymbolicByte) :
    state.evalCpAsync geometry coord memory (sizedOracle size bytes) (allSpec size)=
      .ok ({state with query := 1,events := state.events++cpAsyncEvents thread 1 (some (sizedRead size bytes)) (sizedWrite size bytes)}.advance) := by
  have hp : paddedBytes bytes size.bytes=bytes := by
    funext i
    simp [paddedBytes]
  apply MachineState.evalCpAsync_nonempty (ordinary := by rfl) state geometry coord memory (sizedOracle size bytes)
    (allSpec size) 0 0 size.bytes size.positive
    ⟨size.bytes,size.positive,bytes⟩ (sizedRead size bytes) (sizedWrite size bytes)
  · cases size <;> rfl
  · rfl
  · rfl
  · rfl
  · exact Nat.le_refl _
  · simp [MachineState.readOracleBytes,sizedOracle]
  · exact sized_read_valid size bytes
  · change MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨size.bytes,size.positive,paddedBytes bytes size.bytes⟩ size.bytes=.ok (sizedWrite size bytes)
    rw [hp]
    exact sized_write_valid size bytes

#print axioms ca_all_sizes_actual



theorem actual_completion_from_evaluator (bytes : Fin 16 → SymbolicByte) :
    ∃ source destination count read write query,
      state.CpAsyncDataEvidence geometry coord memory (oracle16 bytes) spec
        source destination count read write query ∧
      (graph 0 bytes).copyGroupCompletionOrder (1+1+read.toList.length) 5 := by
  exact ExecutionGraph.evalCpAsync_full_wait_in_context (graph 0 bytes)
    state (afterCopy bytes) geometry coord memory (oracle16 bytes) spec [] [
      ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
      ⟨.program ⟨thread,3,0,0⟩,.asyncWait ⟨.copy,0,.full⟩⟩]
    (full_copy_actual bytes) rfl 5 ⟨thread,3,0,0⟩ 0 rfl (wait_zero_requires_copy bytes)

#print axioms actual_completion_from_evaluator

end PTX.Tests.CpAsyncExecution

namespace PTX.Tests.CpAsyncExecution
open PTX.Model

def emptyGroupProgram : List Instruction :=
  [⟨none,.cpAsync spec⟩,⟨none,.asyncCommit .copy⟩,
   ⟨none,.asyncCommit .copy⟩,⟨none,.asyncWait ⟨.copy,1,.full⟩⟩,⟨none,.scalar .exit⟩]
def emptyCommittedState (bytes : Fin 16 → SymbolicByte) : MachineState :=
  ((afterCommit bytes).emitKinds geometry coord [.asyncCommit .copy]).advance
def emptyWaitedState (bytes : Fin 16 → SymbolicByte) : MachineState :=
  ((emptyCommittedState bytes).emitKinds geometry coord [.asyncWait ⟨.copy,1,.full⟩]).advance
noncomputable def emptyGroupGraph (bytes : Fin 16 → SymbolicByte) : ExecutionGraph SymbolicByte :=
  ⟨(emptyWaitedState bytes).events,memory.layout,(fun _ => .bits 0),
    (fun _ _ _ => False),(fun _ _ _ => False),(fun _ _ => False),none⟩

theorem empty_group_run_wait (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run emptyGroupProgram geometry coord profile memory (oracle16 bytes) 4=
      emptyWaitedState bytes := by
  have h1 : MachineState.run emptyGroupProgram geometry coord profile memory (oracle16 bytes) 1=
      afterCopy bytes := by
    change state.step geometry coord profile memory (oracle16 bytes) ⟨none,.cpAsync spec⟩=_
    simp only [MachineState.step,MachineState.evalOpcode,full_copy_actual]
    rfl
  have h2 : MachineState.run emptyGroupProgram geometry coord profile memory (oracle16 bytes) 2=
      afterCommit bytes := by
    change MachineState.tick emptyGroupProgram geometry coord profile memory (oracle16 bytes)
      (MachineState.run emptyGroupProgram geometry coord profile memory (oracle16 bytes) 1)=_
    rw [h1]
    rfl
  have h3 : MachineState.run emptyGroupProgram geometry coord profile memory (oracle16 bytes) 3=
      emptyCommittedState bytes := by
    change MachineState.tick emptyGroupProgram geometry coord profile memory (oracle16 bytes)
      (MachineState.run emptyGroupProgram geometry coord profile memory (oracle16 bytes) 2)=_
    rw [h2]
    rfl
  change MachineState.tick emptyGroupProgram geometry coord profile memory (oracle16 bytes)
    (MachineState.run emptyGroupProgram geometry coord profile memory (oracle16 bytes) 3)=_
  rw [h3]
  rfl

theorem empty_group_event_inventory (bytes : Fin 16 → SymbolicByte) :
    (emptyGroupGraph bytes).events=[
      ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,
      ⟨.program ⟨thread,1,0,0⟩,.asyncIssue ⟨⟨thread,1,0⟩,.group .copy⟩⟩,
      ⟨.asynchronous thread 1 0 0,
        .memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (read16 bytes),none⟩⟩,
      ⟨.asynchronous thread 1 0 1,
        .memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (write16 bytes)⟩⟩,
      ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
      ⟨.program ⟨thread,3,0,0⟩,.asyncCommit .copy⟩,
      ⟨.program ⟨thread,4,0,0⟩,.asyncWait ⟨.copy,1,.full⟩⟩] := rfl

theorem empty_group_commit_cases (bytes : Fin 16 → SymbolicByte) (id : Nat)
    (h : (emptyGroupGraph bytes).isCommit id .copy) : id=4 ∨ id=5 := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))
  all_goals simp_all [ExecutionGraph.isCommit,ExecutionGraph.event?,empty_group_event_inventory]

theorem copy_precedes_empty_first_commit (bytes : Fin 16 → SymbolicByte) :
    (emptyGroupGraph bytes).firstCommit .copy 1 4 := by
  refine ⟨⟨⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl⟩,
    ⟨⟨thread,1,0,0⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rintro ⟨middle,hcommit,_,hafter⟩
  rcases empty_group_commit_cases bytes middle hcommit with rfl | rfl
  · exact (emptyGroupGraph bytes).po_irreflexive 4 hafter
  · norm_num [ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
      empty_group_event_inventory,Event.programPoint,EventOrigin.programPoint,ProgramPoint.before] at hafter

theorem empty_group_ranks (bytes : Fin 16 → SymbolicByte) :
    (emptyGroupGraph bytes).commitsBefore .copy 4=0 ∧
      (emptyGroupGraph bytes).commitsBefore .copy 5=1 ∧
      (emptyGroupGraph bytes).commitsBefore .copy 6=2 := by
  classical
  refine ⟨?_,?_,?_⟩
  all_goals
    norm_num [ExecutionGraph.commitsBefore,ExecutionGraph.isCommit,
      ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
      empty_group_event_inventory,Event.programPoint,EventOrigin.programPoint,
      ProgramPoint.before,List.range_succ]

theorem empty_recent_group_requires_older_copy (bytes : Fin 16 → SymbolicByte) :
    (emptyGroupGraph bytes).requiredGroup 1 6 := by
  refine ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩,
    ⟨thread,4,0,0⟩,⟨.copy,1,.full⟩,4,rfl,rfl,rfl,copy_precedes_empty_first_commit bytes,
    ⟨⟨thread,2,0,0⟩,⟨thread,4,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rw [(empty_group_ranks bytes).1,(empty_group_ranks bytes).2.2]
  decide

theorem empty_recent_group_completes_older_write (bytes : Fin 16 → SymbolicByte) :
    (emptyGroupGraph bytes).copyGroupCompletionOrder 3 6 :=
  ExecutionGraph.cpAsyncEvents_full_wait_in_context
    (emptyGroupGraph bytes) thread 1 (some (read16 bytes)) (write16 bytes)
    state.events [
      ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
      ⟨.program ⟨thread,3,0,0⟩,.asyncCommit .copy⟩,
      ⟨.program ⟨thread,4,0,0⟩,.asyncWait ⟨.copy,1,.full⟩⟩] rfl
    6 ⟨thread,4,0,0⟩ 1 rfl (empty_recent_group_requires_older_copy bytes)

#print axioms empty_recent_group_completes_older_write


def waitAllProgram : List Instruction :=
  [⟨none,.cpAsync spec⟩,⟨none,.copyWaitAll⟩,⟨none,.scalar .exit⟩]
def waitAllState (bytes : Fin 16 → SymbolicByte) : MachineState :=
  ((afterCopy bytes).emitKinds geometry coord
    [.asyncCommit .copy,.asyncWait ⟨.copy,0,.full⟩]).advance
noncomputable def waitAllGraph (bytes : Fin 16 → SymbolicByte) : ExecutionGraph SymbolicByte :=
  ⟨(waitAllState bytes).events,memory.layout,(fun _ => .bits 0),
    (fun _ _ _ => False),(fun _ _ _ => False),(fun _ _ => False),none⟩

theorem wait_all_run (profile : MachineProfile) (bytes : Fin 16 → SymbolicByte) :
    MachineState.run waitAllProgram geometry coord profile memory (oracle16 bytes) 2=waitAllState bytes := by
  have h1 : MachineState.run waitAllProgram geometry coord profile memory (oracle16 bytes) 1=
      afterCopy bytes := by
    change state.step geometry coord profile memory (oracle16 bytes) ⟨none,.cpAsync spec⟩=_
    simp only [MachineState.step,MachineState.evalOpcode,full_copy_actual]
    rfl
  change MachineState.tick waitAllProgram geometry coord profile memory (oracle16 bytes)
    (MachineState.run waitAllProgram geometry coord profile memory (oracle16 bytes) 1)=_
  rw [h1]
  rfl

theorem wait_all_event_inventory (bytes : Fin 16 → SymbolicByte) :
    (waitAllGraph bytes).events=[
      ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,
      ⟨.program ⟨thread,1,0,0⟩,.asyncIssue ⟨⟨thread,1,0⟩,.group .copy⟩⟩,
      ⟨.asynchronous thread 1 0 0,
        .memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (read16 bytes),none⟩⟩,
      ⟨.asynchronous thread 1 0 1,
        .memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (write16 bytes)⟩⟩,
      ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
      ⟨.program ⟨thread,2,1,1⟩,.asyncWait ⟨.copy,0,.full⟩⟩] := rfl

theorem wait_all_only_commit (bytes : Fin 16 → SymbolicByte) (id : Nat)
    (h : (waitAllGraph bytes).isCommit id .copy) : id=4 := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | id)))))
  all_goals simp_all [ExecutionGraph.isCommit,ExecutionGraph.event?,wait_all_event_inventory]

theorem wait_all_first_commit (bytes : Fin 16 → SymbolicByte) :
    (waitAllGraph bytes).firstCommit .copy 1 4 := by
  refine ⟨⟨⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl⟩,
    ⟨⟨thread,1,0,0⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rintro ⟨middle,hcommit,_,hafter⟩
  have hm := wait_all_only_commit bytes middle hcommit
  subst middle
  exact (waitAllGraph bytes).po_irreflexive 4 hafter

theorem wait_all_commit_ranks (bytes : Fin 16 → SymbolicByte) :
    (waitAllGraph bytes).commitsBefore .copy 4=0 ∧
      (waitAllGraph bytes).commitsBefore .copy 5=1 := by
  classical
  constructor <;>
    norm_num [ExecutionGraph.commitsBefore,ExecutionGraph.isCommit,
      ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
      wait_all_event_inventory,Event.programPoint,EventOrigin.programPoint,
      ProgramPoint.before,List.range_succ]

theorem wait_all_requires_copy (bytes : Fin 16 → SymbolicByte) :
    (waitAllGraph bytes).requiredGroup 1 5 := by
  refine ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩,
    ⟨thread,2,1,1⟩,⟨.copy,0,.full⟩,4,rfl,rfl,rfl,wait_all_first_commit bytes,
    ⟨⟨thread,2,0,0⟩,⟨thread,2,1,1⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rw [(wait_all_commit_ranks bytes).1,(wait_all_commit_ranks bytes).2]
  decide

theorem wait_all_completes_actual_write (bytes : Fin 16 → SymbolicByte) :
    (waitAllGraph bytes).copyGroupCompletionOrder 3 5 :=
  ExecutionGraph.cpAsyncEvents_full_wait_in_context
    (waitAllGraph bytes) thread 1 (some (read16 bytes)) (write16 bytes)
    state.events [
      ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
      ⟨.program ⟨thread,2,1,1⟩,.asyncWait ⟨.copy,0,.full⟩⟩] rfl
    5 ⟨thread,2,1,1⟩ 0 rfl (wait_all_requires_copy bytes)

#print axioms wait_all_completes_actual_write



theorem uncommitted_memory_operations (bytes : Fin 16 → SymbolicByte) (id : Nat)
    (operation : MemoryOperation SymbolicByte)
    (h : (uncommittedGraph bytes).memory? id=some operation) :
    (id=2 ∧ operation=⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (read16 bytes),none⟩) ∨
    (id=3 ∧ operation=⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (write16 bytes)⟩) := by
  rcases id with _ | (_ | (_ | (_ | (_ | id))))
  all_goals simp_all [ExecutionGraph.memory?,ExecutionGraph.event?,uncommittedGraph,
    uncommittedWaitedState,afterCopy,MachineState.emitKinds,MachineState.advance,
    state,MachineState.initial,cpAsyncEvents,Event.memory?]

theorem uncommitted_no_strong_write (bytes : Fin 16 → SymbolicByte) (id : Nat) :
    ¬(uncommittedGraph bytes).strongWrite id := by
  rintro ⟨event,he,operation,access,scope,hm,hw,hscope⟩
  have hop : (uncommittedGraph bytes).memory? id=some operation := by
    simp [ExecutionGraph.memory?,he,hm]
  rcases uncommitted_memory_operations bytes id operation hop with ⟨_,rfl⟩ | ⟨_,rfl⟩
  all_goals cases hscope

theorem uncommitted_no_boundary (bytes : Fin 16 → SymbolicByte) (id : Nat) (event : Event SymbolicByte)
    (he : (uncommittedGraph bytes).event? id=some event) (launch : LaunchId) :
    event.origin ≠ .boundary launch := by
  rcases id with _ | (_ | (_ | (_ | (_ | id))))
  all_goals simp [ExecutionGraph.event?,uncommittedGraph,
    uncommittedWaitedState,afterCopy,MachineState.emitKinds,MachineState.advance,
    state,MachineState.initial,cpAsyncEvents] at he
  all_goals subst event
  all_goals simp

theorem uncommitted_no_arrival (bytes : Fin 16 → SymbolicByte) (id : Nat) (event : Event SymbolicByte)
    (he : (uncommittedGraph bytes).event? id=some event) (use : BarrierUse) :
    event.kind ≠ .barrierArrive use := by
  rcases id with _ | (_ | (_ | (_ | (_ | id))))
  all_goals simp [ExecutionGraph.event?,uncommittedGraph,
    uncommittedWaitedState,afterCopy,MachineState.emitKinds,MachineState.advance,
    state,MachineState.initial,cpAsyncEvents] at he
  all_goals subst event
  all_goals simp

theorem uncommitted_no_ordinary_sw (bytes : Fin 16 → SymbolicByte) (barriers : BarrierMatching) (x y : Nat) :
    ¬(uncommittedGraph bytes).ordinarySW barriers x y := by
  rintro (hsc | hbar | hrel | hapi)
  · exact hsc
  · obtain ⟨a,b,p,q,ua,ub,ha,hb,_,_,hk,_⟩ := hbar
    exact uncommitted_no_arrival bytes x a ha ua hk
  · obtain ⟨w,r,hrelease,_⟩ := hrel
    rcases hrelease with ⟨_,hs,_⟩ | ⟨_,hs,_⟩
    all_goals exact uncommitted_no_strong_write bytes w hs
  · rcases hapi with ⟨a,b,p,launch,ha,hb,_,_,hboundary,_⟩ |
      ⟨a,b,launch,address,ha,hb,hboundary,_⟩ |
      ⟨a,b,p,launch,ha,hb,hboundary,_⟩ |
      ⟨a,b,issuer,instruction,agent,slot,launch,ha,hb,_,hboundary,_⟩
    · exact uncommitted_no_boundary bytes y b hb launch hboundary
    · exact uncommitted_no_boundary bytes x a ha launch hboundary
    · exact uncommitted_no_boundary bytes x a ha launch hboundary
    · exact uncommitted_no_boundary bytes y b hb launch hboundary

theorem uncommitted_write_no_copy_step (bytes : Fin 16 → SymbolicByte) (y : Nat) :
    ¬(uncommittedGraph bytes).copyStepOrder 3 y := by
  rintro (hissue | hreadwrite | hgroup)
  · obtain ⟨_,point,record,hi,_⟩ := hissue
    cases hi
  · obtain ⟨issue,point,record,readOp,writeOp,_,_,_,_,_,hr,hread,_⟩ := hreadwrite
    change some ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (write16 bytes)⟩=some readOp at hr
    cases hr
    cases hread
  · exact uncommitted_write_not_completed bytes y hgroup

theorem uncommitted_write_no_copy_base (bytes : Fin 16 → SymbolicByte) (barriers : BarrierMatching) (y : Nat) :
    ¬(uncommittedGraph bytes).copyBaseCausality barriers 3 y := by
  have hn : ∀ x z,(uncommittedGraph bytes).copyBaseCausality barriers x z → x=3 → False := by
    intro x z h
    induction h with
    | edge he =>
      intro hx
      subst_vars
      rcases he with hpo | hsw | hcopy
      · exact ((uncommittedGraph bytes).async_not_in_po 3 _ thread 1 0 1 rfl rfl).1 _ hpo
      · exact uncommitted_no_ordinary_sw bytes barriers _ _ hsw
      · exact uncommitted_write_no_copy_step bytes _ hcopy
    | tail _ _ ih => exact ih
  intro h
  exact hn 3 y h rfl

#print axioms uncommitted_write_no_copy_base

end PTX.Tests.CpAsyncExecution
