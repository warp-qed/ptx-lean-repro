import Common.PTX.Observation.Completion
import Common.PTX.MemoryModel.Axioms.MemoryAxioms
import Common.Proof.Execution.State.Observer

namespace PTX.Tests.Completion
open PTX.Model

def cta : CTAId := ⟨⟨0,0,0⟩,0⟩
def thread : ThreadId := ⟨cta,0,⟨0,by decide⟩⟩
def launch : LaunchId := ⟨0,0⟩
def writeAddress : ByteAddress := ⟨.global 0,0⟩
def observedAddress : ByteAddress := ⟨.global 0,1024⟩
def byte : PhysicalByte := ⟨0,0⟩

def writeAccess : MemoryAccess (BitVec 8) :=
  ⟨⟨.global 0,0,16,by decide,by decide⟩,fun _ => 7⟩
def readAccess (value : BitVec 8) : MemoryAccess (BitVec 8) :=
  ⟨⟨.global 0,1024,1,by decide,by decide⟩,fun _ => value⟩
def writeOperation : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some writeAccess⟩
def readOperation (value : BitVec 8) : MemoryOperation (BitVec 8) :=
  ⟨.observer launch,.load,⟨.relaxed,some .sys,.generic⟩,some (readAccess value),none⟩
def writeEvent : Event (BitVec 8) :=
  ⟨.asynchronous thread 0 0 1,.memory writeOperation⟩
def finishEvent : Event (BitVec 8) := ⟨.boundary launch,.boundary .kernelEnd⟩
def readEvent (value : BitVec 8) : Event (BitVec 8) :=
  ⟨.observer launch observedAddress,.memory (readOperation value)⟩

abbrev RF := PhysicalByte → WriteSource → Nat → Prop

def layout (address : ByteAddress) : Option PhysicalByte :=
  if address.space = .global 0 then
    if address.offset.toNat < 16 then some ⟨0,address.offset.toNat⟩
    else if address.offset = 1024 then some byte else none
  else none

def graph (value : BitVec 8) (rf : RF) : ExecutionGraph (BitVec 8) :=
  { events := [
      ⟨.program ⟨thread,0,0,0⟩,.asyncIssue ⟨⟨thread,0,0⟩,.group .bulkCopy⟩⟩,
      writeEvent,⟨.program ⟨thread,1,0,0⟩,.threadExit⟩,finishEvent,readEvent value]
    layout := layout
    initial := fun _ => 0
    rf := rf
    co := fun b s t => b.allocation = 0 ∧ b.offset < 16 ∧ s = .initial ∧ t = .event 1
    sc := fun _ _ => False }

theorem async_write_is_not_before_exit_in_po (value : BitVec 8) (rf : RF) :
    ¬ (graph value rf).po 1 2 :=
  ((graph value rf).async_not_in_po 1 writeEvent thread 0 0 1 rfl rfl).1 2

theorem api_completion_covers_async_write (value : BitVec 8) (rf : RF) :
    (graph value rf).completionSW 1 3 :=
  (graph value rf).asynchronous_completion_sw 1 3 writeEvent finishEvent
    thread 0 0 1 launch rfl rfl rfl rfl rfl rfl

theorem observer_follows_api_completion (value : BitVec 8) (rf : RF) :
    (graph value rf).completionSW 3 4 :=
  (graph value rf).boundary_observer_completion_sw 3 4 finishEvent (readEvent value)
    launch observedAddress rfl rfl rfl rfl rfl ⟨readOperation value,rfl⟩

theorem api_flush_preserves_virtual_alias_visibility
    (value : BitVec 8) (rf : RF)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    (graph value rf).wgmmaAwareCause barriers mbarriers byte 1 4 := by
  let g := graph value rf
  apply g.asynchronous_cause_to_observer barriers mbarriers byte 1 3 4
    writeAddress observedAddress .async
  · exact ⟨rfl,writeOperation,writeAccess,rfl,Or.inr rfl,rfl,by decide,by decide⟩
  · exact ⟨rfl,readOperation value,readAccess value,rfl,Or.inl rfl,rfl,
      (by change 1024 ≤ 1024; decide),(by change 1024 < 1025; decide)⟩
  · exact ⟨writeOperation,rfl,rfl⟩
  · exact ⟨readOperation value,rfl,rfl⟩
  · exact api_completion_covers_async_write value rf
  · exact observer_follows_api_completion value rf

theorem actual_memory_events (value : BitVec 8) (rf : RF) (id : Nat)
    (op : MemoryOperation (BitVec 8)) (h : (graph value rf).memory? id = some op) :
    (id = 1 ∧ op = writeOperation) ∨ (id = 4 ∧ op = readOperation value) := by
  rcases id with _ | (_ | (_ | (_ | (_ | id)))) <;>
    simp_all [ExecutionGraph.memory?,ExecutionGraph.event?,graph,
      writeEvent,finishEvent,readEvent,Event.memory?]

theorem virtual_overlap_has_same_event (value : BitVec 8) (rf : RF) (x y : Nat)
    (h : (graph value rf).toByteGraph.virtualOverlap x y) : x = y := by
  obtain ⟨mx,my,ax,ay,hx,hy,hax,hay,address,ha,hb⟩ := h
  rcases actual_memory_events value rf x mx hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases actual_memory_events value rf y my hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · simp [writeOperation,readOperation] at hax hay
    subst ax
    subst ay
    have hlt := ha.2.2
    have hge := hb.2.1
    change address.offset.toNat < 0 + 16 at hlt
    change 1024 ≤ address.offset.toNat at hge
    omega
  · simp [writeOperation,readOperation] at hax hay
    subst ax
    subst ay
    have hge := ha.2.1
    have hlt := hb.2.2
    change 1024 ≤ address.offset.toNat at hge
    change address.offset.toNat < 0 + 16 at hlt
    omega
  · rfl

theorem no_data_race (value : BitVec 8) (rf : RF)
    (cause : PhysicalByte → Rel Nat) (x y : Nat) :
    ¬ (graph value rf).toByteGraph.dataRace (graph value rf).po cause x y := by
  rintro ⟨_,hconf,rest⟩
  exact hconf.1 (virtual_overlap_has_same_event value rf x y hconf.2.1)

theorem no_mixed_race (value : BitVec 8) (rf : RF)
    (cause : PhysicalByte → Rel Nat) :
    (graph value rf).toByteGraph.noMixedSizeRace (graph value rf).po cause := by
  intro x y h
  exact False.elim (no_data_race value rf cause x y h)

theorem observer_is_untainted (value : BitVec 8) (rf : RF)
    (cause : PhysicalByte → Rel Nat) :
    ¬ (graph value rf).toByteGraph.tainted (graph value rf).po cause 4 byte := by
  rintro (⟨w,v,hw,hrace,huniform⟩ | ⟨w,z,v,u,hw,hz,hrace,huniform⟩)
  · exact no_data_race value rf cause 4 w hrace
  · exact no_data_race value rf cause w z hrace

theorem only_async_copy_writes (value : BitVec 8) (rf : RF) (id : Nat) (b : PhysicalByte)
    (v : BitVec 8) (h : (graph value rf).toByteGraph.writes id b v) : id = 1 := by
  obtain ⟨op,hop,access,ha,rest⟩ := h
  rcases actual_memory_events value rf id op hop with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · cases ha

theorem async_copy_write_value_is_unique (value : BitVec 8) (rf : RF) (v : BitVec 8)
    (h : (graph value rf).toByteGraph.writes 1 byte v) : v = 7 := by
  obtain ⟨op,hop,access,ha,address,hat,hl⟩ := h
  have hop' : op = writeOperation := Option.some.inj hop.symm
  subst op
  have ha' : access = writeAccess := Option.some.inj ha.symm
  subst access
  unfold MemoryAccess.atAddress at hat
  split at hat <;> simp_all [writeAccess]

/-- This is a consequence of the memory laws for an API-ordered read.
It is not an assumed observer payload or a full-Consistent kernel theorem. -/
theorem observer_value_comes_from_completed_async_write
    (value : BitVec 8) (rf : RF)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (haxioms : (graph value rf).toByteGraph.MemoryAxioms (graph value rf).po
      ((graph value rf).wgmmaAwareCause barriers mbarriers)) : value = 7 := by
  let g := graph value rf
  let cause := g.wgmmaAwareCause barriers mbarriers
  have laws := haxioms (no_mixed_race value rf cause)
  have hread : g.toByteGraph.reads 4 byte value :=
    ⟨readOperation value,rfl,readAccess value,rfl,
      observedAddress,rfl,rfl⟩
  have hwrite : g.toByteGraph.writes 1 byte 7 :=
    ⟨writeOperation,rfl,writeAccess,rfl,writeAddress,rfl,rfl⟩
  apply ByteGraph.observer_value_of_latest g.toByteGraph g.po cause
    laws.sources laws.values laws.writeBeforeRead 4 1 byte value 7 hread
    (observer_is_untainted value rf cause) hwrite
    (async_copy_write_value_is_unique value rf)
    (api_flush_preserves_virtual_alias_visibility value rf barriers mbarriers)
  intro source hexists
  cases source with
  | initial => exact Or.inr ⟨rfl,by decide,rfl,rfl⟩
  | event id =>
    obtain ⟨v,hv⟩ := hexists
    have hi := only_async_copy_writes value rf id byte v hv
    exact Or.inl (congrArg WriteSource.event hi)

end PTX.Tests.Completion
