import Mathlib.Data.Finset.Basic
import Common.Proof.Execution.State.Observer
import Common.Proof.Relations.ReadWriteRaceRules
import cutlass.Bug0001CpAsyncScale.TraceProof

namespace Cutlass.Bug0001CpAsyncScale
open PTX.Model
set_option maxHeartbeats 600000

private theorem geometry_threadCoords_eq :
    geometry.threadCoords = [coord 0, coord 1, coord 2, coord 3] := by
  decide

private theorem thread_injective {t1 t2 : Tid} (h : thread t1 = thread t2) : t1 = t2 := by
  fin_cases t1 <;> fin_cases t2 <;>
    simp [thread, geometry, coord, LaunchGeometry.threadId, Coord3.linear] at h ⊢

private theorem thread_mem_geometry (t : Tid) : thread t ∈ geometry.threads := by
  fin_cases t <;> decide

private theorem thread_cta (t : Tid) : (thread t).cta = cta0 := by
  fin_cases t <;> decide

theorem access_atPhysical_iff {Byte : Type} (layout : Layout)
    (acc : MemoryAccess Byte) (byte : PhysicalByte) (v : Byte) :
    acc.atPhysical layout byte v ↔
      ∃ i : Fin acc.footprint.size,
        layout (acc.footprint.byteAt i) = some byte ∧ acc.payload i = v := by
  constructor
  · rintro ⟨addr, hat, hlay⟩
    dsimp only [MemoryAccess.atAddress] at hat
    split_ifs at hat with hcon
    · obtain ⟨hsp, hlo, hhi⟩ := hcon
      let i : Fin acc.footprint.size := ⟨addr.offset.toNat - acc.footprint.base.toNat, by omega⟩
      have hba : acc.footprint.byteAt i = addr := by
        rcases addr with ⟨sp, off⟩
        dsimp only at hsp hlo hhi
        simp only [Footprint.byteAt, i]
        have heq : BitVec.ofNat 64 (acc.footprint.base.toNat + (off.toNat - acc.footprint.base.toNat)) = off := by
          apply BitVec.eq_of_toNat_eq
          have hnob := acc.footprint.noWrap
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        exact congrArg₂ ByteAddress.mk hsp.symm heq
      exact ⟨i, hba ▸ hlay, Option.some.inj hat⟩
  · rintro ⟨i, hlay, rfl⟩
    exact ⟨acc.footprint.byteAt i, MemoryAccess.atAddress_byteAt acc i, hlay⟩

theorem globalBytes4_atPhysical_iff (p : Params)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (buf : Buffer) (slot : Tid) (bs : Fin 4 → SymbolicByte)
    (byte : PhysicalByte) (b : SymbolicByte) :
    (globalAccessBytes4 p buf slot (noWrap buf) bs).atPhysical (memory p).layout byte b ↔
      ∃ i : Fin 4, byte = ⟨buf.alloc, 4 * slot.val + i.val⟩ ∧ b = bs i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hval⟩
    rw [globalBytes4_byte_resolves p noWrap disjoint buf slot bs i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, hval.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, globalBytes4_byte_resolves p noWrap disjoint buf slot bs i, rfl⟩

theorem sharedBytes4_atPhysical_iff (p : Params) (slot : Tid) (bs : Fin 4 → SymbolicByte)
    (byte : PhysicalByte) (b : SymbolicByte) :
    (sharedAccessBytes4 slot bs).atPhysical (memory p).layout byte b ↔
      ∃ i : Fin 4, byte = ⟨3, 4 * slot.val + i.val⟩ ∧ b = bs i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hval⟩
    rw [sharedBytes4_byte_resolves p slot bs i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, hval.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, sharedBytes4_byte_resolves p slot bs i, rfl⟩

theorem param64_atPhysical_iff (p : Params) (off : Nat) (hoff : off + 8 ≤ 24)
    (v : BitVec 64) (byte : PhysicalByte) (b : SymbolicByte) :
    (paramAccess64 off hoff v).atPhysical (memory p).layout byte b ↔
      ∃ i : Fin 8, byte = ⟨4, off + i.val⟩ ∧ b = integerBytes 8 v i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hval⟩
    rw [param64_byte_resolves p off hoff v i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, hval.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, param64_byte_resolves p off hoff v i, rfl⟩

-- Exact 56-event prefix layout for `fixedKernel` executions
def fixedPrefixEvents (p : Params) (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (prevVal : Tid → Word32) (cpBytes : Tid → Fin 4 → SymbolicByte) (readVal : Tid → Word32) :
    List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch, .boundary .kernelStart⟩] ++
    fixedThreadEventsLow p noWrap 0 (prevVal 0) (cpBytes 0) (readVal 0) ++
    fixedThreadEventsLow p noWrap 1 (prevVal 1) (cpBytes 1) (readVal 1) ++
    fixedThreadEventsHigh p noWrap 2 (prevVal 2) (readVal 2) ++
    fixedThreadEventsHigh p noWrap 3 (prevVal 3) (readVal 3) ++
    [⟨.boundary geometry.launch, .boundary .kernelEnd⟩]

theorem fixedPrefixEvents_length (p : Params) (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (prevVal : Tid → Word32) (cpBytes : Tid → Fin 4 → SymbolicByte) (readVal : Tid → Word32) :
    (fixedPrefixEvents p noWrap prevVal cpBytes readVal).length = 56 := by
  simp [fixedPrefixEvents, fixedThreadEventsLow, fixedThreadEventsHigh]

def fixedThreadBase : Tid → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 17
  | ⟨2, _⟩ => 33
  | ⟨3, _⟩ => 44

def ldPrevId (t : Tid) : Nat := fixedThreadBase t + 4
def stSmemId (t : Tid) : Nat := fixedThreadBase t + 5
def cpIssueId (t : Tid) : Nat := fixedThreadBase t + 6
def cpLoadId (t : Tid) : Nat := fixedThreadBase t + 7
def cpStoreId (t : Tid) : Nat := fixedThreadBase t + 8
def commitId (t : Tid) : Nat := fixedThreadBase t + 9
def waitId (t : Tid) : Nat := fixedThreadBase t + 10
def barArrId (t : Tid) : Nat := if t.val < 2 then fixedThreadBase t + 11 else fixedThreadBase t + 6
def barRetId (t : Tid) : Nat := if t.val < 2 then fixedThreadBase t + 12 else fixedThreadBase t + 7
def ldSmemId (t : Tid) : Nat := if t.val < 2 then fixedThreadBase t + 13 else fixedThreadBase t + 8
def stOutId (t : Tid) : Nat := if t.val < 2 then fixedThreadBase t + 14 else fixedThreadBase t + 9
def exitId (t : Tid) : Nat := if t.val < 2 then fixedThreadBase t + 15 else fixedThreadBase t + 10
def barInst (t : Tid) : Nat := if t.val < 2 then 25 else 17
def ldSmemInst (t : Tid) : Nat := if t.val < 2 then 29 else 21
def stOutInst (t : Tid) : Nat := if t.val < 2 then 34 else 26
def exitInst (t : Tid) : Nat := if t.val < 2 then 35 else 27

private theorem fixed_complete_events (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (s0 prevSmem : Fin 4 → Word32)
    (hpre : Pre p initial s0 prevSmem)
    (exec : ExecutionCandidate (fixedKernel p profile initial))
    (hcomp : exec.Complete) :
    ∃ (prevVal : Tid → Word32) (cpBytes : Tid → Fin 4 → SymbolicByte) (readVal : Tid → Word32),
      ∀ t : Tid, exec.threadEvents (coord t) =
        fixedThreadEvents p hpre.noWrap t (prevVal t) (cpBytes t) (readVal t) := by
  have hex : ∀ t : Tid,
      ∃ (pv : Word32) (cb : Fin 4 → SymbolicByte) (rv : Word32),
        exec.threadEvents (coord t) = fixedThreadEvents p hpre.noWrap t pv cb rv := by
    intro t
    obtain ⟨pv, cb, rv, _, _, _, hev⟩ :=
      fixed_run_backward p profile hpre.noWrap hpre.aligned hpre.disjoint t
        (exec.oracle (coord t)) (exec.steps (coord t)) (hcomp (coord t))
    exact ⟨pv, cb, rv, hev⟩
  choose prevVal cpBytes readVal hev using hex
  exact ⟨prevVal, cpBytes, readVal, hev⟩

private theorem graph_events_eq {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) :
    (w.graph (.single e)).events =
      fixedPrefixEvents p noWrap prevVal cpBytes readVal ++ e.observerEvents := by
  dsimp only [ConsistencyWitness.graph, ObservedExecution.toGraph, ObservedExecution.events,
    ExecutionCandidate.events, fixedKernel]
  rw [geometry_threadCoords_eq]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have h0 : e.execution.threadEvents (coord 0) = fixedThreadEventsLow p noWrap 0 (prevVal 0) (cpBytes 0) (readVal 0) :=
    hev 0
  have h1 : e.execution.threadEvents (coord 1) = fixedThreadEventsLow p noWrap 1 (prevVal 1) (cpBytes 1) (readVal 1) :=
    hev 1
  have h2 : e.execution.threadEvents (coord 2) = fixedThreadEventsHigh p noWrap 2 (prevVal 2) (readVal 2) :=
    hev 2
  have h3 : e.execution.threadEvents (coord 3) = fixedThreadEventsHigh p noWrap 3 (prevVal 3) (readVal 3) :=
    hev 3
  change ([⟨.boundary geometry.launch, .boundary .kernelStart⟩] ++
      (e.execution.threadEvents (coord 0) ++ (e.execution.threadEvents (coord 1) ++
      (e.execution.threadEvents (coord 2) ++ e.execution.threadEvents (coord 3)))) ++
      [⟨.boundary geometry.launch, .boundary .kernelEnd⟩]) ++ e.observerEvents = _
  rw [h0, h1, h2, h3]
  simp [fixedPrefixEvents, List.append_assoc]
  rfl

private theorem event_at_lt56 {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    {id : Nat} (hlt : id < 56) :
    (w.graph (.single e)).event? id =
      (fixedPrefixEvents p noWrap prevVal cpBytes readVal)[id]? := by
  simp only [ExecutionGraph.event?, graph_events_eq hev]
  rw [List.getElem?_append_left (by rw [fixedPrefixEvents_length]; exact hlt)]

private theorem event_at_ge56 {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    {id : Nat} (hge : 56 ≤ id) :
    (w.graph (.single e)).event? id = e.observerEvents[id - 56]? := by
  simp only [ExecutionGraph.event?, graph_events_eq hev]
  rw [List.getElem?_append_right (by rw [fixedPrefixEvents_length]; exact hge),
    fixedPrefixEvents_length]

private theorem event_observer_of_ge56 {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    {id : Nat} {ev : Event SymbolicByte}
    (hge : 56 ≤ id) (he : (w.graph (.single e)).event? id = some ev) :
    ∃ site ∈ e.domain.sites, ev = observerEvent geometry.launch site (e.observed site.physical) := by
  rw [event_at_ge56 hev hge] at he
  have hmem : ev ∈ e.observerEvents := List.mem_iff_getElem?.mpr ⟨id - 56, he⟩
  obtain ⟨site, hs, rfl⟩ := List.mem_map.mp hmem
  exact ⟨site, hs, rfl⟩

-- Specific event lookup lemmas
private theorem ev_ldPrev {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) :
    (w.graph (.single e)).event? (ldPrevId t) =
      some (loadGlobalEvent p t .prevSmem t (noWrap .prevSmem) 9 (prevVal t)) := by
  fin_cases t <;> (rw [event_at_lt56 hev (by decide)]; rfl)

private theorem ev_stSmem {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) :
    (w.graph (.single e)).event? (stSmemId t) =
      some (storeSharedEvent t t 13 (prevVal t)) := by
  fin_cases t <;> (rw [event_at_lt56 hev (by decide)]; rfl)

private theorem ev_cpIssue {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) (ht : t.val < 2) :
    (w.graph (.single e)).event? (cpIssueId t) = some (cpAsyncIssueEvent t 21) := by
  fin_cases t
  · rw [event_at_lt56 hev (by decide)]; rfl
  · rw [event_at_lt56 hev (by decide)]; rfl
  · simp at ht
  · simp at ht

private theorem ev_cpLoad {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) (ht : t.val < 2) :
    (w.graph (.single e)).event? (cpLoadId t) =
      some (cpAsyncLoadEvent p t .stage0 t (noWrap .stage0) 21 (cpBytes t)) := by
  fin_cases t
  · rw [event_at_lt56 hev (by decide)]; rfl
  · rw [event_at_lt56 hev (by decide)]; rfl
  · simp at ht
  · simp at ht

private theorem ev_cpStore {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) (ht : t.val < 2) :
    (w.graph (.single e)).event? (cpStoreId t) = some (cpAsyncStoreEvent t t 21 (cpBytes t)) := by
  fin_cases t
  · rw [event_at_lt56 hev (by decide)]; rfl
  · rw [event_at_lt56 hev (by decide)]; rfl
  · simp at ht
  · simp at ht

private theorem ev_commit {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) (ht : t.val < 2) :
    (w.graph (.single e)).event? (commitId t) = some (commitEvent t 22) := by
  fin_cases t
  · rw [event_at_lt56 hev (by decide)]; rfl
  · rw [event_at_lt56 hev (by decide)]; rfl
  · simp at ht
  · simp at ht

private theorem ev_wait {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) (ht : t.val < 2) :
    (w.graph (.single e)).event? (waitId t) = some (waitEvent t 23) := by
  fin_cases t
  · rw [event_at_lt56 hev (by decide)]; rfl
  · rw [event_at_lt56 hev (by decide)]; rfl
  · simp at ht
  · simp at ht

private theorem ev_barArr {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) :
    (w.graph (.single e)).event? (barArrId t) = some (barArriveEvent t (barInst t)) := by
  fin_cases t <;> (rw [event_at_lt56 hev (by decide)]; rfl)

private theorem ev_barRet {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) :
    (w.graph (.single e)).event? (barRetId t) = some (barReturnEvent t (barInst t)) := by
  fin_cases t <;> (rw [event_at_lt56 hev (by decide)]; rfl)

private theorem ev_ldSmem {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) :
    (w.graph (.single e)).event? (ldSmemId t) =
      some (loadSharedEvent t (peerTid t) (ldSmemInst t) (readVal t)) := by
  fin_cases t <;> (rw [event_at_lt56 hev (by decide)]; rfl)

private theorem ev_stOut {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) :
    (w.graph (.single e)).event? (stOutId t) =
      some (storeGlobalEvent p t .out (peerTid t) (noWrap .out) (stOutInst t) (readVal t)) := by
  fin_cases t <;> (rw [event_at_lt56 hev (by decide)]; rfl)

private theorem ev_exit {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) (t : Tid) :
    (w.graph (.single e)).event? (exitId t) = some (exitEvent t (exitInst t)) := by
  fin_cases t <;> (rw [event_at_lt56 hev (by decide)]; rfl)

private theorem ev_kernelEnd {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) :
    (w.graph (.single e)).event? 55 = some ⟨.boundary geometry.launch, .boundary .kernelEnd⟩ := by
  rw [event_at_lt56 hev (by decide)]; rfl

private theorem po_of_inst_lt {g : ExecutionGraph SymbolicByte} {x y : Nat}
    {ex ey : Event SymbolicByte} {px py : ProgramPoint}
    (hx : g.event? x = some ex) (hy : g.event? y = some ey)
    (hox : ex.origin = .program px) (hoy : ey.origin = .program py)
    (hth : px.thread = py.thread) (hlt : px.instruction < py.instruction) :
    g.po x y :=
  ⟨px, py,
    by simp [ExecutionGraph.programPoint, hx, hox, Event.programPoint, EventOrigin.programPoint],
    by simp [ExecutionGraph.programPoint, hy, hoy, Event.programPoint, EventOrigin.programPoint],
    ⟨hth, Or.inl hlt⟩⟩

-- Classification of barrier arrivals, commits, writes, and memory accesses
private theorem fixed_arrival_cases {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (id : Nat) (pt : ProgramPoint) (use : BarrierUse)
    (h : (w.graph (.single e)).barrierArrival? id = some (pt, use)) :
    ∃ t : Tid, id = barArrId t ∧ pt = ⟨thread t, barInst t, 0, 0⟩ ∧ use = ⟨0, none, true⟩ := by
  obtain ⟨ev, hev_id, horg, hkind⟩ := (w.graph (.single e)).arrival_info id pt use h
  by_cases hlt : id < 56
  · rw [event_at_lt56 hev hlt] at hev_id
    have ⟨k, hk⟩ : ∃ k : Fin 56, k.val = id := ⟨⟨id, hlt⟩, rfl⟩
    subst hk
    fin_cases k <;>
      simp [fixedPrefixEvents, fixedThreadEventsLow, fixedThreadEventsHigh,
        startEvent, paramEvent64, loadGlobalEvent, storeSharedEvent,
        cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent, waitEvent,
        barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent, exitEvent] at hev_id
    all_goals subst ev; simp [horg, hkind] at *
    · exact ⟨0, rfl, horg.symm, hkind.symm⟩
    · exact ⟨1, rfl, horg.symm, hkind.symm⟩
    · exact ⟨2, rfl, horg.symm, hkind.symm⟩
    · exact ⟨3, rfl, horg.symm, hkind.symm⟩
  · obtain ⟨site, _, rfl⟩ := event_observer_of_ge56 hev (Nat.le_of_not_lt hlt) hev_id
    simp [observerEvent] at horg

private theorem fixed_commit_cases {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (id : Nat) (h : (w.graph (.single e)).isCommit id .copy) :
    id = commitId 0 ∨ id = commitId 1 := by
  obtain ⟨ev, pt, hev_id, horg, hkind⟩ := h
  by_cases hlt : id < 56
  · rw [event_at_lt56 hev hlt] at hev_id
    have ⟨k, hk⟩ : ∃ k : Fin 56, k.val = id := ⟨⟨id, hlt⟩, rfl⟩
    subst hk
    fin_cases k <;>
      simp [fixedPrefixEvents, fixedThreadEventsLow, fixedThreadEventsHigh,
        startEvent, paramEvent64, loadGlobalEvent, storeSharedEvent,
        cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent, waitEvent,
        barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent, exitEvent] at hev_id
    all_goals subst ev; simp at hkind
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨site, _, rfl⟩ := event_observer_of_ge56 hev (Nat.le_of_not_lt hlt) hev_id
    simp [observerEvent] at horg

-- Single-generation CTA barrier synchronization across all 4 threads
private theorem fixed_barrier_sw {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) :
    ∀ u t : Tid, (w.graph (.single e)).barrierSW w.barriers (barArrId u) (barRetId t) := by
  let g := w.graph (.single e)
  have harrInfo : ∀ t : Tid, g.barrierArrival? (barArrId t) =
      some (⟨thread t, barInst t, 0, 0⟩, ⟨0, none, true⟩) := by
    intro t; simp [g, ExecutionGraph.barrierArrival?, ev_barArr hev t, barArriveEvent, Event.barrierArrival?]
  have hretInfo : ∀ t : Tid, g.barrierReturn? (barRetId t) =
      some (⟨thread t, barInst t, 1, 1⟩, ⟨0, none, true⟩) := by
    intro t; simp [g, ExecutionGraph.barrierReturn?, ev_barRet hev t, barReturnEvent, Event.barrierReturn?]
  have hretGen : ∀ t : Tid, w.barriers.generation (barRetId t) = w.barriers.generation (barArrId t) := by
    intro t
    obtain ⟨_, _, arr', harr', hgeq⟩ := hc.barriers.pairedReturn (barRetId t) _ _ (hretInfo t)
    obtain ⟨t', rfl, hpt, _⟩ := fixed_arrival_cases hev arr' _ _ harr'
    have ht : t' = t := thread_injective (congrArg ProgramPoint.thread hpt.symm)
    subst t'; exact hgeq.symm
  obtain ⟨tmin, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset Tid)
    (fun t => w.barriers.generation (barArrId t)) ⟨0, Finset.mem_univ _⟩
  have hgenEq : ∀ t : Tid, w.barriers.generation (barArrId t) = w.barriers.generation (barArrId tmin) := by
    intro t
    have hnotEx : ¬g.exitedBeforeGeneration w.barriers (thread t) 0 (w.barriers.generation (barArrId tmin)) := by
      rintro ⟨_, hall⟩
      have hlt := hall (barArrId t) _ _ (harrInfo t) rfl rfl
      have hle := hmin t (Finset.mem_univ t)
      omega
    obtain ⟨arr', harr', _⟩ := ExecutionGraph.nonexempt_thread_synchronizes g geometry w.barriers
      hc.barriers (barRetId tmin) _ _ (hretInfo tmin) rfl (thread t) (thread_mem_geometry t)
      (by rw [thread_cta, thread_cta]) (by simpa [hretGen] using hnotEx)
    obtain ⟨pt', use', ha', hpt', _, hgeq⟩ := harr'
    obtain ⟨t', rfl, rfl, _⟩ := fixed_arrival_cases hev arr' pt' use' ha'
    have ht : t' = t := thread_injective hpt'
    subst t'
    simpa [hretGen] using hgeq
  intro u t
  exact ⟨barArriveEvent u (barInst u), barReturnEvent t (barInst t),
    ⟨thread u, barInst u, 0, 0⟩, ⟨thread t, barInst t, 1, 1⟩,
    ⟨0, none, true⟩, ⟨0, none, true⟩,
    ev_barArr hev u, ev_barRet hev t, rfl, rfl, rfl, rfl,
    by rw [thread_cta, thread_cta], rfl,
    by rw [hretGen t, hgenEq u, hgenEq t]⟩

-- cp.async group completion and issue ordering for threads 0 and 1
private theorem fixed_cpAsync_copyGroupCompletion {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (t : Tid) (ht : t.val < 2) :
    (w.graph (.single e)).copyGroupCompletionOrder (cpStoreId t) (waitId t) := by
  let g := w.graph (.single e)
  have his : g.asyncIssue? (cpIssueId t) =
      some (⟨thread t, 21, 0, 0⟩, ⟨⟨thread t, 21, 0⟩, .group .copy⟩) := by
    simp [g, ExecutionGraph.asyncIssue?, ev_cpIssue hev t ht, cpAsyncIssueEvent]
  have hwt : g.asyncWait? (waitId t) = some (⟨thread t, 23, 0, 0⟩, ⟨.copy, 0, .full⟩) := by
    simp [g, ExecutionGraph.asyncWait?, ev_wait hev t ht, waitEvent]
  have hcm : g.isCommit (commitId t) .copy :=
    ⟨commitEvent t 22, ⟨thread t, 22, 0, 0⟩, ev_commit hev t ht, rfl, rfl⟩
  have hpo_ic : g.po (cpIssueId t) (commitId t) :=
    po_of_inst_lt (ev_cpIssue hev t ht) (ev_commit hev t ht) rfl rfl rfl (show 21 < 22 by decide)
  have hpo_cw : g.po (commitId t) (waitId t) :=
    po_of_inst_lt (ev_commit hev t ht) (ev_wait hev t ht) rfl rfl rfl (show 22 < 23 by decide)
  have hcommit_unique : ∀ c, g.isCommit c .copy → g.po c (commitId t) → False := by
    intro c hc hpo
    obtain ⟨pc, p2, hpc, hp2, hth, hord⟩ := hpo
    rcases fixed_commit_cases hev c hc with rfl | rfl
    · have hc0 := ev_commit (w := w) hev 0 (by decide)
      have hct := ev_commit (w := w) hev t ht
      simp [g, ExecutionGraph.programPoint, hc0, commitEvent, Event.programPoint, EventOrigin.programPoint] at hpc
      simp [g, ExecutionGraph.programPoint, hct, commitEvent, Event.programPoint, EventOrigin.programPoint] at hp2
      subst pc; subst p2
      have := thread_injective hth; subst this
      simp at hord
    · have hc1 := ev_commit (w := w) hev 1 (by decide)
      have hct := ev_commit (w := w) hev t ht
      simp [g, ExecutionGraph.programPoint, hc1, commitEvent, Event.programPoint, EventOrigin.programPoint] at hpc
      simp [g, ExecutionGraph.programPoint, hct, commitEvent, Event.programPoint, EventOrigin.programPoint] at hp2
      subst pc; subst p2
      have := thread_injective hth; subst this
      simp at hord
  have hfc : g.firstCommit .copy (cpIssueId t) (commitId t) :=
    ⟨hcm, hpo_ic, fun ⟨m, hm, _, hmc⟩ => hcommit_unique m hm hmc⟩
  have hcb_zero : g.commitsBefore .copy (commitId t) = 0 := by
    classical
    unfold ExecutionGraph.commitsBefore
    apply List.length_eq_zero_iff.mpr
    rw [List.filter_eq_nil_iff]
    intro c _
    simp only [decide_eq_true_eq, not_and]
    intro hc hpo
    exact hcommit_unique c hc hpo
  have hcb_pos : 0 < g.commitsBefore .copy (waitId t) := by
    classical
    unfold ExecutionGraph.commitsBefore
    have hlt_len : commitId t < g.events.length := by
      have hge : 56 ≤ g.events.length := by
        rw [graph_events_eq hev, List.length_append, fixedPrefixEvents_length]; omega
      fin_cases t <;> first | omega | (dsimp [commitId, fixedThreadBase]; omega)
    have hmem : commitId t ∈ (List.range g.events.length).filter
        (fun c => decide (g.isCommit c .copy ∧ g.po c (waitId t))) := by
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hlt_len, hcm, hpo_cw⟩
    exact List.length_pos_of_mem hmem
  have hreq : g.requiredGroup (cpIssueId t) (waitId t) :=
    ⟨⟨thread t, 21, 0, 0⟩, ⟨⟨thread t, 21, 0⟩, .group .copy⟩,
      ⟨thread t, 23, 0, 0⟩, ⟨.copy, 0, .full⟩, commitId t,
      his, hwt, rfl, hfc, hpo_cw, by dsimp only; omega⟩
  have heff : g.asyncEffectOf (cpIssueId t) (cpStoreId t) :=
    ⟨⟨thread t, 21, 0, 0⟩, ⟨⟨thread t, 21, 0⟩, .group .copy⟩, cpAsyncStoreEvent t t 21 (cpBytes t),
      his, ev_cpStore hev t ht, rfl⟩
  have hmem_st : g.memory? (cpStoreId t) =
      some ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some (sharedAccessBytes4 t (cpBytes t))⟩ := by
    simp [g, ExecutionGraph.memory?, ev_cpStore hev t ht, cpAsyncStoreEvent, Event.memory?]
  exact ⟨⟨cpIssueId t, ⟨thread t, 23, 0, 0⟩, ⟨.copy, 0, .full⟩, _, hreq, heff, hwt, hmem_st, Or.inl rfl⟩,
    ⟨thread t, 23, 0, 0⟩, ⟨.copy, 0, .full⟩, hwt, rfl⟩

private theorem fixed_cpAsync_copyIssueOrder {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (t : Tid) (ht : t.val < 2) :
    (w.graph (.single e)).copyIssueOrder (cpIssueId t) (cpStoreId t) := by
  let g := w.graph (.single e)
  have his : g.asyncIssue? (cpIssueId t) =
      some (⟨thread t, 21, 0, 0⟩, ⟨⟨thread t, 21, 0⟩, .group .copy⟩) := by
    simp [g, ExecutionGraph.asyncIssue?, ev_cpIssue hev t ht, cpAsyncIssueEvent]
  have heff : g.asyncEffectOf (cpIssueId t) (cpStoreId t) :=
    ⟨⟨thread t, 21, 0, 0⟩, ⟨⟨thread t, 21, 0⟩, .group .copy⟩, cpAsyncStoreEvent t t 21 (cpBytes t),
      his, ev_cpStore hev t ht, rfl⟩
  refine ⟨⟨heff, ?_, ⟨thread t, 21, 0, 0⟩, ⟨⟨thread t, 21, 0⟩, .group .copy⟩, his, by intro h; cases h⟩,
    ⟨thread t, 21, 0, 0⟩, ⟨⟨thread t, 21, 0⟩, .group .copy⟩, his, rfl⟩
  simp [g, ExecutionGraph.memory?, ev_cpStore hev t ht, cpAsyncStoreEvent, Event.memory?]

-- Four causal publication chains in `w.cause (.single e)`
private theorem cause_stSmem_to_cpStore {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (t : Tid) (ht : t.val < 2) (i : Fin 4) :
    w.cause (.single e) ⟨3, 4 * t.val + i.val⟩ (stSmemId t) (cpStoreId t) := by
  let g := w.graph (.single e)
  let addr : ByteAddress := (sharedAccessU32 t (prevVal t)).footprint.byteAt i
  have hlay : g.layoutAt (stSmemId t) addr = some ⟨3, 4 * t.val + i.val⟩ :=
    sharedBytes4_byte_resolves p t (integerBytes 4 (prevVal t)) i
  have hlay2 : g.layoutAt (cpStoreId t) addr = some ⟨3, 4 * t.val + i.val⟩ :=
    sharedBytes4_byte_resolves p t (integerBytes 4 (prevVal t)) i
  have hacc1 : g.accessesAddress (stSmemId t) addr ⟨3, 4 * t.val + i.val⟩ :=
    ⟨hlay, _, sharedAccessU32 t (prevVal t),
      by simp [g, ExecutionGraph.memory?, ev_stSmem hev t, storeSharedEvent, Event.memory?]; rfl,
      Or.inr rfl, Footprint.at_mem (sharedAccessU32 t (prevVal t)).footprint i⟩
  have hacc2 : g.accessesAddress (cpStoreId t) addr ⟨3, 4 * t.val + i.val⟩ :=
    ⟨hlay2, _, sharedAccessBytes4 t (cpBytes t),
      by simp [g, ExecutionGraph.memory?, ev_cpStore hev t ht, cpAsyncStoreEvent, Event.memory?]; rfl,
      Or.inr rfl, Footprint.at_mem (sharedAccessBytes4 t (cpBytes t)).footprint i⟩
  have hp1 : g.memoryProxy (stSmemId t) .generic :=
    ⟨_, by simp [g, ExecutionGraph.memory?, ev_stSmem hev t, storeSharedEvent, Event.memory?]; rfl, rfl⟩
  have hp2 : g.memoryProxy (cpStoreId t) .generic :=
    ⟨_, by simp [g, ExecutionGraph.memory?, ev_cpStore hev t ht, cpAsyncStoreEvent, Event.memory?]; rfl, rfl⟩
  have hpo : g.po (stSmemId t) (cpIssueId t) :=
    po_of_inst_lt (ev_stSmem hev t) (ev_cpIssue hev t ht) rfl rfl rfl (show 13 < 21 by decide)
  have hbase : g.copyBaseCausality w.barriers (stSmemId t) (cpStoreId t) :=
    Rel.tc_trans (g.po_into_copy_base w.barriers hpo)
      (g.copy_order_into_copy_base w.barriers (Or.inl (fixed_cpAsync_copyIssueOrder hev t ht)))
  have hcc : g.copyCause w.barriers ⟨3, 4 * t.val + i.val⟩ (stSmemId t) (cpStoreId t) :=
    g.generic_cause_for_base (g.copyBaseCausality w.barriers) ⟨3, 4 * t.val + i.val⟩
      (stSmemId t) (cpStoreId t) addr hacc1 hacc2 hp1 hp2 hbase
  exact g.copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers _
    (g.copy_cause_subset_copy_aware_cause w.barriers w.mbarriers _ hcc)

private theorem cause_cpStore_to_ldSmem {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (t : Tid) (ht : t.val < 2) (i : Fin 4) :
    w.cause (.single e) ⟨3, 4 * t.val + i.val⟩ (cpStoreId t) (ldSmemId (peerTid t)) := by
  let g := w.graph (.single e)
  let addr : ByteAddress := (sharedAccessBytes4 t (cpBytes t)).footprint.byteAt i
  have hlay1 : g.layoutAt (cpStoreId t) addr = some ⟨3, 4 * t.val + i.val⟩ :=
    sharedBytes4_byte_resolves p t (cpBytes t) i
  have hlay2 : g.layoutAt (ldSmemId (peerTid t)) addr = some ⟨3, 4 * t.val + i.val⟩ :=
    sharedBytes4_byte_resolves p t (cpBytes t) i
  have hacc1 : g.accessesAddress (cpStoreId t) addr ⟨3, 4 * t.val + i.val⟩ :=
    ⟨hlay1, _, sharedAccessBytes4 t (cpBytes t),
      by simp [g, ExecutionGraph.memory?, ev_cpStore hev t ht, cpAsyncStoreEvent, Event.memory?]; rfl,
      Or.inr rfl, Footprint.at_mem (sharedAccessBytes4 t (cpBytes t)).footprint i⟩
  have hacc2 : g.accessesAddress (ldSmemId (peerTid t)) addr ⟨3, 4 * t.val + i.val⟩ := by
    refine ⟨hlay2, _, sharedAccessU32 (peerTid (peerTid t)) (readVal (peerTid t)),
      by simp [g, ExecutionGraph.memory?, ev_ldSmem hev (peerTid t), loadSharedEvent, Event.memory?]; rfl,
      Or.inl rfl, ?_⟩
    rw [peerTid_involutive]; exact Footprint.at_mem (sharedAccessU32 t (readVal (peerTid t))).footprint i
  have hp1 : g.memoryProxy (cpStoreId t) .generic :=
    ⟨_, by simp [g, ExecutionGraph.memory?, ev_cpStore hev t ht, cpAsyncStoreEvent, Event.memory?]; rfl, rfl⟩
  have hp2 : g.memoryProxy (ldSmemId (peerTid t)) .generic :=
    ⟨_, by simp [g, ExecutionGraph.memory?, ev_ldSmem hev (peerTid t), loadSharedEvent, Event.memory?]; rfl, rfl⟩
  have hpo1 : g.po (waitId t) (barArrId t) :=
    po_of_inst_lt (ev_wait hev t ht) (ev_barArr hev t) rfl rfl rfl (by fin_cases t <;> first | decide | (simp at ht))
  have hpo2 : g.po (barRetId (peerTid t)) (ldSmemId (peerTid t)) :=
    po_of_inst_lt (ev_barRet hev (peerTid t)) (ev_ldSmem hev (peerTid t)) rfl rfl rfl
      (by fin_cases t <;> first | decide | (simp at ht))
  have hcc : g.copyCause w.barriers ⟨3, 4 * t.val + i.val⟩ (cpStoreId t) (ldSmemId (peerTid t)) :=
    g.copy_cause_after_cta_barrier w.barriers ⟨3, 4 * t.val + i.val⟩
      (cpStoreId t) (waitId t) (barArrId t) (barRetId (peerTid t)) (ldSmemId (peerTid t)) addr
      hacc1 hacc2 hp1 hp2 (fixed_cpAsync_copyGroupCompletion hev t ht) hpo1
      (fixed_barrier_sw hc hev t (peerTid t)) hpo2
  exact g.copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers _
    (g.copy_cause_subset_copy_aware_cause w.barriers w.mbarriers _ hcc)

private theorem cause_stSmem_to_ldSmem {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (t : Tid) (i : Fin 4) :
    w.cause (.single e) ⟨3, 4 * t.val + i.val⟩ (stSmemId t) (ldSmemId (peerTid t)) := by
  let g := w.graph (.single e)
  let addr : ByteAddress := (sharedAccessU32 t (prevVal t)).footprint.byteAt i
  have hlay1 : g.layoutAt (stSmemId t) addr = some ⟨3, 4 * t.val + i.val⟩ :=
    sharedBytes4_byte_resolves p t (integerBytes 4 (prevVal t)) i
  have hlay2 : g.layoutAt (ldSmemId (peerTid t)) addr = some ⟨3, 4 * t.val + i.val⟩ :=
    sharedBytes4_byte_resolves p t (integerBytes 4 (prevVal t)) i
  have hacc1 : g.accessesAddress (stSmemId t) addr ⟨3, 4 * t.val + i.val⟩ :=
    ⟨hlay1, _, sharedAccessU32 t (prevVal t),
      by simp [g, ExecutionGraph.memory?, ev_stSmem hev t, storeSharedEvent, Event.memory?]; rfl,
      Or.inr rfl, Footprint.at_mem (sharedAccessU32 t (prevVal t)).footprint i⟩
  have hacc2 : g.accessesAddress (ldSmemId (peerTid t)) addr ⟨3, 4 * t.val + i.val⟩ := by
    refine ⟨hlay2, _, sharedAccessU32 (peerTid (peerTid t)) (readVal (peerTid t)),
      by simp [g, ExecutionGraph.memory?, ev_ldSmem hev (peerTid t), loadSharedEvent, Event.memory?]; rfl,
      Or.inl rfl, ?_⟩
    rw [peerTid_involutive]; exact Footprint.at_mem (sharedAccessU32 t (readVal (peerTid t))).footprint i
  have hp1 : g.memoryProxy (stSmemId t) .generic :=
    ⟨_, by simp [g, ExecutionGraph.memory?, ev_stSmem hev t, storeSharedEvent, Event.memory?]; rfl, rfl⟩
  have hp2 : g.memoryProxy (ldSmemId (peerTid t)) .generic :=
    ⟨_, by simp [g, ExecutionGraph.memory?, ev_ldSmem hev (peerTid t), loadSharedEvent, Event.memory?]; rfl, rfl⟩
  have hpo1 : g.po (stSmemId t) (barArrId t) :=
    po_of_inst_lt (ev_stSmem hev t) (ev_barArr hev t) rfl rfl rfl (by fin_cases t <;> decide)
  have hpo2 : g.po (barRetId (peerTid t)) (ldSmemId (peerTid t)) :=
    po_of_inst_lt (ev_barRet hev (peerTid t)) (ev_ldSmem hev (peerTid t)) rfl rfl rfl
      (by fin_cases t <;> decide)
  have hbase : g.ordinaryBaseCausality w.barriers (stSmemId t) (ldSmemId (peerTid t)) :=
    Rel.tc_trans (Rel.TC.edge (Or.inl hpo1))
      (Rel.tc_trans (Rel.TC.edge (Or.inr (Or.inr (Or.inl (fixed_barrier_sw hc hev t (peerTid t))))))
        (Rel.TC.edge (Or.inl hpo2)))
  have hoc : g.ordinaryCause w.barriers ⟨3, 4 * t.val + i.val⟩ (stSmemId t) (ldSmemId (peerTid t)) :=
    g.generic_cause_for_base (g.ordinaryBaseCausality w.barriers) ⟨3, 4 * t.val + i.val⟩
      (stSmemId t) (ldSmemId (peerTid t)) addr hacc1 hacc2 hp1 hp2 hbase
  exact g.copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers _
    (g.ordinary_cause_subset_copy_aware_cause w.barriers w.mbarriers _ hoc)

private theorem cause_stOut_to_observer {p : Params} {profile : MachineProfile}
    {initial : InitialMemory}
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (t : Tid) (i : Fin 4) (obsId : Nat) (site : GlobalObservationSite)
    (hs : site ∈ e.domain.sites)
    (hobs : (w.graph (.single e)).event? obsId = some (observerEvent geometry.launch site (e.observed site.physical)))
    (hphys : site.physical = ⟨2, 4 * (peerTid t).val + i.val⟩) :
    w.cause (.single e) ⟨2, 4 * (peerTid t).val + i.val⟩ (stOutId t) obsId := by
  let g := w.graph (.single e)
  have hpo : g.po (stOutId t) (exitId t) :=
    po_of_inst_lt (ev_stOut hev t) (ev_exit hev t) rfl rfl rfl (by fin_cases t <;> decide)
  have hm : g.memory? (stOutId t) = some
      ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none,
        some (globalAccessU32 p .out (peerTid t) (noWrap .out) (readVal t))⟩ := by
    simp [g, ExecutionGraph.memory?, ev_stOut hev t, storeGlobalEvent, Event.memory?]
  have hr : g.memory? obsId = some
      ⟨.observer geometry.launch, .load, ⟨.relaxed, some .sys, .generic⟩,
        some ⟨singletonFootprint site.address, fun _ => e.observed site.physical⟩, none⟩ := by
    simp [g, ExecutionGraph.memory?, hobs, observerEvent, Event.memory?]
  let waddr := (globalAccessU32 p .out (peerTid t) (noWrap .out) (readVal t)).footprint.byteAt i
  have hlayW : g.layoutAt (stOutId t) waddr = some site.physical := by
    rw [hphys]
    exact globalBytes4_byte_resolves p noWrap disjoint .out (peerTid t) (integerBytes 4 (readVal t)) i
  have hwaddr : g.accessesAddress (stOutId t) waddr site.physical :=
    ⟨hlayW, _, _, hm, Or.inr rfl,
      Footprint.at_mem (globalAccessU32 p .out (peerTid t) (noWrap .out) (readVal t)).footprint i⟩
  have hraddr : g.accessesAddress obsId site.address site.physical :=
    ⟨e.domain.resolved site hs, _, ⟨singletonFootprint site.address, fun _ => e.observed site.physical⟩,
      hr, Or.inl rfl, by simp [singletonFootprint, Footprint.contains]⟩
  have hdone : g.completionSW (exitId t) 55 :=
    Or.inl ⟨_, _, ⟨thread t, exitInst t, 0, 0⟩, geometry.launch, ev_exit hev t, ev_kernelEnd hev,
      rfl, rfl, rfl, rfl, LaunchGeometry.threadId_launch geometry (coord t)⟩
  have hobsSW : g.completionSW 55 obsId :=
    Or.inr (Or.inl ⟨_, _, geometry.launch, site.address, ev_kernelEnd hev, hobs, rfl, rfl, rfl, ⟨_, rfl⟩⟩)
  have hord := g.completion_cause_from_exit w.barriers site.physical (stOutId t) (exitId t) 55 obsId
    waddr site.address .generic .generic hwaddr hraddr ⟨_, hm, rfl⟩ ⟨_, hr, rfl⟩
    (by decide) hpo hdone hobsSW
  have hres : w.cause (.single e) site.physical (stOutId t) obsId :=
    g.copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers site.physical
      (g.ordinary_cause_subset_copy_aware_cause w.barriers w.mbarriers site.physical hord)
  rwa [hphys] at hres

-- Exact classification of all writes in `g`
private theorem fixed_writes_cases {p : Params} {profile : MachineProfile}
    {initial : InitialMemory}
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes id byte v) :
    (∃ (t : Tid) (i : Fin 4), id = stSmemId t ∧ byte = ⟨3, 4 * t.val + i.val⟩ ∧ v = integerBytes 4 (prevVal t) i) ∨
    (∃ (t : Tid) (ht : t.val < 2) (i : Fin 4), id = cpStoreId t ∧ byte = ⟨3, 4 * t.val + i.val⟩ ∧ v = cpBytes t i) ∨
    (∃ (t : Tid) (i : Fin 4), id = stOutId t ∧ byte = ⟨2, 4 * (peerTid t).val + i.val⟩ ∧ v = integerBytes 4 (readVal t) i) := by
  obtain ⟨op, hop, acc, hacc, hat⟩ := hw
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
  cases hev_id : (w.graph (.single e)).event? id with
  | none => simp [hev_id] at hop
  | some ev =>
    rw [hev_id] at hop; dsimp only [Option.bind_some] at hop
    by_cases hlt : id < 56
    · rw [event_at_lt56 hev hlt] at hev_id
      have ⟨k, hk⟩ : ∃ k : Fin 56, k.val = id := ⟨⟨id, hlt⟩, rfl⟩
      subst hk
      fin_cases k <;>
        simp [fixedPrefixEvents, fixedThreadEventsLow, fixedThreadEventsHigh,
          startEvent, paramEvent64, loadGlobalEvent, storeSharedEvent,
          cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent, waitEvent,
          barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent, exitEvent] at hev_id
      all_goals subst ev; simp [Event.memory?] at hop
      all_goals subst op; simp at hacc
      all_goals subst acc
      · obtain ⟨i, hb, hv⟩ := (sharedBytes4_atPhysical_iff p 0 _ byte v).mp hat
        exact Or.inl ⟨0, i, rfl, hb, hv⟩
      · obtain ⟨i, hb, hv⟩ := (sharedBytes4_atPhysical_iff p 0 _ byte v).mp hat
        exact Or.inr (Or.inl ⟨0, by decide, i, rfl, hb, hv⟩)
      · obtain ⟨i, hb, hv⟩ := (globalBytes4_atPhysical_iff p noWrap disjoint .out (peerTid 0) _ byte v).mp hat
        exact Or.inr (Or.inr ⟨0, i, rfl, hb, hv⟩)
      · obtain ⟨i, hb, hv⟩ := (sharedBytes4_atPhysical_iff p 1 _ byte v).mp hat
        exact Or.inl ⟨1, i, rfl, hb, hv⟩
      · obtain ⟨i, hb, hv⟩ := (sharedBytes4_atPhysical_iff p 1 _ byte v).mp hat
        exact Or.inr (Or.inl ⟨1, by decide, i, rfl, hb, hv⟩)
      · obtain ⟨i, hb, hv⟩ := (globalBytes4_atPhysical_iff p noWrap disjoint .out (peerTid 1) _ byte v).mp hat
        exact Or.inr (Or.inr ⟨1, i, rfl, hb, hv⟩)
      · obtain ⟨i, hb, hv⟩ := (sharedBytes4_atPhysical_iff p 2 _ byte v).mp hat
        exact Or.inl ⟨2, i, rfl, hb, hv⟩
      · obtain ⟨i, hb, hv⟩ := (globalBytes4_atPhysical_iff p noWrap disjoint .out (peerTid 2) _ byte v).mp hat
        exact Or.inr (Or.inr ⟨2, i, rfl, hb, hv⟩)
      · obtain ⟨i, hb, hv⟩ := (sharedBytes4_atPhysical_iff p 3 _ byte v).mp hat
        exact Or.inl ⟨3, i, rfl, hb, hv⟩
      · obtain ⟨i, hb, hv⟩ := (globalBytes4_atPhysical_iff p noWrap disjoint .out (peerTid 3) _ byte v).mp hat
        exact Or.inr (Or.inr ⟨3, i, rfl, hb, hv⟩)
    · obtain ⟨site, _, rfl⟩ := event_observer_of_ge56 hev (Nat.le_of_not_lt hlt) hev_id
      simp [observerEvent, Event.memory?] at hop; subst op; simp at hacc

-- Exact classification of all reads on alloc 2 (`out`) and alloc 3 (`smem`)
private theorem fixed_reads_alloc3 {p : Params} {profile : MachineProfile}
    {initial : InitialMemory}
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (id : Nat) (t : Tid) (i : Fin 4) (v : SymbolicByte)
    (hr : (w.graph (.single e)).toByteGraph.reads id ⟨3, 4 * t.val + i.val⟩ v) :
    id = ldSmemId (peerTid t) := by
  obtain ⟨op, hop, acc, hacc_r, hat⟩ := hr
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
  cases hev_id : (w.graph (.single e)).event? id with
  | none => simp [hev_id] at hop
  | some ev =>
    rw [hev_id] at hop; dsimp only [Option.bind_some] at hop
    by_cases hlt : id < 56
    · rw [event_at_lt56 hev hlt] at hev_id
      have ⟨k, hk⟩ : ∃ k : Fin 56, k.val = id := ⟨⟨id, hlt⟩, rfl⟩
      subst hk
      fin_cases k <;>
        simp [fixedPrefixEvents, fixedThreadEventsLow, fixedThreadEventsHigh,
          startEvent, paramEvent64, loadGlobalEvent, storeSharedEvent,
          cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent, waitEvent,
          barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent, exitEvent] at hev_id
      all_goals subst ev; simp [Event.memory?] at hop
      all_goals subst op; simp at hacc_r
      all_goals subst acc
      all_goals simp only [globalAccessU32, sharedAccessU32] at hat
      all_goals first
        | (obtain ⟨_, hb, _⟩ := (param64_atPhysical_iff p _ _ _ _ _).mp hat; simp at hb)
        | (obtain ⟨j, hb, _⟩ := (sharedBytes4_atPhysical_iff p _ _ _ _).mp hat
           have hoff := congrArg PhysicalByte.offset hb
           fin_cases t <;> simp [peerTid, ldSmemId, fixedThreadBase] at hoff ⊢ <;> omega)
        | (obtain ⟨_, hb, _⟩ := (globalBytes4_atPhysical_iff p noWrap disjoint _ _ _ _ _).mp hat; simp [Buffer.alloc] at hb)
    · obtain ⟨site, hs, rfl⟩ := event_observer_of_ge56 hev (Nat.le_of_not_lt hlt) hev_id
      simp [observerEvent, Event.memory?] at hop; subst op; simp at hacc_r; subst acc
      obtain ⟨dev, hdev⟩ := e.domain.global site hs
      rw [access_atPhysical_iff] at hat
      obtain ⟨k, hlay, _⟩ := hat
      have hk0 : k.val = 0 := by have hk := k.isLt; simp [singletonFootprint] at hk; omega
      have hba : (singletonFootprint site.address).byteAt k = site.address := by
        rcases site.address with ⟨sp, off⟩
        simp [singletonFootprint, Footprint.byteAt, hk0]
      rw [hba] at hlay
      change (memory p).layout site.address = some ⟨3, 4 * t.val + i.val⟩ at hlay
      cases haddr : site.address with
      | mk sp off =>
        rw [haddr] at hdev hlay
        dsimp only at hdev; subst hdev
        cases dev with
        | zero =>
          simp only [memory] at hlay
          split_ifs at hlay <;> simp at hlay
        | succ _ => simp [memory] at hlay

private theorem fixed_reads_alloc2 {p : Params} {profile : MachineProfile}
    {initial : InitialMemory}
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (id : Nat) (t : Tid) (i : Fin 4) (v : SymbolicByte)
    (hr : (w.graph (.single e)).toByteGraph.reads id ⟨2, 4 * (peerTid t).val + i.val⟩ v) :
    ∃ site ∈ e.domain.sites,
      (w.graph (.single e)).event? id = some (observerEvent geometry.launch site (e.observed site.physical)) ∧
      site.physical = ⟨2, 4 * (peerTid t).val + i.val⟩ := by
  obtain ⟨op, hop, acc, hacc_r, hat⟩ := hr
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
  cases hev_id : (w.graph (.single e)).event? id with
  | none => simp [hev_id] at hop
  | some ev =>
    rw [hev_id] at hop; dsimp only [Option.bind_some] at hop
    by_cases hlt : id < 56
    · rw [event_at_lt56 hev hlt] at hev_id
      have ⟨k, hk⟩ : ∃ k : Fin 56, k.val = id := ⟨⟨id, hlt⟩, rfl⟩
      subst hk
      fin_cases k <;>
        simp [fixedPrefixEvents, fixedThreadEventsLow, fixedThreadEventsHigh,
          startEvent, paramEvent64, loadGlobalEvent, storeSharedEvent,
          cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent, waitEvent,
          barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent, exitEvent] at hev_id
      all_goals subst ev; simp [Event.memory?] at hop
      all_goals subst op; simp at hacc_r
      all_goals subst acc
      all_goals simp only [globalAccessU32, sharedAccessU32] at hat
      all_goals first
        | (obtain ⟨_, hb, _⟩ := (param64_atPhysical_iff p _ _ _ _ _).mp hat; simp at hb)
        | (obtain ⟨_, hb, _⟩ := (sharedBytes4_atPhysical_iff p _ _ _ _).mp hat; simp at hb)
        | (obtain ⟨_, hb, _⟩ := (globalBytes4_atPhysical_iff p noWrap disjoint _ _ _ _ _).mp hat; simp [Buffer.alloc] at hb)
    · obtain ⟨site, hs, rfl⟩ := event_observer_of_ge56 hev (Nat.le_of_not_lt hlt) hev_id
      simp [observerEvent, Event.memory?] at hop; subst op; simp at hacc_r; subst acc
      have hres := e.domain.resolved site hs
      dsimp only [fixedKernel] at hres
      rw [access_atPhysical_iff] at hat
      obtain ⟨k, hlay, _⟩ := hat
      have hk0 : k.val = 0 := by have hk := k.isLt; simp [singletonFootprint] at hk; omega
      have hba : (singletonFootprint site.address).byteAt k = site.address := by
        rcases site.address with ⟨sp, off⟩
        simp [singletonFootprint, Footprint.byteAt, hk0]
      rw [hba] at hlay
      change (memory p).layout site.address = some ⟨2, 4 * (peerTid t).val + i.val⟩ at hlay
      rw [hres] at hlay
      exact ⟨site, hs, rfl, Option.some.inj hlay⟩

-- Global data-race freedom (and therefore mixed-size race freedom)
private theorem fixed_no_dataRace {p : Params} {profile : MachineProfile}
    {initial : InitialMemory}
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (x y : Nat) (hrace : (w.graph (.single e)).toByteGraph.dataRace (w.graph (.single e)).po (w.cause (.single e)) x y) :
    False := by
  obtain ⟨byte, ⟨hne, _, hconf⟩, hnot1, hnot2, _⟩ := hrace
  have handleWR : ∀ (wId rId : Nat) (vw vr : SymbolicByte),
      (w.graph (.single e)).toByteGraph.writes wId byte vw →
      (w.graph (.single e)).toByteGraph.reads rId byte vr →
      ¬ w.cause (.single e) byte wId rId → False := by
    intro wId rId vw vr hww hrr hnc
    rcases fixed_writes_cases noWrap disjoint hev wId byte vw hww with
      ⟨t, i, rfl, rfl, _⟩ | ⟨t, ht, i, rfl, rfl, _⟩ | ⟨t, i, rfl, rfl, _⟩
    · have := fixed_reads_alloc3 noWrap disjoint hev rId t i vr hrr
      subst this; exact hnc (cause_stSmem_to_ldSmem hc hev t i)
    · have := fixed_reads_alloc3 noWrap disjoint hev rId t i vr hrr
      subst this; exact hnc (cause_cpStore_to_ldSmem hc hev t ht i)
    · obtain ⟨site, hs, hobs, hphys⟩ := fixed_reads_alloc2 noWrap disjoint hev rId t i vr hrr
      exact hnc (cause_stOut_to_observer noWrap disjoint hev t i rId site hs hobs hphys)
  have handleWW : ∀ (w1 w2 : Nat) (v1 v2 : SymbolicByte),
      w1 ≠ w2 →
      (w.graph (.single e)).toByteGraph.writes w1 byte v1 →
      (w.graph (.single e)).toByteGraph.writes w2 byte v2 →
      ¬ w.cause (.single e) byte w1 w2 →
      ¬ w.cause (.single e) byte w2 w1 → False := by
    intro w1 w2 v1 v2 hne' hw1 hw2 hnc1 hnc2
    rcases fixed_writes_cases noWrap disjoint hev w1 byte v1 hw1 with
      ⟨t, i, rfl, rfl, _⟩ | ⟨t, ht, i, rfl, rfl, _⟩ | ⟨t, i, rfl, rfl, _⟩
    · rcases fixed_writes_cases noWrap disjoint hev w2 ⟨3, 4 * t.val + i.val⟩ v2 hw2 with
        ⟨u, j, rfl, hb, _⟩ | ⟨u, hu, j, rfl, hb, _⟩ | ⟨_, _, _, hb, _⟩
      · have hoff : 4 * t.val + i.val = 4 * u.val + j.val := congrArg PhysicalByte.offset hb
        have htu : t = u := Fin.ext (by have := i.isLt; have := j.isLt; omega)
        subst htu; exact hne' rfl
      · have hoff : 4 * t.val + i.val = 4 * u.val + j.val := congrArg PhysicalByte.offset hb
        have htu : t = u := Fin.ext (by have := i.isLt; have := j.isLt; omega)
        subst htu; exact hnc1 (cause_stSmem_to_cpStore hev t hu i)
      · simp at hb
    · rcases fixed_writes_cases noWrap disjoint hev w2 ⟨3, 4 * t.val + i.val⟩ v2 hw2 with
        ⟨u, j, rfl, hb, _⟩ | ⟨u, _, j, rfl, hb, _⟩ | ⟨_, _, _, hb, _⟩
      · have hoff : 4 * t.val + i.val = 4 * u.val + j.val := congrArg PhysicalByte.offset hb
        have htu : t = u := Fin.ext (by have := i.isLt; have := j.isLt; omega)
        subst htu; exact hnc2 (cause_stSmem_to_cpStore hev t ht i)
      · have hoff : 4 * t.val + i.val = 4 * u.val + j.val := congrArg PhysicalByte.offset hb
        have htu : t = u := Fin.ext (by have := i.isLt; have := j.isLt; omega)
        subst htu; exact hne' rfl
      · simp at hb
    · rcases fixed_writes_cases noWrap disjoint hev w2 ⟨2, 4 * (peerTid t).val + i.val⟩ v2 hw2 with
        ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨u, j, rfl, hb, _⟩
      · simp at hb
      · simp at hb
      · have hoff : 4 * (peerTid t).val + i.val = 4 * (peerTid u).val + j.val := congrArg PhysicalByte.offset hb
        have hpu : peerTid t = peerTid u := Fin.ext (by have := i.isLt; have := j.isLt; omega)
        have htu : t = u := by rw [← peerTid_involutive t, ← peerTid_involutive u, hpu]
        subst htu; exact hne' rfl
  rcases hconf with ⟨⟨vw, hwx⟩, ⟨vr, hry⟩ | ⟨vw2, hwy⟩⟩ | ⟨⟨vr, hrx⟩, ⟨vw, hwy⟩⟩
  · exact handleWR x y vw vr hwx hry hnot1
  · exact handleWW x y vw vw2 hne hwx hwy hnot1 hnot2
  · exact handleWR y x vw vr hwy hrx hnot2

private theorem fixed_noMixedSizeRace {p : Params} {profile : MachineProfile}
    {initial : InitialMemory}
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t)) :
    (w.graph (.single e)).toByteGraph.noMixedSizeRace (w.graph (.single e)).po (w.cause (.single e)) := by
  intro x y hr _
  exact False.elim (fixed_no_dataRace noWrap disjoint hc hev x y hr)

-- Helper: any untainted read on an unwritten physical byte observes `initial byte`
private theorem read_unwritten_eq_initial {p : Params} {profile : MachineProfile}
    {initial : InitialMemory}
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    {prevVal : Tid → Word32} {cpBytes : Tid → Fin 4 → SymbolicByte} {readVal : Tid → Word32}
    (hev : ∀ t : Tid, e.execution.threadEvents (coord t) =
      fixedThreadEvents p noWrap t (prevVal t) (cpBytes t) (readVal t))
    (laws : (w.graph (.single e)).toByteGraph.EnabledMemoryLaws (w.graph (.single e)).po (w.cause (.single e)))
    (rid : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hread : (w.graph (.single e)).toByteGraph.reads rid byte v)
    (hnowr : ∀ wid vw, ¬ (w.graph (.single e)).toByteGraph.writes wid byte vw) :
    v = initial byte := by
  let g := w.graph (.single e)
  have hunt : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid byte := by
    rintro (⟨w', _, _, hrace, _⟩ | ⟨w1, w2, _, _, _, _, hrace, _⟩)
    · exact fixed_no_dataRace noWrap disjoint hc hev rid w' hrace
    · exact fixed_no_dataRace noWrap disjoint hc hev w1 w2 hrace
  obtain ⟨src, hsrc_ex, hrf⟩ := laws.sources rid byte ⟨v, hread⟩ hunt
  cases src with
  | initial => exact (laws.values rid byte .initial v hread hunt hrf.1).symm
  | event wid =>
    obtain ⟨vw, hww⟩ := hsrc_ex
    exact False.elim (hnowr wid vw hww)

/-- Universal functional correctness of `fixedKernel` (`BUG-0001` after PR #3816):
for every valid disjoint non-wrapping parameter tuple `(stage0, prevSmem, out)`, arbitrary
total initial memory, and arbitrary 32-bit scale words `(s0, prevSmem)`, every `Consistent`,
`Complete` execution computes `out[0..1] = s0[0..1]` and preserves `out[2..3] = prevSmem[2..3]`. -/
theorem fixed_universal_correctness (p : Params) (initial : InitialMemory)
    (s0 prevSmem : Fin 4 → Word32) (hpre : Pre p initial s0 prevSmem)
    (profile : MachineProfile) (e : ObservedExecution (fixedKernel p profile initial))
    (hcons : Consistent e) (hcomp : e.execution.Complete) :
    Post s0 prevSmem e.observe := by
  obtain ⟨w, hc⟩ := Consistent.context_witness hcons
  obtain ⟨prevVal, cpBytes, readVal, hev⟩ :=
    fixed_complete_events p profile initial s0 prevSmem hpre e.execution hcomp
  let g := w.graph (.single e)
  have hnoRace := fun x y => fixed_no_dataRace hpre.noWrap hpre.disjoint hc hev x y
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.noWrap hpre.disjoint hc hev)
  have huntainted : ∀ rid byte, ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid byte := by
    intro rid byte
    rintro (⟨w', _, _, hrace, _⟩ | ⟨w1, w2, _, _, _, _, hrace, _⟩)
    · exact hnoRace rid w' hrace
    · exact hnoRace w1 w2 hrace
  -- 1. `prevVal t = prevSmem t` (alloc 1 is read-only)
  have hprevEq : ∀ t : Tid, prevVal t = prevSmem t := by
    intro t
    apply integerBytes_injective 4
    intro i
    have hread : g.toByteGraph.reads (ldPrevId t) ⟨1, 4 * t.val + i.val⟩ (integerBytes 4 (prevVal t) i) := by
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, ev_ldPrev hev t, loadGlobalEvent, Event.memory?]; rfl,
        _, rfl, ?_⟩
      change (globalAccessU32 p .prevSmem t (hpre.noWrap .prevSmem) (prevVal t)).atPhysical (memory p).layout _ _
      rw [globalAccessU32, globalBytes4_atPhysical_iff p hpre.noWrap hpre.disjoint]
      exact ⟨i, rfl, rfl⟩
    have hnowr : ∀ wid vw, ¬ g.toByteGraph.writes wid ⟨1, 4 * t.val + i.val⟩ vw := by
      intro wid vw hww
      rcases fixed_writes_cases hpre.noWrap hpre.disjoint hev wid _ vw hww with
        ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
    have hinit := read_unwritten_eq_initial hpre.noWrap hpre.disjoint hc hev laws
      (ldPrevId t) ⟨1, 4 * t.val + i.val⟩ (integerBytes 4 (prevVal t) i) hread hnowr
    exact hinit.trans (hpre.prevSmemBytes t i)
  -- 2. For `t < 2`, `cpBytes t i = integerBytes 4 (s0 t) i` (alloc 0 is read-only)
  have hcpEq : ∀ (t : Tid) (ht : t.val < 2) (i : Fin 4), cpBytes t i = integerBytes 4 (s0 t) i := by
    intro t ht i
    have hread : g.toByteGraph.reads (cpLoadId t) ⟨0, 4 * t.val + i.val⟩ (cpBytes t i) := by
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, ev_cpLoad hev t ht, cpAsyncLoadEvent, Event.memory?]; rfl,
        _, rfl, ?_⟩
      change (globalAccessBytes4 p .stage0 t (hpre.noWrap .stage0) (cpBytes t)).atPhysical (memory p).layout _ _
      rw [globalBytes4_atPhysical_iff p hpre.noWrap hpre.disjoint]
      exact ⟨i, rfl, rfl⟩
    have hnowr : ∀ wid vw, ¬ g.toByteGraph.writes wid ⟨0, 4 * t.val + i.val⟩ vw := by
      intro wid vw hww
      rcases fixed_writes_cases hpre.noWrap hpre.disjoint hev wid _ vw hww with
        ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
    have hinit := read_unwritten_eq_initial hpre.noWrap hpre.disjoint hc hev laws
      (cpLoadId t) ⟨0, 4 * t.val + i.val⟩ (cpBytes t i) hread hnowr
    exact hinit.trans (hpre.stage0Bytes t i)
  -- 3. `readVal (peerTid t) = expectedOut s0 prevSmem t` (from shared memory alloc 3)
  have hreadEq : ∀ t : Tid, readVal (peerTid t) = expectedOut s0 prevSmem t := by
    intro t
    apply integerBytes_injective 4
    intro i
    let byte : PhysicalByte := ⟨3, 4 * t.val + i.val⟩
    have hread : g.toByteGraph.reads (ldSmemId (peerTid t)) byte (integerBytes 4 (readVal (peerTid t)) i) := by
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, ev_ldSmem hev (peerTid t), loadSharedEvent, Event.memory?]; rfl,
        _, rfl, ?_⟩
      change (sharedAccessU32 (peerTid (peerTid t)) (readVal (peerTid t))).atPhysical (memory p).layout _ _
      rw [peerTid_involutive, sharedAccessU32, sharedBytes4_atPhysical_iff]
      exact ⟨i, rfl, rfl⟩
    by_cases ht : t.val < 2
    · have hwriteCp : g.toByteGraph.writes (cpStoreId t) byte (cpBytes t i) := by
        refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, ev_cpStore hev t ht, cpAsyncStoreEvent, Event.memory?]; rfl,
          _, rfl, ?_⟩
        change (sharedAccessBytes4 t (cpBytes t)).atPhysical (memory p).layout _ _
        rw [sharedBytes4_atPhysical_iff]; exact ⟨i, rfl, rfl⟩
      have hwriteSt : g.toByteGraph.writes (stSmemId t) byte (integerBytes 4 (prevVal t) i) := by
        refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, ev_stSmem hev t, storeSharedEvent, Event.memory?]; rfl,
          _, rfl, ?_⟩
        change (sharedAccessU32 t (prevVal t)).atPhysical (memory p).layout _ _
        rw [sharedAccessU32, sharedBytes4_atPhysical_iff]; exact ⟨i, rfl, rfl⟩
      have hco_st_cp : g.toByteGraph.co byte (.event (stSmemId t)) (.event (cpStoreId t)) :=
        laws.coherence (stSmemId t) (cpStoreId t) byte _ _ hwriteSt hwriteCp
          (cause_stSmem_to_cpStore hev t ht i)
      have hlatest : ∀ src, g.toByteGraph.sourceExists byte src →
          src = .event (cpStoreId t) ∨ g.toByteGraph.co byte src (.event (cpStoreId t)) := by
        intro src hsrc
        cases src with
        | initial => exact Or.inr (laws.coherenceStructure.2.2.2 byte (cpStoreId t) _ hwriteCp)
        | event other =>
          obtain ⟨vw, hww⟩ := hsrc
          rcases fixed_writes_cases hpre.noWrap hpre.disjoint hev other byte vw hww with
            ⟨u, j, rfl, hb, _⟩ | ⟨u, _, j, rfl, hb, _⟩ | ⟨_, _, _, hb, _⟩
          · have hoff : 4 * t.val + i.val = 4 * u.val + j.val := congrArg PhysicalByte.offset hb
            have htu : t = u := Fin.ext (by have := i.isLt; have := j.isLt; omega)
            subst htu; exact Or.inr hco_st_cp
          · have hoff : 4 * t.val + i.val = 4 * u.val + j.val := congrArg PhysicalByte.offset hb
            have htu : t = u := Fin.ext (by have := i.isLt; have := j.isLt; omega)
            subst htu; exact Or.inl rfl
          · simp [byte] at hb
      have hcpVal : ∀ written, g.toByteGraph.writes (cpStoreId t) byte written → written = cpBytes t i := by
        intro written hww
        rcases fixed_writes_cases hpre.noWrap hpre.disjoint hev (cpStoreId t) byte written hww with
          ⟨u, _, hne, _, _⟩ | ⟨u, _, j, _, hb, hv⟩ | ⟨u, _, hne, _, _⟩
        · exfalso; fin_cases t <;> fin_cases u <;> first | omega | simp [cpStoreId, stSmemId, fixedThreadBase] at hne
        · have hoff : 4 * t.val + i.val = 4 * u.val + j.val := congrArg PhysicalByte.offset hb
          have htu : t = u := Fin.ext (by have := i.isLt; have := j.isLt; omega)
          subst htu
          have hij : i = j := Fin.ext (by omega)
          subst hij; exact hv
        · exfalso; fin_cases t <;> fin_cases u <;> first | omega | simp [cpStoreId, stOutId, fixedThreadBase] at hne
      have hv := ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause (.single e))
        laws.sources laws.values laws.writeBeforeRead (ldSmemId (peerTid t)) (cpStoreId t) byte
        (integerBytes 4 (readVal (peerTid t)) i) (cpBytes t i)
        hread (huntainted _ _) hwriteCp hcpVal (cause_cpStore_to_ldSmem hc hev t ht i) hlatest
      rw [hv, hcpEq t ht i, expectedOut, if_pos ht]
    · have hwriteSt : g.toByteGraph.writes (stSmemId t) byte (integerBytes 4 (prevVal t) i) := by
        refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, ev_stSmem hev t, storeSharedEvent, Event.memory?]; rfl,
          _, rfl, ?_⟩
        change (sharedAccessU32 t (prevVal t)).atPhysical (memory p).layout _ _
        rw [sharedAccessU32, sharedBytes4_atPhysical_iff]; exact ⟨i, rfl, rfl⟩
      have hunique : ∀ other written, g.toByteGraph.writes other byte written →
          other = stSmemId t ∧ written = integerBytes 4 (prevVal t) i := by
        intro other written hww
        rcases fixed_writes_cases hpre.noWrap hpre.disjoint hev other byte written hww with
          ⟨u, j, rfl, hb, hv⟩ | ⟨u, hu, j, _, hb, _⟩ | ⟨_, _, _, hb, _⟩
        · have hoff : 4 * t.val + i.val = 4 * u.val + j.val := congrArg PhysicalByte.offset hb
          have htu : t = u := Fin.ext (by have := i.isLt; have := j.isLt; omega)
          subst htu
          have hij : i = j := Fin.ext (by omega)
          subst hij; exact ⟨rfl, hv⟩
        · have hoff : 4 * t.val + i.val = 4 * u.val + j.val := congrArg PhysicalByte.offset hb
          have htu : t = u := Fin.ext (by have := i.isLt; have := j.isLt; omega)
          subst htu; exact absurd hu ht
        · simp [byte] at hb
      have hlatest : ∀ src, g.toByteGraph.sourceExists byte src →
          src = .event (stSmemId t) ∨ g.toByteGraph.co byte src (.event (stSmemId t)) := by
        intro src hsrc
        cases src with
        | initial => exact Or.inr (laws.coherenceStructure.2.2.2 byte (stSmemId t) _ hwriteSt)
        | event other =>
          obtain ⟨vw, hww⟩ := hsrc
          exact Or.inl (congrArg WriteSource.event (hunique other vw hww).1)
      have hv := ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause (.single e))
        laws.sources laws.values laws.writeBeforeRead (ldSmemId (peerTid t)) (stSmemId t) byte
        (integerBytes 4 (readVal (peerTid t)) i) (integerBytes 4 (prevVal t) i)
        hread (huntainted _ _) hwriteSt (fun written h => (hunique _ written h).2)
        (cause_stSmem_to_ldSmem hc hev t i) hlatest
      rw [hv, hprevEq t, expectedOut, if_neg ht]
  -- 4. Final global observation on `out` (alloc 2)
  intro t i
  let u : Tid := peerTid t
  have hpu : peerTid u = t := peerTid_involutive t
  let byte : PhysicalByte := ⟨2, 4 * t.val + i.val⟩
  let addr : ByteAddress := ⟨.global 0, BitVec.ofNat 64 (p.base .out + (4 * t.val + i.val))⟩
  have hlay : (memory p).layout addr = some byte :=
    memory_global_buffer p hpre.noWrap hpre.disjoint .out (4 * t.val + i.val)
      (by have := t.isLt; have := i.isLt; omega)
  have hcover := e.domain.covers geometry.launch.device addr.offset byte hlay
  obtain ⟨site, hs, hphys⟩ := List.mem_map.mp hcover
  have hmem_obs : observerEvent geometry.launch site (e.observed site.physical) ∈ e.observerEvents :=
    List.mem_map.mpr ⟨site, hs, rfl⟩
  have hmem_g : observerEvent geometry.launch site (e.observed site.physical) ∈ g.events := by
    rw [graph_events_eq hev]; exact List.mem_append_right _ hmem_obs
  obtain ⟨rid, her⟩ := List.mem_iff_getElem?.mp hmem_g
  change g.event? rid = some (observerEvent geometry.launch site (e.observed site.physical)) at her
  obtain ⟨op_r, acc_r, hm_r, hreadSlot, hphysRead⟩ := e.observer_reads_site site hs
  have hread : g.toByteGraph.reads rid byte (e.observed byte) := by
    refine ⟨op_r, ?_, acc_r, hreadSlot, ?_⟩
    · simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her, Option.bind_some]; exact hm_r
    · change acc_r.atPhysical (memory p).layout byte (e.observed byte); rw [← hphys]; exact hphysRead
  have hwrite : g.toByteGraph.writes (stOutId u) byte (integerBytes 4 (readVal u) i) := by
    refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, ev_stOut hev u, storeGlobalEvent, Event.memory?]; rfl,
      _, rfl, ?_⟩
    change (globalAccessU32 p .out (peerTid u) (hpre.noWrap .out) (readVal u)).atPhysical (memory p).layout _ _
    rw [hpu, globalAccessU32, globalBytes4_atPhysical_iff p hpre.noWrap hpre.disjoint]
    exact ⟨i, rfl, rfl⟩
  have hunique : ∀ other written, g.toByteGraph.writes other byte written →
      other = stOutId u ∧ written = integerBytes 4 (readVal u) i := by
    intro other written hww
    rcases fixed_writes_cases hpre.noWrap hpre.disjoint hev other byte written hww with
      ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨v', j, rfl, hb, hv⟩
    · simp [byte] at hb
    · simp [byte] at hb
    · have hoff : 4 * t.val + i.val = 4 * (peerTid v').val + j.val := congrArg PhysicalByte.offset hb
      have hpv : t = peerTid v' := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      have hvu : v' = u := by rw [← peerTid_involutive v', ← hpv]
      subst hvu
      have hij : i = j := Fin.ext (by omega)
      subst hij; exact ⟨rfl, hv⟩
  have hlatest : ∀ src, g.toByteGraph.sourceExists byte src →
      src = .event (stOutId u) ∨ g.toByteGraph.co byte src (.event (stOutId u)) := by
    intro src hsrc
    cases src with
    | initial => exact Or.inr (laws.coherenceStructure.2.2.2 byte (stOutId u) _ hwrite)
    | event other =>
      obtain ⟨vw, hww⟩ := hsrc
      exact Or.inl (congrArg WriteSource.event (hunique other vw hww).1)
  have hvis : w.cause (.single e) byte (stOutId u) rid := by
    have hc0 := cause_stOut_to_observer hpre.noWrap hpre.disjoint hev u i rid site hs her
      (by rw [hpu]; exact hphys)
    simpa [byte, hpu] using hc0
  have hv := ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause (.single e))
    laws.sources laws.values laws.writeBeforeRead rid (stOutId u) byte (e.observed byte)
    (integerBytes 4 (readVal u) i)
    hread (huntainted _ _) hwrite (fun written h => (hunique _ written h).2) hvis hlatest
  have hobsEq := (e.observe_allocated geometry.launch.device addr.offset byte hlay).trans hv
  rw [hreadEq t] at hobsEq
  exact hobsEq

#print axioms fixed_universal_correctness

end Cutlass.Bug0001CpAsyncScale
