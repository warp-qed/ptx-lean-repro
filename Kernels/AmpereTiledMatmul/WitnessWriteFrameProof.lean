import Kernels.AmpereTiledMatmul.WitnessRankedMemoryLawsProof
import Kernels.AmpereTiledMatmul.SharedWriteClassificationProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def NoMemoryWrites (s : MachineState) : Prop:=
  ∀ event operation access,event∈s.events → event.memory?=some operation →
    operation.write=some access → False

theorem no_writes_of_events_eq (before after : MachineState) (old : NoMemoryWrites before)
    (events : after.events=before.events) : NoMemoryWrites after := by
  intro event operation access member memory written
  rw [events] at member
  exact old event operation access member memory written

theorem parameter_prefix_no_writes (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤6 → NoMemoryWrites (parameterPrefix p thread answers count) := by
  intro count
  induction count with
  | zero=>
    intro _ event operation access member memory _
    change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at member
    simp only [List.mem_singleton] at member
    subst event;cases memory
  | succ count ih=>
    intro bound
    have within : count<6:=by omega
    have old:=ih (by omega)
    intro event operation access member memory written
    simp only [parameterPrefix,within,↓reduceDIte] at member
    change event∈(parameterPrefix p thread answers count).events++[_] at member
    rcases List.mem_append.mp member with earlier|fresh
    · exact old event operation access earlier memory written
    · simp only [List.mem_singleton] at fresh
      subst event;cases memory;cases written

theorem exit_no_writes (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (old : NoMemoryWrites state) :
    NoMemoryWrites (exitResult p thread state) := by
  intro event operation access member memory written
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with earlier|fresh
  · exact old event operation access earlier memory written
  · simp only [List.mem_singleton] at fresh
    subst event;cases memory

theorem entry_no_writes (p : Params) (thread : ThreadCoord (geometry p)) :
    NoMemoryWrites (entry p thread) := by
  have first:=parameter_prefix_no_writes p thread (answers p) 6 (by decide)
  have t:=tile_address_prefix_frame p thread p.m p.n p.k (start p thread) 6 (by decide)
  have c:=copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b (start p thread) 20 (by decide)
  have s:=shared_init_prefix_frame p thread p.m p.n p.k p.a p.b (start p thread) 29 (by decide)
  exact no_writes_of_events_eq (start p thread) (entry p thread) first
    (s.2.2.2.2.trans (c.2.2.2.2.trans t.2.2.2.2))

theorem inactive_final_no_writes (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (inactive : tileInactive p thread p.m p.n=true) :
    NoMemoryWrites (runState p profile thread tail 21) := by
  rw [actual_inactive_exit p profile thread tail inactive]
  apply exit_no_writes
  exact no_writes_of_events_eq (start p thread) _ (parameter_prefix_no_writes p thread (answers p) 6 (by decide))
    (dispatch_frame p thread p.m p.n (start p thread)).2.2.1

noncomputable def finalAccumulator (p : Params) (c : ActiveInput p) : Fin 4 → ℝ:=
  partialProduct p c.initial c.a c.b c.pre c.thread c.active (p.k.toNat/16)

/-- A derived inventory of actual write payloads/addresses, not a model rule. -/
def PositiveWriteAt (p : Params) (c : ActiveInput p)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte) : Prop:=
  (∃ (slice : Fin (p.k.toNat/16)) (isB : Bool),
    SharedCopyWriteAt p c.thread isB ((if isB then 79 else 78)+15*slice.val) event access) ∨
  (∃ i : Fin 4,
    event=⟨.program ⟨(geometry p).threadId c.thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
      .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,
        none,some (outputAccess p c (finalAccumulator p c) i)⟩⟩ ∧
    access=outputAccess p c (finalAccumulator p c) i)

def WritesIn (p : Params) (c : ActiveInput p) (state : MachineState) : Prop:=
  ∀ event operation access,event∈state.events → event.memory?=some operation →
    operation.write=some access → PositiveWriteAt p c event access

theorem writes_in_of_none (p : Params) (c : ActiveInput p) (state : MachineState)
    (old : NoMemoryWrites state) : WritesIn p c state := by
  intro event operation access member memory written
  exact False.elim (old event operation access member memory written)

theorem writes_in_of_events_eq (p : Params) (c : ActiveInput p) (before after : MachineState)
    (old : WritesIn p c before) (events : after.events=before.events) : WritesIn p c after := by
  intro event operation access member memory written
  rw [events] at member
  exact old event operation access member memory written

theorem observed_active_oracle (p : Params) (profile : MachineProfile) (c : ActiveInput p) :
    (observed p profile c.initial c.a c.b c.pre).execution.oracle c.thread=chosenOracle p c defaultTail := by
  have contextEq : (⟨c.initial,c.a,c.b,c.pre,c.thread,c.active⟩ : ActiveInput p)=c:=by cases c;rfl
  simp only [observed,execution,c.active,↓reduceDIte,contextEq]

theorem actual_k_writes (p : Params) (profile : MachineProfile) (c : ActiveInput p) :
    ∀ count,count≤p.k.toNat/16 →
      WritesIn p c (runState p profile c.thread (chosenOracle p c defaultTail) (75+15*count)) := by
  let e:=observed p profile c.initial c.a c.b c.pre
  have oracleEq:=observed_active_oracle p profile c
  intro count
  induction count with
  | zero=>
    intro _
    have reached : runState p profile c.thread (chosenOracle p c defaultTail) 75=entry p c.thread:=by
      unfold chosenOracle
      exact actual_entry p profile c.thread _ c.active
    simp only [Nat.mul_zero,Nat.add_zero,reached]
    exact writes_in_of_none p c (entry p c.thread) (entry_no_writes p c.thread)
  | succ count ih=>
    intro bound event operation access member memory written
    have before : count<p.k.toNat/16:=by omega
    obtain ⟨state,reached,boundary⟩:=actual_k_history p profile c defaultTail count (by omega)
    have reachedActual : runState p profile c.thread (e.execution.oracle c.thread) (75+15*count)=state:=by
      rw [oracleEq];exact reached
    have time : 75+15*(count+1)=75+15*count+15:=by omega
    have memberActual : event∈(runState p profile c.thread (e.execution.oracle c.thread)
        (75+15*count+15)).events:=by
      rw [oracleEq,← time];exact member
    have classified:=actual_iteration_write_classification p profile c.initial e
      (observed_complete p profile c.initial c.a c.b c.pre) c.thread (75+15*count) (inputs p)
      _ _ _ _ state reachedActual boundary.pc boundary.status boundary.registers
      (loop_active_before_tiles p.k count before) event operation access memberActual memory written
    rcases classified with earlier|copyA|copyB
    · apply ih (by omega) event operation access _ memory written
      rw [reached];exact earlier
    · apply Or.inl
      refine ⟨⟨count,before⟩,false,?_⟩
      have clock : state.instruction+2=78+15*count:=by rw [boundary.clock];omega
      simpa only [clock,Bool.false_eq_true,ite_false] using copyA
    · apply Or.inl
      refine ⟨⟨count,before⟩,true,?_⟩
      have clock : state.instruction+3=79+15*count:=by rw [boundary.clock];omega
      simpa only [clock,ite_true] using copyB

#print axioms entry_no_writes
#print axioms inactive_final_no_writes
#print axioms actual_k_writes
end AmpereTiledMatmul.Witness
