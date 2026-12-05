import Kernels.AmpereTiledMatmul.WitnessCopyPayloadProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def ReadEvents (property : Event SymbolicByte → MemoryAccess SymbolicByte → Prop)
    (events : List (Event SymbolicByte)) : Prop:=
  ∀ event operation access,event∈events → event.memory?=some operation →
    operation.read=some access → property event access

theorem read_events_append (property : Event SymbolicByte → MemoryAccess SymbolicByte → Prop)
    (first second : List (Event SymbolicByte)) :
    ReadEvents property (first++second) ↔ ReadEvents property first ∧ ReadEvents property second := by
  constructor
  · intro all
    exact ⟨fun event op access member memory reading=>
      all event op access (List.mem_append_left _ member) memory reading,
      fun event op access member memory reading=>
      all event op access (List.mem_append_right _ member) memory reading⟩
  · rintro ⟨left,right⟩ event op access member memory reading
    rcases List.mem_append.mp member with member|member
    · exact left event op access member memory reading
    · exact right event op access member memory reading

/-- Exact positive ldmatrix read record or an initialized input byte access.
A proof inventory only; no consistency constraint is replaced. -/
def PositiveReadAt (p : Params) (c : ActiveInput p)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte) : Prop:=
  InputByteRead p c.initial access ∨
  ∃ slice : Fin (p.k.toNat/16),
    (∃ component : Fin 8,
      event.origin=.program ⟨(geometry p).threadId c.thread,83+15*slice.val,component.val+1,component.val+1⟩ ∧
      access=aMatrixAccess p c slice component) ∨
    (∃ component : Fin 4,
      event.origin=.program ⟨(geometry p).threadId c.thread,84+15*slice.val,component.val+1,component.val+1⟩ ∧
      access=bMatrixAccess p c slice component)

theorem parameter_prefix_input_reads (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    ∀ count,count≤6 →
      ReadEvents (fun _ access=>InputByteRead p initial access) (parameterPrefix p thread (answers p) count).events := by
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
    intro event operation access member memory reading
    simp only [parameterPrefix,within,↓reduceDIte] at member
    change event∈(parameterPrefix p thread (answers p) count).events++[_] at member
    rcases List.mem_append.mp member with earlier|fresh
    · exact old event operation access earlier memory reading
    · simp only [List.mem_singleton] at fresh
      subst event;cases memory;cases reading
      exact parameter_input_byte p initial a b pre ⟨count,within⟩

theorem entry_positive_reads (p : Params) (c : ActiveInput p) :
    ReadEvents (PositiveReadAt p c) (entry p c.thread).events := by
  have t:=tile_address_prefix_frame p c.thread p.m p.n p.k (start p c.thread) 6 (by decide)
  have cp:=copy_pointer_prefix_frame p c.thread p.m p.n p.k p.a p.b (start p c.thread) 20 (by decide)
  have s:=shared_init_prefix_frame p c.thread p.m p.n p.k p.a p.b (start p c.thread) 29 (by decide)
  have events : (entry p c.thread).events=(start p c.thread).events:=
    s.2.2.2.2.trans (cp.2.2.2.2.trans t.2.2.2.2)
  rw [events]
  intro event operation access member memory reading
  exact Or.inl (parameter_prefix_input_reads p c.initial c.a c.b c.pre c.thread 6 (by decide)
    event operation access member memory reading)

theorem copy_positive_reads (p : Params) (c : ActiveInput p) (issuer : ThreadId) (clock : Nat)
    (read write : MemoryAccess SymbolicByte) (input : InputByteRead p c.initial read) :
    ReadEvents (PositiveReadAt p c) (cpAsyncEvents issuer clock (some read) write) := by
  intro event operation access member memory reading
  simp only [cpAsyncEvents,List.mem_append,List.mem_singleton] at member
  rcases member with (rfl|rfl)|rfl
  · cases memory
  · cases memory;cases reading;exact Or.inl input
  · cases memory;cases reading

theorem publication_positive_reads (p : Params) (c : ActiveInput p) (state : MachineState)
    (old : ReadEvents (PositiveReadAt p c) state.events) :
    ReadEvents (PositiveReadAt p c) (copyPublished p c.thread state).events := by
  rw [publication_actual_events]
  refine (read_events_append (PositiveReadAt p c) state.events _).mpr ⟨old,?_⟩
  intro event operation access member memory _
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl <;> cases memory

theorem a_matrix_positive_reads (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (state : MachineState) (clock : state.instruction=83+15*slice.val)
    (old : ReadEvents (PositiveReadAt p c) state.events) :
    ReadEvents (PositiveReadAt p c) ((aData p c slice).next state (geometry p) c.thread).events := by
  intro event operation access member memory reading
  rw [(aData p c slice).emitted_events] at member
  rcases List.mem_append.mp member with earlier|fresh
  · rcases List.mem_append.mp earlier with earlier|control
    · exact old event operation access earlier memory reading
    · simp only [List.mem_singleton] at control
      subst event;cases memory
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp fresh
    cases memory;cases reading
    apply Or.inr
    refine ⟨slice,Or.inl ⟨i,?_,rfl⟩⟩
    simp [aData,EventOrder.identity,clock,id]

theorem b_matrix_positive_reads (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (state : MachineState) (clock : state.instruction=84+15*slice.val)
    (old : ReadEvents (PositiveReadAt p c) state.events) :
    ReadEvents (PositiveReadAt p c) ((bData p c slice).next state (geometry p) c.thread).events := by
  intro event operation access member memory reading
  rw [(bData p c slice).emitted_events] at member
  rcases List.mem_append.mp member with earlier|fresh
  · rcases List.mem_append.mp earlier with earlier|control
    · exact old event operation access earlier memory reading
    · simp only [List.mem_singleton] at control
      subst event;cases memory
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp fresh
    cases memory;cases reading
    apply Or.inr
    refine ⟨slice,Or.inr ⟨i,?_,rfl⟩⟩
    simp [bData,EventOrder.identity,clock,id]

theorem mma_positive_reads (p : Params) (c : ActiveInput p) (data : MachineState.MmaData)
    (state : MachineState) (old : ReadEvents (PositiveReadAt p c) state.events) :
    ReadEvents (PositiveReadAt p c) (data.next state (geometry p) c.thread mmaInstruction).events := by
  rw [data.emitted_event]
  refine (read_events_append (PositiveReadAt p c) state.events _).mpr ⟨old,?_⟩
  intro event operation access member memory _
  simp only [List.mem_singleton] at member
  subst event;cases memory

theorem tail_positive_reads (p : Params) (c : ActiveInput p) (state : MachineState)
    (a b : BitVec 64) (counter : Word) (old : ReadEvents (PositiveReadAt p c) state.events) :
    ReadEvents (PositiveReadAt p c) (tailPrefix p c.thread state a b counter 4).events := by
  change ReadEvents (PositiveReadAt p c) (state.events++[_,_])
  refine (read_events_append (PositiveReadAt p c) state.events _).mpr ⟨old,?_⟩
  intro event operation access member memory _
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl <;> cases memory

#print axioms parameter_prefix_input_reads
#print axioms a_matrix_positive_reads
#print axioms b_matrix_positive_reads
end AmpereTiledMatmul.Witness
