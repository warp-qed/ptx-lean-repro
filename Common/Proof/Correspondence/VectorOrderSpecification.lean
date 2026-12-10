import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FailIfNoProgress
import Common.Proof.Execution.Memory.VectorMemoryRules

namespace PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- A chronological enumeration lists the component executed at each position.
It is independent of event-list storage and of the model's rank representation. -/
abbrev ComponentSequence (size : Nat) := Equiv.Perm (Fin size)

namespace EventOrder

theorem rank_bijective {size : Nat} (order : EventOrder size) :
    Function.Bijective order.rank :=
  ⟨order.injective,Finite.surjective_of_injective order.injective⟩

noncomputable def chronological {size : Nat} (order : EventOrder size) :
    ComponentSequence size :=
  (Equiv.ofBijective order.rank order.rank_bijective).symm

@[simp] theorem rank_chronological {size : Nat} (order : EventOrder size)
    (position : Fin size) : order.rank (order.chronological position)=position :=
  (Equiv.ofBijective order.rank order.rank_bijective).apply_symm_apply position

@[simp] theorem chronological_rank {size : Nat} (order : EventOrder size)
    (component : Fin size) : order.chronological (order.rank component)=component :=
  (Equiv.ofBijective order.rank order.rank_bijective).symm_apply_apply component

/-- Every chronological permutation is representable, including size zero.
The component's rank is its position in the supplied chronological sequence. -/
def ofChronological {size : Nat} (sequence : ComponentSequence size) : EventOrder size :=
  ⟨sequence.symm,sequence.symm.injective⟩

theorem every_sequence_represented {size : Nat} (sequence : ComponentSequence size) :
    ∃ order : EventOrder size,∀ component,order.rank component=sequence.symm component :=
  ⟨ofChronological sequence,fun _=>rfl⟩

end EventOrder

namespace MachineState

/-- Change only the order answer. Ordinary load data answers at other query
positions and fixed host parameter bytes are not replaced by this operation. -/
def withEventOrder {size : Nat} (oracle : Oracle) (query : Nat)
    (order : EventOrder size) : Oracle :=
  fun position=>if position=query then .permutation size order else oracle position

@[simp] theorem readEventOrder_withEventOrder {size : Nat} (oracle : Oracle)
    (query : Nat) (order : EventOrder size) :
    readEventOrder (withEventOrder oracle query order) query size=.ok order := by
  simp [readEventOrder,withEventOrder]

theorem withEventOrder_preserves_other_queries {size : Nat} (oracle : Oracle)
    (query position : Nat) (order : EventOrder size) (other : position≠query) :
    withEventOrder oracle query order position=oracle position := by
  simp [withEventOrder,other]

theorem readLoadValue_withEventOrder_other {size : Nat} (environment : MemoryEnvironment)
    (thread : ThreadId) (oracle : Oracle) (query position : Nat)
    (order : EventOrder size) (space : AddressSpace) (raw : BitVec 64) (type : ScalarType)
    (other : position≠query) :
    readLoadValue environment thread (withEventOrder oracle query order) position space raw type=
      readLoadValue environment thread oracle position space raw type := by
  unfold readLoadValue
  simp only [readOracle,withEventOrder_preserves_other_queries oracle query position order other]

@[simp] theorem readLoadValue_withEventOrder_component {size : Nat}
    (environment : MemoryEnvironment) (thread : ThreadId) (oracle : Oracle)
    (query component : Nat) (order : EventOrder size) (space : AddressSpace)
    (raw : BitVec 64) (type : ScalarType) :
    readLoadValue environment thread (withEventOrder oracle query order)
      (query+1+component) space raw type=
    readLoadValue environment thread oracle (query+1+component) space raw type :=
  readLoadValue_withEventOrder_other environment thread oracle query (query+1+component)
    order space raw type (by omega)

end MachineState

namespace ExecutionGraph
universe u
variable {Byte : Type u}

private theorem vector_component_point (g : ExecutionGraph Byte)
    (prior : List (Event Byte)) (size : Nat) (thread : ThreadId) (instruction : Nat)
    (order : EventOrder size) (kinds : Fin size → EventKind Byte)
    (events : g.events=prior++(List.finRange size).map (fun i=>
      ⟨.program ⟨thread,instruction,i.val,(order.rank i).val⟩,kinds i⟩))
    (i : Fin size) :
    g.programPoint (prior.length+i.val)=
      some ⟨thread,instruction,i.val,(order.rank i).val⟩ := by
  unfold programPoint event?
  rw [events,List.getElem?_append_right (by omega)]
  simp [Event.programPoint,EventOrigin.programPoint]

/-- Within a decomposed instruction, po is exactly the chosen order. In
particular, the position used to store an event is not an extra po constraint. -/
theorem vector_component_po_iff (g : ExecutionGraph Byte)
    (prior : List (Event Byte)) (size : Nat) (thread : ThreadId) (instruction : Nat)
    (order : EventOrder size) (kinds : Fin size → EventKind Byte)
    (events : g.events=prior++(List.finRange size).map (fun i=>
      ⟨.program ⟨thread,instruction,i.val,(order.rank i).val⟩,kinds i⟩))
    (i j : Fin size) :
    g.po (prior.length+i.val) (prior.length+j.val) ↔
      (order.rank i).val < (order.rank j).val := by
  unfold po
  rw [vector_component_point g prior size thread instruction order kinds events i,
    vector_component_point g prior size thread instruction order kinds events j]
  simp [ProgramPoint.before]

end ExecutionGraph

namespace MachineState

private theorem order_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

private theorem order_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl

private theorem order_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

private theorem order_ok_bind {α β : Type} (value : α)
    (action : α → Except MachineFault β) :
    (Except.ok value >>= action)=action value := rfl

private theorem order_replay_bind {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : α)
    (known : input=.ok value) (rest : ∃ output,action value=.ok output) :
    ∃ output,(input >>= action)=.ok output := by
  rw [known,order_ok_bind]
  exact rest

/-- Any already successful store remains executable with any other component
order. This states interpreter realizability; consistency is checked afterwards
and is not claimed to be invariant under a changed po. -/
theorem evalVectorStore_any_order (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorStore) (success : s.evalVectorStore geometry thread environment oracle spec=.ok next)
    (order : EventOrder spec.count.lanes) :
    ∃ changed,s.evalVectorStore geometry thread environment
      (withEventOrder oracle s.query order) spec=.ok changed := by
  classical
  unfold evalVectorStore at success ⊢
  repeat' first
    | contradiction
    | have parts:=order_bind_success _ _ _ success
      clear success
      obtain ⟨value,hvalue,success⟩:=parts
    | split at success
    | fail_if_no_progress simp only [order_error_bind,order_throw] at success
  all_goals
    simp only [order_error_bind,order_throw,readEventOrder_withEventOrder]
    repeat' first
      | contradiction
      | exact ⟨_,rfl⟩
      | fail_if_no_progress simp only [order_ok_bind]
      | refine order_replay_bind _ _ _ (by assumption) ?_
      | split
  all_goals
    exfalso
    solve_by_elim

/-- Ordinary component data queries are distinct from the order query.
Changing order preserves successful load execution, including immutable input
loads, without making their data Oracle-driven. -/
theorem evalVectorLoad_any_order (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorLoad) (success : s.evalVectorLoad geometry thread environment oracle spec=.ok next)
    (order : EventOrder spec.count.lanes) :
    ∃ changed,s.evalVectorLoad geometry thread environment
      (withEventOrder oracle s.query order) spec=.ok changed := by
  classical
  unfold evalVectorLoad at success ⊢
  repeat' first
    | contradiction
    | have parts:=order_bind_success _ _ _ success
      clear success
      obtain ⟨value,hvalue,success⟩:=parts
    | split at success
    | fail_if_no_progress simp only [order_error_bind,order_throw] at success
  all_goals
    simp only [order_error_bind,order_throw,readEventOrder_withEventOrder,
      readLoadValue_withEventOrder_component]
    repeat' first
      | contradiction
      | exact ⟨_,rfl⟩
      | fail_if_no_progress simp only [order_ok_bind]
      | refine order_replay_bind _ _ _ (by assumption) ?_
      | split
  all_goals
    exfalso
    solve_by_elim

/-- The equivalence applies to actual successful load events, not just to
hand-constructed points. The graph may use any layout and rf/co/sc witnesses. -/
theorem evalVectorLoad_program_order (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorLoad) (success : s.evalVectorLoad geometry thread environment oracle spec=.ok next)
    (g : ExecutionGraph SymbolicByte) (events : g.events=next.events) :
    ∃ order : EventOrder spec.count.lanes,
      readEventOrder oracle s.query spec.count.lanes=.ok order ∧
      ∀ i j,g.po (s.events.length+i.val) (s.events.length+j.val) ↔
        (order.rank i).val < (order.rank j).val := by
  obtain ⟨order,answer,accesses,decomposed⟩:=
    evalVectorLoad_event_decomposition s next geometry thread environment oracle spec success
  refine ⟨order,answer,fun i j=>?_⟩
  exact g.vector_component_po_iff s.events spec.count.lanes (geometry.threadId thread)
    s.instruction order _ (events.trans decomposed) i j

theorem evalVectorStore_program_order (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorStore) (success : s.evalVectorStore geometry thread environment oracle spec=.ok next)
    (g : ExecutionGraph SymbolicByte) (events : g.events=next.events) :
    ∃ order : EventOrder spec.count.lanes,
      readEventOrder oracle s.query spec.count.lanes=.ok order ∧
      ∀ i j,g.po (s.events.length+i.val) (s.events.length+j.val) ↔
        (order.rank i).val < (order.rank j).val := by
  obtain ⟨order,answer,accesses,decomposed⟩:=
    evalVectorStore_event_decomposition s next geometry thread environment oracle spec success
  refine ⟨order,answer,fun i j=>?_⟩
  exact g.vector_component_po_iff s.events spec.count.lanes (geometry.threadId thread)
    s.instruction order _ (events.trans decomposed) i j

/-- Combine representation coverage and interpreter realizability: every
chronological enumeration can be selected, with exactly its inverse order in
the actual resulting event graph. This does not assume or preserve Consistent. -/
theorem evalVectorStore_every_sequence (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorStore) (success : s.evalVectorStore geometry thread environment oracle spec=.ok next)
    (sequence : ComponentSequence spec.count.lanes) :
    ∃ changed,s.evalVectorStore geometry thread environment
        (withEventOrder oracle s.query (EventOrder.ofChronological sequence)) spec=.ok changed ∧
      ∀ (g : ExecutionGraph SymbolicByte),g.events=changed.events →
        ∀ i j,g.po (s.events.length+i.val) (s.events.length+j.val) ↔
          (sequence.symm i).val < (sequence.symm j).val := by
  obtain ⟨changed,replay⟩:=
    evalVectorStore_any_order s next geometry thread environment oracle spec success
      (EventOrder.ofChronological sequence)
  refine ⟨changed,replay,fun g events=>?_⟩
  obtain ⟨actual,answer,po⟩:=evalVectorStore_program_order s changed geometry thread environment
    (withEventOrder oracle s.query (EventOrder.ofChronological sequence)) spec replay g events
  rw [readEventOrder_withEventOrder] at answer
  cases Except.ok.inj answer
  exact po

theorem evalVectorLoad_every_sequence (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorLoad) (success : s.evalVectorLoad geometry thread environment oracle spec=.ok next)
    (sequence : ComponentSequence spec.count.lanes) :
    ∃ changed,s.evalVectorLoad geometry thread environment
        (withEventOrder oracle s.query (EventOrder.ofChronological sequence)) spec=.ok changed ∧
      ∀ (g : ExecutionGraph SymbolicByte),g.events=changed.events →
        ∀ i j,g.po (s.events.length+i.val) (s.events.length+j.val) ↔
          (sequence.symm i).val < (sequence.symm j).val := by
  obtain ⟨changed,replay⟩:=
    evalVectorLoad_any_order s next geometry thread environment oracle spec success
      (EventOrder.ofChronological sequence)
  refine ⟨changed,replay,fun g events=>?_⟩
  obtain ⟨actual,answer,po⟩:=evalVectorLoad_program_order s changed geometry thread environment
    (withEventOrder oracle s.query (EventOrder.ofChronological sequence)) spec replay g events
  rw [readEventOrder_withEventOrder] at answer
  cases Except.ok.inj answer
  exact po

end MachineState

#print axioms EventOrder.rank_bijective
#print axioms EventOrder.every_sequence_represented
#print axioms MachineState.readEventOrder_withEventOrder
#print axioms MachineState.evalVectorStore_any_order
#print axioms MachineState.evalVectorLoad_any_order
#print axioms MachineState.evalVectorLoad_program_order
#print axioms MachineState.evalVectorStore_program_order
#print axioms MachineState.evalVectorStore_every_sequence
#print axioms MachineState.evalVectorLoad_every_sequence

end PTX.Model
