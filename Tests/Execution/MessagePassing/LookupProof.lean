import Tests.Execution.MessagePassing.GraphSourceProof

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- A proved projection of actual event fields, not a second interpreter. -/
def operationView (e : ObservedExecution kernel) (flag data : BitVec 32) (id : Nat) :
    Option (MemoryOperation SymbolicByte) :=
  if id = 2 then some dataWrite else if id = 3 then some flagWrite
  else if id = 6 then some (flagRead flag) else if id = 7 then some (dataRead data)
  else if 10 ≤ id then ((observationTail e)[id-10]?).bind Event.memory? else none

variable (e : ObservedExecution kernel) (witness : ConsistencyWitness) (flag data : BitVec 32)
    (source : e.execution.events = writerEvents ++ readerEvents flag data)
local notation "g" => witness.graph e
include source

theorem actual_prefix_event (id : Fin 10) :
    (g).event? id.val = (graphPrefix flag data)[id.val]? := by
  change e.events[id.val]? = _
  rw [observed_events e flag data source]
  exact List.getElem?_append_left (show id.val < (graphPrefix flag data).length from id.isLt)

theorem operation_lookup (id : Nat) : (g).memory? id = operationView e flag data id := by
  change (e.events[id]?).bind Event.memory? = _
  rw [observed_events e flag data source]
  by_cases bound : id < 10
  · have cases : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [List.getElem?_append_left (by change _ < 10; decide)]
    all_goals rfl
  · rw [List.getElem?_append_right (show (graphPrefix flag data).length ≤ id from by change 10 ≤ id; omega)]
    have not2 : id ≠ 2 := by omega
    have not3 : id ≠ 3 := by omega
    have not6 : id ≠ 6 := by omega
    have not7 : id ≠ 7 := by omega
    simp only [operationView, if_neg not2, if_neg not3, if_neg not6, if_neg not7,
      if_pos (show 10 ≤ id from by omega)]
    rfl

omit source in
theorem observation_write_none (event : Event SymbolicByte)
    (member : event ∈ observationTail e) (memory : MemoryOperation SymbolicByte)
    (selected : event.memory? = some memory) : memory.write = none := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp member
  cases selected
  rfl

omit source in
theorem other_operation_readonly (id : Nat) (memory : MemoryOperation SymbolicByte)
    (notData : id ≠ 2) (notFlag : id ≠ 3)
    (found : operationView e flag data id = some memory) : memory.write = none := by
  by_cases flagId : id = 6
  · subst id
    simp only [operationView, if_neg (by decide : ¬6=2), if_neg (by decide : ¬6=3), ite_true] at found
    cases found
    rfl
  · by_cases dataId : id = 7
    · subst id
      simp only [operationView, if_neg (by decide : ¬7=2), if_neg (by decide : ¬7=3),
        if_neg flagId, ite_true] at found
      cases found
      rfl
    · simp only [operationView, if_neg notData, if_neg notFlag, if_neg flagId, if_neg dataId] at found
      split at found
      · cases actual : (observationTail e)[id-10]? with
        | none => simp only [actual, Option.bind_none, reduceCtorEq] at found
        | some event =>
            simp only [actual, Option.bind_some] at found
            exact observation_write_none e event (List.mem_of_getElem? actual) memory found
      · cases found

theorem writes_shape (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (g).toByteGraph.writes id byte value ↔
      (id = 2 ∧ (access 0 42).atPhysical memory.layout byte value) ∨
      (id = 3 ∧ (access 1 1).atPhysical memory.layout byte value) := by
  change (∃ operation, (g).memory? id = some operation ∧ operation.writes memory.layout byte value) ↔ _
  rw [operation_lookup e witness flag data source]
  by_cases dataId : id = 2
  · subst id
    simp [operationView, dataWrite, MemoryOperation.writes]
  · by_cases flagId : id = 3
    · subst id
      simp [operationView, flagWrite, MemoryOperation.writes]
    · constructor
      · rintro ⟨operation, found, accessed, selected, physical⟩
        rw [other_operation_readonly e flag data id operation dataId flagId found] at selected
        cases selected
      · rintro (⟨same, _⟩ | ⟨same, _⟩)
        · exact False.elim (dataId same)
        · exact False.elim (flagId same)

theorem single_writer (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (left : (g).toByteGraph.writes x byte vx) (right : (g).toByteGraph.writes y byte vy) :
    x = y ∧ vx = vy := by
  rw [writes_shape e witness flag data source] at left right
  rcases left with ⟨rfl, left⟩ | ⟨rfl, left⟩ <;>
    rcases right with ⟨rfl, right⟩ | ⟨rfl, right⟩
  all_goals
    rw [access_physical] at left right
    obtain ⟨i, leftByte, rfl⟩ := left
    obtain ⟨j, rightByte, rfl⟩ := right
    have offsets := congrArg PhysicalByte.offset (leftByte.symm.trans rightByte)
    have ib := i.isLt
    have jb := j.isLt
  · have same : i = j := by apply Fin.ext; change i.val=j.val; exact (by simpa using offsets)
    subst j
    exact ⟨rfl,rfl⟩
  · have offsetEq : i.val = 4+j.val := by simpa using offsets
    omega
  · have offsetEq : 4+i.val = j.val := by simpa using offsets
    omega
  · have same : i = j := by
      apply Fin.ext
      have offsetEq : 4+i.val=4+j.val := by simpa using offsets
      omega
    subst j
    exact ⟨rfl,rfl⟩

#print axioms operation_lookup
#print axioms writes_shape
#print axioms single_writer
end PTX.Model.Tests.MessagePassing
