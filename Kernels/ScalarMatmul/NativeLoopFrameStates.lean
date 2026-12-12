import Kernels.ScalarMatmul.NativeEntryProgressProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev ActiveHistory.ValidIteration {p : Params} {thread : ThreadCoord (geometry p)} {oracle : Oracle}
    (h : ActiveHistory p thread oracle) (data : IterationData) :=
  HistoryValid p thread oracle (loopEntry p thread) p.k (aStart p thread) (bStart p thread)
    (strideBytes p.n) (data::h.history)

def ActiveHistory.advance {p : Params} {thread : ThreadCoord (geometry p)} {oracle : Oracle}
    (h : ActiveHistory p thread oracle) (data : IterationData) (valid : h.ValidIteration data) :
    ActiveHistory p thread oracle :=
  ⟨h.rowActive,h.colActive,data::h.history,valid,by
    have active := valid.2.1
    simp only [List.length_cons]
    omega⟩

abbrev guardState (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle) := loopGuarded (loopState p thread h.history) p.k h.history.length

abbrev firstReadState (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle) (value : ℝ) (access : MemoryAccess SymbolicByte) :=
  inputReadResult p thread (guardState p thread oracle h) .a value access

abbrev bothReadState (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle) (data : IterationData) :=
  inputReadResult p thread (firstReadState p thread oracle h data.a data.readA) .b data.b data.readB

abbrev tailState (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle) (data : IterationData) (count : Nat) :=
  tailPrefix (bothReadState p thread oracle h data) data.a data.b (historyAccumulator h.history)
    (matrixPointer p thread h.history.length .a) (matrixPointer p thread h.history.length .b)
    (strideBytes p.n) h.history.length count

abbrev finishState (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle) (count : Nat) :=
  outputPrefix (loopGuarded (loopState p thread h.history) p.k p.k.toNat)
    (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c count

/-- The loop state classification keeps actual source answers and original
successful accesses. It is constructed from execution; it is never supplied
as an additional Kernel Pre or assumed output contract. -/
inductive LoopPrefix (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle) : MachineState → Prop where
  | loop (h : ActiveHistory p thread oracle) : LoopPrefix p thread oracle (loopState p thread h.history)
  | compared (h : ActiveHistory p thread oracle) :
      LoopPrefix p thread oracle (loopCompared (loopState p thread h.history) p.k h.history.length)
  | guarded (h : ActiveHistory p thread oracle) : LoopPrefix p thread oracle (guardState p thread oracle h)
  | readA (h : ActiveHistory p thread oracle) (active : h.history.length<p.k.toNat)
      (value : ℝ) (access : MemoryAccess SymbolicByte)
      (answer : oracle (loopState p thread h.history).query=.scalar (.real .f32 value))
      (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (matrixPointer p thread h.history.length .a) ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access) :
      LoopPrefix p thread oracle (firstReadState p thread oracle h value access)
  | tail (h : ActiveHistory p thread oracle) (data : IterationData) (valid : h.ValidIteration data)
      (count : Nat) (bound : count≤5) : LoopPrefix p thread oracle (tailState p thread oracle h data count)
  | output (h : ActiveHistory p thread oracle) (done : h.history.length=p.k.toNat)
      (count : Nat) (bound : count≤4) : LoopPrefix p thread oracle (finishState p thread oracle h count)
  | stored (h : ActiveHistory p thread oracle) (done : h.history.length=p.k.toNat)
      (write : MemoryAccess SymbolicByte)
      (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputAddress (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c)
        ⟨4,by decide,realBytes .f32 (historyAccumulator h.history)⟩ 4=.ok write) :
      LoopPrefix p thread oracle (outputResult p thread (finishState p thread oracle h 4) write)
  | exited (s : MachineState) (stopped : s.status=.exited) : LoopPrefix p thread oracle s
  | fault (s : MachineState) (reason : MachineFault) (stopped : s.status=.fault reason) : LoopPrefix p thread oracle s

theorem guard_state_query (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle) :
    (guardState p thread oracle h).query=(loopState p thread h.history).query := by
  simp only [guardState,loopGuarded]
  split <;> rfl

theorem first_read_query (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle) (value : ℝ) (access : MemoryAccess SymbolicByte) :
    (firstReadState p thread oracle h value access).query=(loopState p thread h.history).query+1 := by
  change (guardState p thread oracle h).query+1=_
  rw [guard_state_query]

theorem tail_state_next_history (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle) (data : IterationData) (valid : h.ValidIteration data) :
    tailState p thread oracle h data 5=loopState p thread (h.advance data valid).history := rfl

#print axioms guard_state_query
#print axioms first_read_query
#print axioms tail_state_next_history
end
end ScalarMatmul.NativeFrame
