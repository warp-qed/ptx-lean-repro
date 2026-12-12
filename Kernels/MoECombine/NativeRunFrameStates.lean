import Frontend.NativeExecutionFrameRules
import Kernels.MoECombine.NonvacuityProof

namespace MoECombine.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev entryState (p : Params) (thread : ThreadCoord (geometry p)) :=
  parameterPrefix p thread (parameterArguments p) 5

abbrev addressState (p : Params) (thread : ThreadCoord (geometry p)) (count : Nat) :=
  addressPrefix (afterColGuard p thread (entryState p thread) p.arena.n p.arena.h)
    (rowWord p thread) (colWord p thread) p.arena.h
    (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8) count

abbrev activeAccess (p : Params)
    (safe : ∀ buffer,(bufferPointer p buffer).toNat+4*elements p≤2^64)
    (rowBound : p.grid.y*p.block.y≤2^32) (colBound : p.grid.x*p.block.x≤2^32)
    (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false)
    (activeCol : colInactive p thread p.arena.h=false)
    (buffer : Buffer) (bytes : Fin 4 → SymbolicByte) :=
  bufferAccess p buffer
    ⟨row p thread*p.arena.h.toNat+col p thread,
      matrix_cell_lt (active_row_lt p thread rowBound activeRow)
        (active_col_lt p thread colBound activeCol)⟩ bytes (safe buffer)

abbrev firstState (p : Params)
    (safe : ∀ buffer,(bufferPointer p buffer).toNat+4*elements p≤2^64)
    (rowBound : p.grid.y*p.block.y≤2^32) (colBound : p.grid.x*p.block.x≤2^32)
    (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false)
    (activeCol : colInactive p thread p.arena.h=false) (left : ℝ) :=
  RealMemory.readResult (geometry p) thread (addressState p thread 7) 70 left
    (activeAccess p safe rowBound colBound thread activeRow activeCol 0 (realBytes .f32 left))

abbrev bothState (p : Params)
    (safe : ∀ buffer,(bufferPointer p buffer).toNat+4*elements p≤2^64)
    (rowBound : p.grid.y*p.block.y≤2^32) (colBound : p.grid.x*p.block.x≤2^32)
    (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false)
    (activeCol : colInactive p thread p.arena.h=false) (left right : ℝ) :=
  RealMemory.readResult (geometry p) thread
    (firstState p safe rowBound colBound thread activeRow activeCol left) 71 right
    (activeAccess p safe rowBound colBound thread activeRow activeCol 1 (realBytes .f32 right))

abbrev storedState (p : Params)
    (safe : ∀ buffer,(bufferPointer p buffer).toNat+4*elements p≤2^64)
    (rowBound : p.grid.y*p.block.y≤2^32) (colBound : p.grid.x*p.block.x≤2^32)
    (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false)
    (activeCol : colInactive p thread p.arena.h=false) (left right : ℝ) :=
  RealMemory.writeResult (geometry p) thread
    (sumState (bothState p safe rowBound colBound thread activeRow activeCol left right) left right)
    (activeAccess p safe rowBound colBound thread activeRow activeCol 2 (realBytes .f32 (left+right)))

/-- A proof-side invariant of the actual interpreter. Faults, both
out-of-range branches, and arbitrary f32 Oracle answers are represented. -/
inductive Prefix (p : Params)
    (safe : ∀ buffer,(bufferPointer p buffer).toNat+4*elements p≤2^64)
    (rowBound : p.grid.y*p.block.y≤2^32) (colBound : p.grid.x*p.block.x≤2^32)
    (thread : ThreadCoord (geometry p)) : MachineState → Prop where
  | parameters (count : Nat) (small : count≤5) :
      Prefix p safe rowBound colBound thread (parameterPrefix p thread (parameterArguments p) count)
  | coordinates (count : Nat) (small : count≤8) :
      Prefix p safe rowBound colBound thread (coordinatePrefix p thread (entryState p thread) count)
  | rowCompared : Prefix p safe rowBound colBound thread
      (afterRowCompare p thread (entryState p thread) p.arena.n)
  | rowGuard : Prefix p safe rowBound colBound thread
      (afterRowGuard p thread (entryState p thread) p.arena.n)
  | colCompared (activeRow : rowInactive p thread p.arena.n=false) :
      Prefix p safe rowBound colBound thread
        (afterColCompare p thread (entryState p thread) p.arena.n p.arena.h)
  | colGuard (activeRow : rowInactive p thread p.arena.n=false) :
      Prefix p safe rowBound colBound thread
        (afterColGuard p thread (entryState p thread) p.arena.n p.arena.h)
  | addresses (activeRow : rowInactive p thread p.arena.n=false)
      (activeCol : colInactive p thread p.arena.h=false) (count : Nat) (small : count≤7) :
      Prefix p safe rowBound colBound thread (addressState p thread count)
  | first (activeRow : rowInactive p thread p.arena.n=false)
      (activeCol : colInactive p thread p.arena.h=false) (left : ℝ) :
      Prefix p safe rowBound colBound thread
        (firstState p safe rowBound colBound thread activeRow activeCol left)
  | both (activeRow : rowInactive p thread p.arena.n=false)
      (activeCol : colInactive p thread p.arena.h=false) (left right : ℝ) :
      Prefix p safe rowBound colBound thread
        (bothState p safe rowBound colBound thread activeRow activeCol left right)
  | summed (activeRow : rowInactive p thread p.arena.n=false)
      (activeCol : colInactive p thread p.arena.h=false) (left right : ℝ) :
      Prefix p safe rowBound colBound thread
        (sumState (bothState p safe rowBound colBound thread activeRow activeCol left right) left right)
  | stored (activeRow : rowInactive p thread p.arena.n=false)
      (activeCol : colInactive p thread p.arena.h=false) (left right : ℝ) :
      Prefix p safe rowBound colBound thread
        (storedState p safe rowBound colBound thread activeRow activeCol left right)
  | exited (state : MachineState) (stopped : state.status=.exited) :
      Prefix p safe rowBound colBound thread state
  | fault (state : MachineState) (reason : MachineFault) (stopped : state.status=.fault reason) :
      Prefix p safe rowBound colBound thread state

/-- Extension preserves the complete load result, including bad Oracle
types, because every possible successful f32 footprint was already valid. -/
theorem data_load_cases (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (s : MachineState) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (activeRow : rowInactive p thread p.arena.n=false)
    (activeCol : colInactive p thread p.arena.h=false)
    (buffer : Buffer) (dst : Register) (address : MemoryOperand)
    (pointer : s.memoryPointer (geometry p) thread address=
      .ok (elementAddress p buffer (row p thread*p.arena.h.toNat+col p thread))) :
    (∃ reason,s.evalLoad (geometry p) thread (memory p) oracle (RealMemory.load dst address)=.error reason ∧
      s.evalLoad (geometry p) thread larger oracle (RealMemory.load dst address)=.error reason) ∨
    (∃ value : ℝ,s.evalLoad (geometry p) thread (memory p) oracle (RealMemory.load dst address)=
        .ok (RealMemory.readResult (geometry p) thread s dst value
          (activeAccess p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap
            thread activeRow activeCol buffer (realBytes .f32 value))) ∧
      s.evalLoad (geometry p) thread larger oracle (RealMemory.load dst address)=
        .ok (RealMemory.readResult (geometry p) thread s dst value
          (activeAccess p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap
            thread activeRow activeCol buffer (realBytes .f32 value)))) := by
  let raw:=elementAddress p buffer (row p thread*p.arena.h.toNat+col p thread)
  change s.memoryPointer (geometry p) thread address=.ok raw at pointer
  cases answer : MachineState.readLoadValue (memory p) ((geometry p).threadId thread)
      oracle s.query .global raw (.float .f32) with
  | error reason=>
    refine Or.inl ⟨reason,?_,?_⟩
    · simp only [MachineState.evalLoad,RealMemory.load,pointer,answer,bind,Except.bind]
    · simp only [MachineState.evalLoad,RealMemory.load,pointer,extension.readLoadValue,
        answer,bind,Except.bind]
  | ok value=>
    have typed:=MachineState.readLoadValue_typed (memory p) ((geometry p).threadId thread)
      oracle s.query .global raw (.float .f32) value answer
    obtain ⟨value,rfl⟩:=RealMemory.real32_shape value typed
    have query:=MachineState.readLoadValue_oracle_of_nonparam (memory p) ((geometry p).threadId thread)
      oracle s.query .global raw (.float .f32) (.real .f32 value) (by decide) rfl answer
    have made:=buffer_access_valid p initial first second pre thread buffer
      ⟨row p thread*p.arena.h.toNat+col p thread,active_cell_lt p initial first second pre thread activeRow activeCol⟩
      (realBytes .f32 value)
    have old:=RealMemory.actual_load (geometry p) thread (memory p) oracle s dst address
      raw value _ pointer rfl query made
    exact Or.inr ⟨value,old,extension.evalLoad s _ (geometry p) thread oracle (RealMemory.load dst address) old⟩

#print axioms data_load_cases
end
end MoECombine.NativeFrame
