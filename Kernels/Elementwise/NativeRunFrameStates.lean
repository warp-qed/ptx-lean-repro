import Frontend.NativeExecutionFrameRules
import Kernels.Elementwise.NonvacuityProof
import Kernels.Elementwise.LaunchArgumentsProof

namespace Elementwise.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev entryState (p : Params) (thread : ThreadCoord (geometry p)) (alpha beta : ℝ) :=
  parameterPrefix p thread (parameterArguments p alpha beta) 5

abbrev activeInput (p : Params) (safe : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (bound : p.grid*p.block ≤ 2^32) (thread : ThreadCoord (geometry p))
    (active : inactive p thread p.n=false) (value : ℝ) :=
  bufferAccess p .x ⟨index p thread,active_index_lt p thread bound active⟩ value (safe .x)

abbrev activeOutput (p : Params) (safe : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (bound : p.grid*p.block ≤ 2^32) (thread : ThreadCoord (geometry p))
    (active : inactive p thread p.n=false) (value : ℝ) :=
  bufferAccess p .y ⟨index p thread,active_index_lt p thread bound active⟩ value (safe .y)

/-- These are names for the original source proof's states. The one common
interpreter continues to determine execution and failure. -/
inductive Prefix (p : Params) (safe : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (bound : p.grid*p.block ≤ 2^32) (thread : ThreadCoord (geometry p)) (alpha beta : ℝ) : MachineState → Prop where
  | parameters (count : Nat) (small : count ≤ 5) : Prefix p safe bound thread alpha beta
      (parameterPrefix p thread (parameterArguments p alpha beta) count)
  | block : Prefix p safe bound thread alpha beta (afterBlock p thread (entryState p thread alpha beta))
  | blockSize : Prefix p safe bound thread alpha beta (afterBlockSize p thread (entryState p thread alpha beta))
  | localIndex : Prefix p safe bound thread alpha beta (afterLocal p thread (entryState p thread alpha beta))
  | index : Prefix p safe bound thread alpha beta (afterIndex p thread (entryState p thread alpha beta))
  | compare : Prefix p safe bound thread alpha beta (afterCompare p thread (entryState p thread alpha beta) p.n)
  | guard : Prefix p safe bound thread alpha beta (afterGuard p thread (entryState p thread alpha beta) p.n)
  | offset (active : inactive p thread p.n=false) : Prefix p safe bound thread alpha beta
      (afterOffset p thread (entryState p thread alpha beta) p.n)
  | inputPointer (active : inactive p thread p.n=false) : Prefix p safe bound thread alpha beta
      (afterInputPointer p thread (entryState p thread alpha beta) p.n p.x)
  | input (active : inactive p thread p.n=false) (value : ℝ) : Prefix p safe bound thread alpha beta
      (inputResult p thread (afterInputPointer p thread (entryState p thread alpha beta) p.n p.x)
        value (activeInput p safe bound thread active value))
  | fma (active : inactive p thread p.n=false) (value : ℝ) : Prefix p safe bound thread alpha beta
      (afterFma p thread (entryState p thread alpha beta) p.n p.x alpha value beta
        (activeInput p safe bound thread active value))
  | outputPointer (active : inactive p thread p.n=false) (value : ℝ) : Prefix p safe bound thread alpha beta
      (afterOutputPointer p thread (entryState p thread alpha beta) p.n p.x p.y alpha value beta
        (activeInput p safe bound thread active value))
  | stored (active : inactive p thread p.n=false) (value : ℝ) : Prefix p safe bound thread alpha beta
      (outputResult p thread
        (afterOutputPointer p thread (entryState p thread alpha beta) p.n p.x p.y alpha value beta
          (activeInput p safe bound thread active value))
        (activeOutput p safe bound thread active (alpha*value+beta)))
  | exited (state : MachineState) (stopped : state.status=.exited) : Prefix p safe bound thread alpha beta state
  | fault (state : MachineState) (reason : MachineFault) (stopped : state.status=.fault reason) :
      Prefix p safe bound thread alpha beta state

/-- Classify actual arbitrary data answers. Bad types fail identically;
ANY real f32 answer uses the original allocated X footprint. -/
theorem data_load_cases (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (s : MachineState) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (active : inactive p thread p.n=false)
    (pointer : s.memoryPointer (geometry p) thread inputLoad.address=
      .ok (elementAddress p .x (index p thread))) :
    (∃ reason,s.evalLoad (geometry p) thread (memory (initial:=initial) p) oracle inputLoad=.error reason ∧
      s.evalLoad (geometry p) thread larger oracle inputLoad=.error reason) ∨
    (∃ value : ℝ,s.evalLoad (geometry p) thread (memory (initial:=initial) p) oracle inputLoad=
        .ok (inputResult p thread s value (activeInput p pre.noWrap pre.indexNoWrap thread active value)) ∧
      s.evalLoad (geometry p) thread larger oracle inputLoad=
        .ok (inputResult p thread s value (activeInput p pre.noWrap pre.indexNoWrap thread active value))) := by
  let raw := elementAddress p .x (index p thread)
  cases answer : MachineState.readLoadValue (memory (initial:=initial) p) ((geometry p).threadId thread)
      oracle s.query .global raw (.float .f32) with
  | error reason =>
      have fixedPointer : s.memoryPointer (geometry p) thread ⟨.register 9,0⟩=.ok raw := pointer
      have old : s.evalLoad (geometry p) thread (memory (initial:=initial) p) oracle inputLoad=.error reason := by
        simp only [MachineState.evalLoad,inputLoad,fixedPointer,answer,bind,Except.bind]
      refine Or.inl ⟨reason,old,?_⟩
      simp only [MachineState.evalLoad,inputLoad,fixedPointer,extension.readLoadValue,answer,bind,Except.bind]
  | ok value =>
      have typed := MachineState.readLoadValue_typed (memory (initial:=initial) p) ((geometry p).threadId thread)
        oracle s.query .global raw (.float .f32) value answer
      obtain ⟨value,rfl⟩ := RealMemory.real32_shape value typed
      have query := MachineState.readLoadValue_oracle_of_nonparam (memory (initial:=initial) p)
        ((geometry p).threadId thread) oracle s.query .global raw (.float .f32) (.real .f32 value)
        (by decide) rfl answer
      have made := buffer_access_valid p initial xs alpha beta pre thread .x
        ⟨index p thread,active_index_lt p thread pre.indexNoWrap active⟩ value
      have old := actual_input_load (initial:=initial) p thread s oracle raw value _ pointer query made
      exact Or.inr ⟨value,old,extension.evalLoad s _ (geometry p) thread oracle inputLoad old⟩

#print axioms data_load_cases
end
end Elementwise.NativeFrame
