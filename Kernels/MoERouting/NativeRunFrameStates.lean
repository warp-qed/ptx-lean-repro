import Frontend.NativeExecutionFrameRules
import Kernels.MoERouting.NonvacuityProof

namespace MoERouting.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev entryState (p : Params) (thread : ThreadCoord (geometry p)) :=
  parameterPrefix p thread (parameterArguments p) 4

abbrev activeAccess (p : Params) (safe : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (bound : p.grid*p.block ≤ 2^32) (thread : ThreadCoord (geometry p))
    (active : inactive p thread p.n=false) (buffer : Buffer) (bytes : Fin 4 → SymbolicByte) :=
  bufferAccess p buffer ⟨index p thread,active_index_lt p thread bound active⟩ bytes (safe buffer)

abbrev firstState (p : Params) (safe : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (bound : p.grid*p.block ≤ 2^32) (thread : ThreadCoord (geometry p))
    (active : inactive p thread p.n=false) (left : ℝ) :=
  inputResult p thread (afterInputPointer p thread (entryState p thread) p.n p.score0) left
    (activeAccess p safe bound thread active .score0 (realBytes .f32 left))

abbrev rightPointerState (p : Params) (safe : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (bound : p.grid*p.block ≤ 2^32) (thread : ThreadCoord (geometry p))
    (active : inactive p thread p.n=false) (left : ℝ) :=
  secondPointer (firstState p safe bound thread active left) p.score1 (BitVec.ofNat 64 ((indexWord p thread).toNat*4))

abbrev bothState (p : Params) (safe : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (bound : p.grid*p.block ≤ 2^32) (thread : ThreadCoord (geometry p))
    (active : inactive p thread p.n=false) (left right : ℝ) :=
  secondResult p thread (rightPointerState p safe bound thread active left) right
    (activeAccess p safe bound thread active .score1 (realBytes .f32 right))

abbrev resultPointerState (p : Params) (safe : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (bound : p.grid*p.block ≤ 2^32) (thread : ThreadCoord (geometry p))
    (active : inactive p thread p.n=false) (left right : ℝ) :=
  outputPointer (selectedState (bothState p safe bound thread active left right) left right) p.route
    (BitVec.ofNat 64 ((indexWord p thread).toNat*4))

abbrev storedState (p : Params) (safe : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (bound : p.grid*p.block ≤ 2^32) (thread : ThreadCoord (geometry p))
    (active : inactive p thread p.n=false) (left right : ℝ) :=
  outputResult p thread (resultPointerState p safe bound thread active left right)
    (activeAccess p safe bound thread active .route (integerBytes 4 (routeWord left right)))

/-- Named states of the original common interpreter. This is a proved
reachable-state invariant, not a replacement interpreter or a Kernel Pre. -/
inductive Prefix (p : Params) (safe : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (bound : p.grid*p.block ≤ 2^32) (thread : ThreadCoord (geometry p)) : MachineState → Prop where
  | parameters (count : Nat) (small : count ≤ 4) : Prefix p safe bound thread (parameterPrefix p thread (parameterArguments p) count)
  | block : Prefix p safe bound thread (afterBlock p thread (entryState p thread))
  | blockSize : Prefix p safe bound thread (afterBlockSize p thread (entryState p thread))
  | localIndex : Prefix p safe bound thread (afterLocal p thread (entryState p thread))
  | index : Prefix p safe bound thread (afterIndex p thread (entryState p thread))
  | compare : Prefix p safe bound thread (afterCompare p thread (entryState p thread) p.n)
  | guard : Prefix p safe bound thread (afterGuard p thread (entryState p thread) p.n)
  | offset (active : inactive p thread p.n=false) : Prefix p safe bound thread (afterOffset p thread (entryState p thread) p.n)
  | inputPointer (active : inactive p thread p.n=false) : Prefix p safe bound thread (afterInputPointer p thread (entryState p thread) p.n p.score0)
  | first (active : inactive p thread p.n=false) (left : ℝ) : Prefix p safe bound thread (firstState p safe bound thread active left)
  | rightPointer (active : inactive p thread p.n=false) (left : ℝ) : Prefix p safe bound thread (rightPointerState p safe bound thread active left)
  | both (active : inactive p thread p.n=false) (left right : ℝ) : Prefix p safe bound thread (bothState p safe bound thread active left right)
  | compared (active : inactive p thread p.n=false) (left right : ℝ) : Prefix p safe bound thread (MoERouting.compared (bothState p safe bound thread active left right) left right)
  | selected (active : inactive p thread p.n=false) (left right : ℝ) : Prefix p safe bound thread (selectedState (bothState p safe bound thread active left right) left right)
  | outputPointer (active : inactive p thread p.n=false) (left right : ℝ) : Prefix p safe bound thread (resultPointerState p safe bound thread active left right)
  | stored (active : inactive p thread p.n=false) (left right : ℝ) : Prefix p safe bound thread (storedState p safe bound thread active left right)
  | exited (state : MachineState) (stopped : state.status=.exited) : Prefix p safe bound thread state
  | fault (state : MachineState) (reason : MachineFault) (stopped : state.status=.fault reason) : Prefix p safe bound thread state

/-- Any real f32 answer uses the original allocated input footprint;
invalid Oracle types fail identically in both environments. -/
theorem first_load_cases (p : Params) (initial : InitialMemory) (score0 score1 : Fin p.n.toNat → ℝ)
    (pre : Pre p initial score0 score1) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (s : MachineState)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (active : inactive p thread p.n=false)
    (pointer : s.memoryPointer (geometry p) thread inputLoad.address=.ok (elementAddress p .score0 (index p thread))) :
    (∃ reason,s.evalLoad (geometry p) thread (memory p) oracle inputLoad=.error reason ∧
      s.evalLoad (geometry p) thread larger oracle inputLoad=.error reason) ∨
    (∃ value : ℝ,s.evalLoad (geometry p) thread (memory p) oracle inputLoad=
        .ok (inputResult p thread s value (activeAccess p pre.noWrap pre.indexNoWrap thread active .score0 (realBytes .f32 value))) ∧
      s.evalLoad (geometry p) thread larger oracle inputLoad=
        .ok (inputResult p thread s value (activeAccess p pre.noWrap pre.indexNoWrap thread active .score0 (realBytes .f32 value)))) := by
  let raw:=elementAddress p .score0 (index p thread)
  cases answer : MachineState.readLoadValue (memory p) ((geometry p).threadId thread) oracle s.query .global raw (.float .f32) with
  | error reason=>
    have fixedPointer : s.memoryPointer (geometry p) thread ⟨.register 11,0⟩=.ok raw:=pointer
    have old : s.evalLoad (geometry p) thread (memory p) oracle inputLoad=.error reason:=by
      simp only [MachineState.evalLoad,inputLoad,fixedPointer,answer,bind,Except.bind]
    refine Or.inl ⟨reason,old,?_⟩
    simp only [MachineState.evalLoad,inputLoad,fixedPointer,extension.readLoadValue,answer,bind,Except.bind]
  | ok value=>
    have typed:=MachineState.readLoadValue_typed (memory p) ((geometry p).threadId thread) oracle s.query .global raw (.float .f32) value answer
    obtain ⟨value,rfl⟩:=RealMemory.real32_shape value typed
    have query:=MachineState.readLoadValue_oracle_of_nonparam (memory p) ((geometry p).threadId thread)
      oracle s.query .global raw (.float .f32) (.real .f32 value) (by decide) rfl answer
    have made:=buffer_access_valid p initial score0 score1 pre thread .score0
      ⟨index p thread,active_index_lt p thread pre.indexNoWrap active⟩ (realBytes .f32 value)
    have old:=actual_input_load p thread s oracle raw value _ pointer query made
    exact Or.inr ⟨value,old,extension.evalLoad s _ (geometry p) thread oracle inputLoad old⟩

/-- Any real f32 answer uses the original allocated input footprint;
invalid Oracle types fail identically in both environments. -/
theorem second_load_cases (p : Params) (initial : InitialMemory) (score0 score1 : Fin p.n.toNat → ℝ)
    (pre : Pre p initial score0 score1) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (s : MachineState)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (active : inactive p thread p.n=false)
    (pointer : s.memoryPointer (geometry p) thread secondLoad.address=.ok (elementAddress p .score1 (index p thread))) :
    (∃ reason,s.evalLoad (geometry p) thread (memory p) oracle secondLoad=.error reason ∧
      s.evalLoad (geometry p) thread larger oracle secondLoad=.error reason) ∨
    (∃ value : ℝ,s.evalLoad (geometry p) thread (memory p) oracle secondLoad=
        .ok (secondResult p thread s value (activeAccess p pre.noWrap pre.indexNoWrap thread active .score1 (realBytes .f32 value))) ∧
      s.evalLoad (geometry p) thread larger oracle secondLoad=
        .ok (secondResult p thread s value (activeAccess p pre.noWrap pre.indexNoWrap thread active .score1 (realBytes .f32 value)))) := by
  let raw:=elementAddress p .score1 (index p thread)
  cases answer : MachineState.readLoadValue (memory p) ((geometry p).threadId thread) oracle s.query .global raw (.float .f32) with
  | error reason=>
    have fixedPointer : s.memoryPointer (geometry p) thread ⟨.register 11,0⟩=.ok raw:=pointer
    have old : s.evalLoad (geometry p) thread (memory p) oracle secondLoad=.error reason:=by
      simp only [MachineState.evalLoad,secondLoad,fixedPointer,answer,bind,Except.bind]
    refine Or.inl ⟨reason,old,?_⟩
    simp only [MachineState.evalLoad,secondLoad,fixedPointer,extension.readLoadValue,answer,bind,Except.bind]
  | ok value=>
    have typed:=MachineState.readLoadValue_typed (memory p) ((geometry p).threadId thread) oracle s.query .global raw (.float .f32) value answer
    obtain ⟨value,rfl⟩:=RealMemory.real32_shape value typed
    have query:=MachineState.readLoadValue_oracle_of_nonparam (memory p) ((geometry p).threadId thread)
      oracle s.query .global raw (.float .f32) (.real .f32 value) (by decide) rfl answer
    have made:=buffer_access_valid p initial score0 score1 pre thread .score1
      ⟨index p thread,active_index_lt p thread pre.indexNoWrap active⟩ (realBytes .f32 value)
    have old:=actual_second_load p thread s oracle raw value _ pointer query made
    exact Or.inr ⟨value,old,extension.evalLoad s _ (geometry p) thread oracle secondLoad old⟩

#print axioms first_load_cases
#print axioms second_load_cases
end
end MoERouting.NativeFrame
