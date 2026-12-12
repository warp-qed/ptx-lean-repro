import Frontend.NativeExecutionFrameRules
import Kernels.ScalarMatmul.NonvacuityProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def matrixBuffer : MatrixInput → Buffer
  | .a => .a | .b => .b

/-- Classify all actual input answers at an original allocated matrix cell.
A wrong answer faults identically in both environments. Every accepted f32
answer, without an expected-value premise, has the same complete load result.
Reachability and cell bounds are discharged separately from original Pre. -/
theorem data_load_cases (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (s : MachineState) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (input : MatrixInput) (cell : Fin (p.elements (matrixBuffer input)))
    (pointer : s.memoryPointer (geometry p) thread (inputLoad input).address=
      .ok (elementAddress p (matrixBuffer input) cell.val)) :
    (∃ reason,s.evalLoad (geometry p) thread (memory p) oracle (inputLoad input)=.error reason ∧
      s.evalLoad (geometry p) thread larger oracle (inputLoad input)=.error reason) ∨
    (∃ value : ℝ,oracle s.query=.scalar (.real .f32 value) ∧
      s.evalLoad (geometry p) thread (memory p) oracle (inputLoad input)=
        .ok (inputReadResult p thread s input value
          (bufferAccess p (matrixBuffer input) cell value (pre.noWrap (matrixBuffer input)))) ∧
      s.evalLoad (geometry p) thread larger oracle (inputLoad input)=
        .ok (inputReadResult p thread s input value
          (bufferAccess p (matrixBuffer input) cell value (pre.noWrap (matrixBuffer input))))) := by
  let raw := elementAddress p (matrixBuffer input) cell.val
  have fixedPointer : s.memoryPointer (geometry p) thread (inputLoad input).address=.ok raw := pointer
  have inputSpace : (inputLoad input).space=.global := by cases input <;> rfl
  have inputType : (inputLoad input).type=.float .f32 := by cases input <;> rfl
  cases answer : MachineState.readLoadValue (memory p) ((geometry p).threadId thread)
      oracle s.query .global raw (.float .f32) with
  | error reason =>
      have old : s.evalLoad (geometry p) thread (memory p) oracle (inputLoad input)=.error reason := by
        simp only [MachineState.evalLoad,fixedPointer,inputSpace,inputType,answer,bind,Except.bind]
      refine Or.inl ⟨reason,old,?_⟩
      simp only [MachineState.evalLoad,fixedPointer,inputSpace,inputType,
        extension.readLoadValue,answer,bind,Except.bind]
  | ok value =>
      have typed := MachineState.readLoadValue_typed (memory p) ((geometry p).threadId thread)
        oracle s.query .global raw (.float .f32) value answer
      obtain ⟨value,rfl⟩ := real32_shape value typed
      have query := MachineState.readLoadValue_oracle_of_nonparam (memory p)
        ((geometry p).threadId thread) oracle s.query .global raw (.float .f32) (.real .f32 value)
        (by decide) rfl answer
      have made := buffer_access_valid p initial a b pre thread (matrixBuffer input) cell value
      have old := actual_input_load p thread s oracle input raw value _ pointer query made
      exact Or.inr ⟨value,query,old,extension.evalLoad s _ (geometry p) thread oracle (inputLoad input) old⟩

#print axioms data_load_cases
end
end ScalarMatmul.NativeFrame
