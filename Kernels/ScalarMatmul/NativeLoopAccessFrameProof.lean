import Kernels.ScalarMatmul.NativeLoopRegisterFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

section Memory
variable (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle)

abbrev boundedInputAccess (active : h.history.length<p.k.toNat) (input : MatrixInput) (value : ℝ) :=
  bufferAccess p (matrixBuffer input)
    ⟨matrixCell p thread h.history.length input,matrix_cell_bound p initial a b pre thread oracle h active input⟩
    value (pre.noWrap (matrixBuffer input))

theorem actual_input_access (active : h.history.length<p.k.toNat) (input : MatrixInput) (value : ℝ) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (matrixPointer p thread h.history.length input) ⟨4,by decide,realBytes .f32 value⟩ 4=
        .ok (boundedInputAccess p initial a b pre thread oracle h active input value) := by
  rw [matrix_pointer_closed p initial a b pre thread h.history.length input]
  exact buffer_access_valid p initial a b pre thread (matrixBuffer input)
    ⟨matrixCell p thread h.history.length input,
      matrix_cell_bound p initial a b pre thread oracle h active input⟩ value

abbrev boundedOutputAccess :=
  bufferAccess p .c
    ⟨row p thread*p.n.toNat+col p thread,
      matrix_cell_lt (active_row_lt p thread pre.rowNoWrap h.rowActive)
        (active_col_lt p thread pre.colNoWrap h.colActive)⟩
    (historyAccumulator h.history) (pre.noWrap .c)

theorem actual_output_access :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (outputAddress (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c)
      ⟨4,by decide,realBytes .f32 (historyAccumulator h.history)⟩ 4=
        .ok (boundedOutputAccess p initial a b pre thread oracle h) := by
  rw [output_pointer_closed p thread pre.rowNoWrap pre.colNoWrap]
  exact buffer_access_valid p initial a b pre thread .c
    ⟨row p thread*p.n.toNat+col p thread,
      matrix_cell_lt (active_row_lt p thread pre.rowNoWrap h.rowActive)
        (active_col_lt p thread pre.colNoWrap h.colActive)⟩
    (historyAccumulator h.history)

end Memory

#print axioms actual_input_access
#print axioms actual_output_access
end
end ScalarMatmul.NativeFrame
