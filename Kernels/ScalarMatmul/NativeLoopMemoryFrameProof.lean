import Kernels.ScalarMatmul.NativeLoopAccessFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- Isolate register-pointer reduction from the large actual source state. -/
private theorem register_pointer (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (r : Register) (raw : BitVec 64)
    (value : s.registers r=some (.bits 64 raw)) :
    s.memoryPointer (geometry p) thread ⟨.register r,0⟩=.ok raw := by
  simp [MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,value,
    pure,bind,Except.bind,Except.pure]

section Memory
variable (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle)

/-- The actual final store succeeds under the ORIGINAL allocation checks.
Its value is the actual arbitrary-history accumulator, not the desired Post.
A compatible larger environment preserves the whole state and emitted write. -/
theorem finish_store_correspondence (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) :
    (finishState p thread oracle h 4).evalStore (geometry p) thread (memory p) outputStore=
      .ok (outputResult p thread (finishState p thread oracle h 4)
        (boundedOutputAccess p initial a b pre thread oracle h)) ∧
    (finishState p thread oracle h 4).evalStore (geometry p) thread larger outputStore=
      .ok (outputResult p thread (finishState p thread oracle h 4)
        (boundedOutputAccess p initial a b pre thread oracle h)) := by
  let current := finishState p thread oracle h 4
  let raw := outputAddress (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c
  let value := historyAccumulator h.history
  let write := boundedOutputAccess p initial a b pre thread oracle h
  have registers := finish_store_registers p thread oracle h
  have pointer : current.memoryPointer (geometry p) thread outputStore.address=.ok raw :=
    register_pointer p thread current 17 raw registers.1
  have old : current.evalStore (geometry p) thread (memory p) outputStore=
      .ok (outputResult p thread current write) :=
    actual_output_store p thread current raw value write pointer registers.2
      (actual_output_access p initial a b pre thread oracle h)
  exact ⟨old,extension.evalStore current (outputResult p thread current write) (geometry p) thread outputStore old⟩
end Memory

#print axioms finish_store_correspondence
end
end ScalarMatmul.NativeFrame
