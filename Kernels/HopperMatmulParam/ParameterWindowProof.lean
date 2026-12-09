import Kernels.HopperMatmulParam.SourcePrefixProof
import Kernels.HopperMatmulParam.ParameterInputProof
import Common.Proof.Execution.Memory.ParameterAddressRules
namespace HopperMatmulParam
open PTX.Model

/-- This owner fact comes from the actual launch geometry. -/
theorem parameter_window_owner (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    p.parameterWindow.owner.includes ((geometry p).threadId thread):=by
  rw [pre.parameterOwner]
  simp [WindowOwner.includes,ThreadId.launch,geometry,LaunchGeometry.threadId]

theorem parameter_alias_at (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (offset : Nat) (bound : offset<p.parameterWindow.size) :
    (memory p initial).addressing.entryParameterAddress ((geometry p).threadId thread) .generic
      (p.parameterWindow.base+BitVec.ofNat 64 offset)=
      .ok (some ⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 offset⟩):=by
  apply AddressModel.entryParameterAddress_single_window (memory p initial).addressing
    ((geometry p).threadId thread) p.parameterWindow rfl rfl pre.parameterSource
  · simpa [geometry,LaunchGeometry.threadId] using pre.parameterTarget
  · exact parameter_window_owner p initial a b pre thread
  · exact bound

/-- Pre implies that each actual source cvta instruction succeeds; success
is constructed from the launch window rather than assumed. -/
theorem descriptor_conversion_exists (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (slot : Fin 2) :
    ∃ next,state.evalCvtaParam (geometry p) thread (memory p initial)
        (descriptorConversion slot)=.ok next ∧
      next.registers (20+slot.val)=some (.bits 64
        (p.parameterWindow.base+BitVec.ofNat 64 (128*slot.val))) ∧
      next.query=state.query ∧ next.events=state.events ∧
      next=state.advance.write (20+slot.val) (.bits 64
        (p.parameterWindow.base+BitVec.ofNat 64 (128*slot.val))):=by
  have owner:=parameter_window_owner p initial a b pre thread
  have within : 128*slot.val<p.parameterWindow.size:=by
    have cap:=pre.parameterCapacity
    have bound:=slot.isLt
    omega
  have target : p.parameterWindow.target=.kernelParam
      ((geometry p).threadId thread).cta.cluster.device
      ((geometry p).threadId thread).cta.cluster.grid:=by
    simpa [geometry,LaunchGeometry.threadId] using pre.parameterTarget
  have constructed:=AddressModel.parameterToGeneric_single_window
    (memory p initial).addressing ((geometry p).threadId thread) p.parameterWindow
    rfl rfl rfl pre.parameterSource target owner (128*slot.val) within
  have actualInput : ∃ converted : (memory p initial).addressing.ParameterGenericAddress
      ((geometry p).threadId thread)
      (AddressModel.directTarget ((geometry p).threadId thread) .param
        ((memory p initial).addressing.widths.paramWidth.truncate
          ((BitVec.ofNat 64 (128*slot.val)).setWidth 64))),
      (memory p initial).addressing.parameterToGeneric ((geometry p).threadId thread)
        ((BitVec.ofNat 64 (128*slot.val)).setWidth 64)=.ok converted ∧
      converted.address=p.parameterWindow.base+BitVec.ofNat 64 (128*slot.val):=by
    rw [BitVec.setWidth_eq]
    exact constructed
  obtain ⟨converted,conversion,address⟩:=actualInput
  refine ⟨state.advance.write (20+slot.val) (.bits 64 converted.address),?_,?_,rfl,rfl,?_⟩
  · have fit : converted.address.toNat<2^64:=converted.address.isLt
    have typed : MachineState.bits 64 (.bits 64 (BitVec.ofNat 64 (128*slot.val)))=
        .ok (BitVec.ofNat 64 (128*slot.val)):=rfl
    simp only [MachineState.evalCvtaParam,descriptorConversion,AddressWidth.bits,
      MachineState.operand,bind,Except.bind,typed,BitVec.setWidth_eq,conversion,
      Except.mapError,pure,Except.pure,fit,↓reduceIte]
  · simp [MachineState.write,PTX.put,address]
  · rw [address]

/-- Both 128-byte by-value descriptors satisfy the actual memory constructor's
whole-span source check, for every original Pre and every thread. -/
theorem descriptor_input_span (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (slot : Fin 2) :
    (memory p initial).addressing.parameterSpanCompatible ((geometry p).threadId thread) .generic
      (p.parameterWindow.base+BitVec.ofNat 64 (128*slot.val)) 128=true:=by
  apply AddressModel.parameterSpanCompatible_single_window (memory p initial).addressing
    ((geometry p).threadId thread) p.parameterWindow rfl rfl pre.parameterSource
  · simpa [geometry,LaunchGeometry.threadId] using pre.parameterTarget
  · exact parameter_window_owner p initial a b pre thread
  · decide
  · have cap:=pre.parameterCapacity
    have bound:=slot.isLt
    omega

#print axioms parameter_alias_at
#print axioms descriptor_conversion_exists
#print axioms descriptor_input_span
end HopperMatmulParam
