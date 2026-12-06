import Kernels.HopperMatmulParam.PrefillProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def inputMap (p : Params) (role : Fin 2) : TensorMap2D:=
  if role.val=0 then aMap p else bMap p

/-- Both actual generic aliases read the immutable 128-byte host object.
The data Oracle is arbitrary and the descriptor consumes no query. -/
theorem fixed_descriptor_input (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (query : Nat) (role : Fin 2) :
    MachineState.readTensorMapInput (memory p initial) ((geometry p).threadId thread) oracle query
      .generic (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))=
      .ok (inputMap p role,query):=by
  have bound : 128*role.val<p.parameterWindow.size:=by
    have cap:=pre.parameterCapacity
    have roleBound:=role.isLt
    omega
  have resolvedInput:=parameter_alias_at p initial a b pre thread (128*role.val) bound
  fin_cases role
  · exact MachineState.readTensorMapInput_fixed _ _ _ _ _ _ _ _ _ resolvedInput
      (parameter_mapA p initial a b pre)
  · exact MachineState.readTensorMapInput_fixed _ _ _ _ _ _ _ _ _ resolvedInput
      (parameter_mapB p initial a b pre)

/-- Extract the actual transfer's complete data events with the host map and
actual unchanged descriptor cursor. This applies at both prefill and refill
sites once their register invariant supplies the real descriptor pointer. -/
theorem TmaTransfer.fixed_descriptor_data (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (spec : Tma2DInstruction)
    (state next : MachineState) (transfer : TmaTransfer p initial thread oracle spec state next)
    (role : Fin 2)
    (pointer : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))) :
    ∃ (x y : BitVec 32) (destination : BitVec 64) (barrier : ByteAddress)
      (descriptor : Event SymbolicByte) (effects : List (Event SymbolicByte)) (query : Nat),
      (state.operand (geometry p) thread spec.x >>= MachineState.bits 32)=.ok x ∧
      (state.operand (geometry p) thread spec.y >>= MachineState.bits 32)=.ok y ∧
      state.memoryPointer (geometry p) thread spec.destination=.ok destination ∧
      state.mbarrierAddress (geometry p) thread (memory p initial)
        ⟨spec.barrierSpace,spec.barrier,.release,.cluster,
          .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 (inputMap p role).transferBytes)))⟩=
        .ok barrier ∧
      state.tensorMapRead (geometry p) thread (memory p initial) spec (inputMap p role)=
        .ok descriptor ∧
      state.tma2DElements (geometry p) thread (memory p initial) oracle spec (inputMap p role)
        x.toInt y.toInt destination state.query=.ok (query,effects) ∧
      next.events=state.events++tma2DEvents ((geometry p).threadId thread) state.instruction
        barrier (inputMap p role) descriptor effects ∧ next.query=query:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    ⟨address,actualPointer,input⟩,hx,hy,hd,hb,descriptorRead,elements,events,queries⟩:=transfer.data
  have addressEq : address=p.parameterWindow.base+BitVec.ofNat 64 (128*role.val):=
    Except.ok.inj (actualPointer.symm.trans pointer)
  subst address
  have known:=fixed_descriptor_input p initial a b pre thread oracle state.query role
  have same : (map,firstDataQuery)=(inputMap p role,state.query):=
    Except.ok.inj (input.symm.trans known)
  have mapEq:=congrArg Prod.fst same
  have queryEq:=congrArg Prod.snd same
  dsimp only at mapEq queryEq
  subst map
  subst firstDataQuery
  exact ⟨x,y,destination,barrier,descriptor,effects,query,hx,hy,hd,hb,descriptorRead,
    elements,events,queries⟩

/-- Prefix events remain in the actual result of a transfer. -/
theorem TmaTransfer.events_subset {p : Params} {initial : InitialMemory}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {spec : Tma2DInstruction}
    {state next : MachineState} (transfer : TmaTransfer p initial thread oracle spec state next) :
    state.events⊆next.events:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    input,hx,hy,hd,hb,descriptorRead,elements,events,queries⟩:=transfer.data
  rw [events]
  exact List.subset_append_left _ _

#print axioms TmaTransfer.events_subset
#print axioms fixed_descriptor_input
#print axioms TmaTransfer.fixed_descriptor_data
end HopperMatmulParam
