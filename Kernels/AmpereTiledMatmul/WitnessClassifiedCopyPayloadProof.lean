import Kernels.AmpereTiledMatmul.WitnessSharedByteForwardProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Bind ANY actual classified copy destination to its successful original
payload constructor, using independently checked actual origin uniqueness. -/
theorem classified_a_payload_made (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (w : ConsistencyWitness) (id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph (observed p profile c.initial c.a c.b c.pre)).event? id=some event)
    (classified : SharedCopyWriteAt p c.thread false (78+15*slice.val) event access) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
      ((sharedACopy p c.thread).setWidth 64) (aPayload p c slice) 16=.ok access := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=w.graph e
  obtain ⟨writeA,writeB,idA,idB,madeA,madeB,actualA,actualB⟩:=
    actual_source_copy_data p profile c slice w
  have unique : g.uniqueAsyncOrigins:=
    observed_async_origins p profile c.initial c.a c.b c.pre w.rf w.co w.sc
  have sameId : id=idA:=g.async_origin_identity_is_unique unique id idA event _
    ((geometry p).threadId c.thread) (78+15*slice.val) 0 1 found actualA classified.1 rfl
  have known:=classified_copy_memory p profile c.initial e w c.thread false _ id event access found classified
  change g.event? idA=some _ at actualA
  have other : g.memory? idA=some
      ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,none,some writeA⟩:=by
    simp [ExecutionGraph.memory?,actualA,Event.memory?]
  rw [sameId] at known
  have accessEq : access=writeA:=
    Option.some.inj (congrArg MemoryOperation.write (Option.some.inj (known.symm.trans other)))
  subst access
  exact madeA

/-- Bind ANY actual classified copy destination to its successful original
payload constructor, using independently checked actual origin uniqueness. -/
theorem classified_b_payload_made (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (w : ConsistencyWitness) (id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph (observed p profile c.initial c.a c.b c.pre)).event? id=some event)
    (classified : SharedCopyWriteAt p c.thread true (79+15*slice.val) event access) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
      ((sharedBCopy p c.thread).setWidth 64) (bPayload p c slice) 8=.ok access := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=w.graph e
  obtain ⟨writeA,writeB,idA,idB,madeA,madeB,actualA,actualB⟩:=
    actual_source_copy_data p profile c slice w
  have unique : g.uniqueAsyncOrigins:=
    observed_async_origins p profile c.initial c.a c.b c.pre w.rf w.co w.sc
  have sameId : id=idB:=g.async_origin_identity_is_unique unique id idB event _
    ((geometry p).threadId c.thread) (79+15*slice.val) 0 1 found actualB classified.1 rfl
  have known:=classified_copy_memory p profile c.initial e w c.thread true _ id event access found classified
  change g.event? idB=some _ at actualB
  have other : g.memory? idB=some
      ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,none,some writeB⟩:=by
    simp [ExecutionGraph.memory?,actualB,Event.memory?]
  rw [sameId] at known
  have accessEq : access=writeB:=
    Option.some.inj (congrArg MemoryOperation.write (Option.some.inj (known.symm.trans other)))
  subst access
  exact madeB

#print axioms classified_a_payload_made
#print axioms classified_b_payload_made
end AmpereTiledMatmul.Witness
