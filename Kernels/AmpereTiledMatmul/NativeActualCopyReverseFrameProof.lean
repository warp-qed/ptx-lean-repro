import Kernels.AmpereTiledMatmul.NativeCopyAccessFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- These are the original copies with the actual Oracle payload and entire
actual next state. Only original Pre-derived source/destination allocation
facts are reused; the payload is never replaced by the expected input. -/

theorem actual_a_copy_reverse (p : Params) (c : Witness.ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (O : Oracle) (s next : MachineState)
    (sourcePointer : s.memoryPointer (geometry p) c.thread copyAInstruction.source=
      .ok (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val))
    (destinationPointer : s.memoryPointer (geometry p) c.thread copyAInstruction.destination=
      .ok ((sharedACopy p c.thread).setWidth 64))
    (eval : s.evalCpAsync (geometry p) c.thread larger O copyAInstruction=.ok next) :
    s.evalCpAsync (geometry p) c.thread (memory p) O copyAInstruction=.ok next := by
  obtain ⟨source,destination,count,read,write,query,hsource,hdestination,hcount,countLe,data,_⟩:=
    MachineState.evalCpAsync_inputs_and_data_provenance s next (geometry p) c.thread larger O copyAInstruction eval
  have sourceEq : source=pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val:=
    Except.ok.inj (hsource.symm.trans sourcePointer)
  have destinationEq : destination=(sharedACopy p c.thread).setWidth 64:=
    Except.ok.inj (hdestination.symm.trans destinationPointer)
  have countEq : count=16:=Except.ok.inj hcount.symm
  subst source;subst destination;subst count
  obtain ⟨payload,access,payloadSize,inputRead,sourceMade,_,_,writeMade⟩:=
    MachineState.CpAsyncDataEvidence.positive_source s (geometry p) c.thread larger O copyAInstruction
      _ _ 16 (by decide) read write query data
  obtain ⟨originalRead,oldSourceMade⟩:=a_copy_source_access p c slice payload payloadSize
  have sourceSame : originalRead=access:=Except.ok.inj
    ((extension.memoryAccess ((geometry p).threadId c.thread) .global _ payload 16 originalRead oldSourceMade).symm.trans sourceMade)
  subst originalRead
  let padded : EncodedScalar:=⟨16,by decide,paddedBytes payload.bytes 16⟩
  obtain ⟨originalWrite,oldWriteMade⟩:=a_copy_destination_access p c padded rfl
  have writeSame : originalWrite=write:=Except.ok.inj
    ((extension.memoryAccess ((geometry p).threadId c.thread) .sharedCTA _ padded 16 originalWrite oldWriteMade).symm.trans writeMade)
  subst originalWrite
  have oldInput : MachineState.readMemoryBytes (memory p) ((geometry p).threadId c.thread)
      O s.query .global (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val) 16 (by decide)=.ok (payload,query):=by
    rw [←extension.readMemoryBytes]
    exact inputRead
  have old:=MachineState.evalCpAsync_nonempty_input s (geometry p) c.thread (memory p) O copyAInstruction
    _ _ 16 (by decide) payload access write query rfl sourcePointer destinationPointer hcount
    (by decide) oldInput oldSourceMade oldWriteMade
  have current:=MachineState.evalCpAsync_nonempty_input s (geometry p) c.thread larger O copyAInstruction
    _ _ 16 (by decide) payload access write query rfl sourcePointer destinationPointer hcount
    (by decide) inputRead sourceMade writeMade
  exact (old.trans current.symm).trans eval

theorem actual_b_copy_reverse (p : Params) (c : Witness.ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (O : Oracle) (s next : MachineState)
    (sourcePointer : s.memoryPointer (geometry p) c.thread copyBInstruction.source=
      .ok (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val))
    (destinationPointer : s.memoryPointer (geometry p) c.thread copyBInstruction.destination=
      .ok ((sharedBCopy p c.thread).setWidth 64))
    (eval : s.evalCpAsync (geometry p) c.thread larger O copyBInstruction=.ok next) :
    s.evalCpAsync (geometry p) c.thread (memory p) O copyBInstruction=.ok next := by
  obtain ⟨source,destination,count,read,write,query,hsource,hdestination,hcount,countLe,data,_⟩:=
    MachineState.evalCpAsync_inputs_and_data_provenance s next (geometry p) c.thread larger O copyBInstruction eval
  have sourceEq : source=pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val:=
    Except.ok.inj (hsource.symm.trans sourcePointer)
  have destinationEq : destination=(sharedBCopy p c.thread).setWidth 64:=
    Except.ok.inj (hdestination.symm.trans destinationPointer)
  have countEq : count=8:=Except.ok.inj hcount.symm
  subst source;subst destination;subst count
  obtain ⟨payload,access,payloadSize,inputRead,sourceMade,_,_,writeMade⟩:=
    MachineState.CpAsyncDataEvidence.positive_source s (geometry p) c.thread larger O copyBInstruction
      _ _ 8 (by decide) read write query data
  obtain ⟨originalRead,oldSourceMade⟩:=b_copy_source_access p c slice payload payloadSize
  have sourceSame : originalRead=access:=Except.ok.inj
    ((extension.memoryAccess ((geometry p).threadId c.thread) .global _ payload 8 originalRead oldSourceMade).symm.trans sourceMade)
  subst originalRead
  let padded : EncodedScalar:=⟨8,by decide,paddedBytes payload.bytes 8⟩
  obtain ⟨originalWrite,oldWriteMade⟩:=b_copy_destination_access p c padded rfl
  have writeSame : originalWrite=write:=Except.ok.inj
    ((extension.memoryAccess ((geometry p).threadId c.thread) .sharedCTA _ padded 8 originalWrite oldWriteMade).symm.trans writeMade)
  subst originalWrite
  have oldInput : MachineState.readMemoryBytes (memory p) ((geometry p).threadId c.thread)
      O s.query .global (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val) 8 (by decide)=.ok (payload,query):=by
    rw [←extension.readMemoryBytes]
    exact inputRead
  have old:=MachineState.evalCpAsync_nonempty_input s (geometry p) c.thread (memory p) O copyBInstruction
    _ _ 8 (by decide) payload access write query rfl sourcePointer destinationPointer hcount
    (by decide) oldInput oldSourceMade oldWriteMade
  have current:=MachineState.evalCpAsync_nonempty_input s (geometry p) c.thread larger O copyBInstruction
    _ _ 8 (by decide) payload access write query rfl sourcePointer destinationPointer hcount
    (by decide) inputRead sourceMade writeMade
  exact (old.trans current.symm).trans eval

#print axioms actual_a_copy_reverse
#print axioms actual_b_copy_reverse
end AmpereTiledMatmul.NativeFrame
