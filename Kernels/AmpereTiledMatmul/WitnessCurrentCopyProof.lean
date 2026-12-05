import Kernels.AmpereTiledMatmul.WitnessReadProducerProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A matching current-slice copy is a REAL write in the SAME graph and
contains this actual ldmatrix byte value. No RF/source/value axiom is assumed. -/
theorem a_read_current_copy (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 8) (w : ConsistencyWitness)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (aMatrixAccess p c slice component).atPhysical (memory p).layout byte value) :
    let producer:=warpPeer p c.thread (aComponentProducer ((geometry p).threadId c.thread).lane component)
    ∃ (id : Nat) (access : MemoryAccess SymbolicByte),
      (w.graph (observed p profile c.initial c.a c.b c.pre)).event? id=some
        ⟨.asynchronous ((geometry p).threadId producer) (78+15*slice.val) 0 1,
          .memory ⟨.gpuThread ((geometry p).threadId producer),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩ ∧
      SharedCopyWriteAt p producer false (78+15*slice.val)
        ⟨.asynchronous ((geometry p).threadId producer) (78+15*slice.val) 0 1,
          .memory ⟨.gpuThread ((geometry p).threadId producer),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩ access ∧
      (w.graph (observed p profile c.initial c.a c.b c.pre)).toByteGraph.writes id byte value := by
  dsimp only
  let producer:=warpPeer p c.thread (aComponentProducer ((geometry p).threadId c.thread).lane component)
  have active : tileInactive p producer p.m p.n=false:=
    (warp_peer_activity p c.thread _ c.pre.fullWarps.2).trans c.active
  let supplier : ActiveInput p:=⟨c.initial,c.a,c.b,c.pre,producer,active⟩
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=w.graph e
  obtain ⟨writeA,writeB,idA,idB,madeA,madeB,actualA,actualB⟩:=
    actual_source_copy_data p profile supplier slice w
  dsimp only [supplier] at madeA madeB actualA actualB
  obtain ⟨i,byteEq,valueEq⟩:=a_matrix_read_producer_byte p c slice component byte value physical
  let copyByte:=aComponentCopyByte ((geometry p).threadId c.thread).lane component i
  let raw:=(sharedACopy p producer).setWidth 64
  have bounds:=a_destination_bounds p supplier
  change raw.toNat%16=0 ∧ raw.toNat+16≤768*p.warps at bounds
  have small : raw.toNat<2^32:=by
    have hw:=c.pre.fullWarps.2
    omega
  have matchingByte : byte=⟨4+((geometry p).threadId producer).cta.block,raw.toNat+copyByte.val⟩:=by
    simpa only [producer,raw,copyByte,warp_peer_cta,BitVec.toNat_setWidth_of_le (show 32≤64 by decide)] using byteEq
  have payloadEq : (aPayload p supplier slice).bytes copyByte=value:=valueEq.symm
  have writtenPhysical:=shared_constructed_byte_at p producer raw (aPayload p supplier slice) 16
    writeA small bounds.2 madeA copyByte
  rw [← matchingByte,payloadEq] at writtenPhysical
  obtain ⟨address,resolved,space,base,size,_,_⟩:=MachineState.makeMemoryAccess_sound (memory p)
    ((geometry p).threadId producer) .sharedCTA raw (aPayload p supplier slice) 16 writeA madeA
  have expected : (memory p).addressing.resolve ((geometry p).threadId producer) .sharedCTA raw=
      some ⟨.shared ((geometry p).threadId producer).cta,AddressWidth.b32.truncate raw⟩:=rfl
  have same:=Option.some.inj (resolved.symm.trans expected)
  subst address
  change g.event? idA=some _ at actualA
  have memory : g.memory? idA=some
      ⟨.gpuThread ((geometry p).threadId producer),.store,⟨.weak,none,.generic⟩,none,some writeA⟩:=by
    simp [ExecutionGraph.memory?,actualA,Event.memory?]
  exact ⟨idA,writeA,actualA,⟨rfl,rfl,space,size,base⟩,
    ⟨_,memory,writeA,rfl,writtenPhysical⟩⟩

/-- A matching current-slice copy is a REAL write in the SAME graph and
contains this actual ldmatrix byte value. No RF/source/value axiom is assumed. -/
theorem b_read_current_copy (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 4) (w : ConsistencyWitness)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (bMatrixAccess p c slice component).atPhysical (memory p).layout byte value) :
    let producer:=warpPeer p c.thread (bComponentProducer ((geometry p).threadId c.thread).lane component)
    ∃ (id : Nat) (access : MemoryAccess SymbolicByte),
      (w.graph (observed p profile c.initial c.a c.b c.pre)).event? id=some
        ⟨.asynchronous ((geometry p).threadId producer) (79+15*slice.val) 0 1,
          .memory ⟨.gpuThread ((geometry p).threadId producer),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩ ∧
      SharedCopyWriteAt p producer true (79+15*slice.val)
        ⟨.asynchronous ((geometry p).threadId producer) (79+15*slice.val) 0 1,
          .memory ⟨.gpuThread ((geometry p).threadId producer),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩ access ∧
      (w.graph (observed p profile c.initial c.a c.b c.pre)).toByteGraph.writes id byte value := by
  dsimp only
  let producer:=warpPeer p c.thread (bComponentProducer ((geometry p).threadId c.thread).lane component)
  have active : tileInactive p producer p.m p.n=false:=
    (warp_peer_activity p c.thread _ c.pre.fullWarps.2).trans c.active
  let supplier : ActiveInput p:=⟨c.initial,c.a,c.b,c.pre,producer,active⟩
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=w.graph e
  obtain ⟨writeA,writeB,idA,idB,madeA,madeB,actualA,actualB⟩:=
    actual_source_copy_data p profile supplier slice w
  dsimp only [supplier] at madeA madeB actualA actualB
  obtain ⟨i,byteEq,valueEq⟩:=b_matrix_read_producer_byte p c slice component byte value physical
  let copyByte:=bComponentCopyByte ((geometry p).threadId c.thread).lane component i
  let raw:=(sharedBCopy p producer).setWidth 64
  have bounds:=b_destination_bounds p supplier
  change raw.toNat%8=0 ∧ raw.toNat+8≤768*p.warps at bounds
  have small : raw.toNat<2^32:=by
    have hw:=c.pre.fullWarps.2
    omega
  have matchingByte : byte=⟨4+((geometry p).threadId producer).cta.block,raw.toNat+copyByte.val⟩:=by
    simpa only [producer,raw,copyByte,warp_peer_cta,BitVec.toNat_setWidth_of_le (show 32≤64 by decide)] using byteEq
  have payloadEq : (bPayload p supplier slice).bytes copyByte=value:=valueEq.symm
  have writtenPhysical:=shared_constructed_byte_at p producer raw (bPayload p supplier slice) 8
    writeB small bounds.2 madeB copyByte
  rw [← matchingByte,payloadEq] at writtenPhysical
  obtain ⟨address,resolved,space,base,size,_,_⟩:=MachineState.makeMemoryAccess_sound (memory p)
    ((geometry p).threadId producer) .sharedCTA raw (bPayload p supplier slice) 8 writeB madeB
  have expected : (memory p).addressing.resolve ((geometry p).threadId producer) .sharedCTA raw=
      some ⟨.shared ((geometry p).threadId producer).cta,AddressWidth.b32.truncate raw⟩:=rfl
  have same:=Option.some.inj (resolved.symm.trans expected)
  subst address
  change g.event? idB=some _ at actualB
  have memory : g.memory? idB=some
      ⟨.gpuThread ((geometry p).threadId producer),.store,⟨.weak,none,.generic⟩,none,some writeB⟩:=by
    simp [ExecutionGraph.memory?,actualB,Event.memory?]
  exact ⟨idB,writeB,actualB,⟨rfl,rfl,space,size,base⟩,
    ⟨_,memory,writeB,rfl,writtenPhysical⟩⟩

#print axioms a_read_current_copy
#print axioms b_read_current_copy
end AmpereTiledMatmul.Witness
