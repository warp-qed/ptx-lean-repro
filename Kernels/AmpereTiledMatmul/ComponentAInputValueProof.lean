import Kernels.AmpereTiledMatmul.SharedCopyByteResolutionProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every byte of an actual A ldmatrix component equals its original input
byte, fetched by the actual same-slice peer copy. No expected read value or
external noMixed premise is supplied. -/
theorem actual_a_component_input_bytes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16)
    (s : MachineState) (d : MachineState.LdMatrixData loadAInstruction)
    (pc : s.pc=82) (clock : s.instruction=75+15*slice+8) (controlId readId : Nat)
    (control : (w.graph e).ldMatrix? controlId=
      some (⟨(geometry p).threadId thread,s.instruction,0,0⟩,d.record s))
    (matrix : Fin 4) (half : Fin 2)
    (reading : (w.graph e).event? readId=some
      (d.readEvent s (geometry p) thread (ldMatrixComponentIndex .four matrix half)))
    (size : (d.accesses (ldMatrixComponentIndex .four matrix half)).footprint.size=2) :
    ∀ i : Fin (d.accesses (ldMatrixComponentIndex .four matrix half)).footprint.size,
      (d.accesses (ldMatrixComponentIndex .four matrix half)).payload i=
        initial ⟨0,aCopyByteOffset p
          (warpPeer p thread (aComponentProducer ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩))
          slice (aComponentCopyByte ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩ (i.cast size))⟩ := by
  let element : Fin 8:=⟨2*matrix.val+half.val,by omega⟩
  let producer:=warpPeer p thread (aComponentProducer ((geometry p).threadId thread).lane element)
  have producerActive : tileInactive p producer p.m p.n=false:=
    (warp_peer_activity p thread _ pre.fullWarps.2).trans active
  obtain ⟨writeA,writeB,sizeA,sizeB,effectA,effectB,eventA,eventB,actualA,actualB,classA,classB,valuesA,valuesB⟩:=
    consistent_actual_slice_copy_write_classes p profile initial a b pre e consistent complete w constraints producer producerActive slice before
  let component:=ldMatrixComponentIndex .four matrix half
  let readAccess:=d.accesses component
  let readEvent:=d.readEvent s (geometry p) thread component
  have readClass : SharedReadAt p thread (75+15*slice+8) readEvent readAccess:=by
    refine ⟨size,rfl,component.val+1,(d.order.rank component).val+1,?_⟩
    change EventOrigin.program ⟨(geometry p).threadId thread,s.instruction,component.val+1,(d.order.rank component).val+1⟩=
      .program ⟨(geometry p).threadId thread,75+15*slice+8,component.val+1,(d.order.rank component).val+1⟩
    rw [clock]
  have currentClass : SharedCopyWriteAt p producer false (75+15*slice+3) eventA writeA:=by
    have instruction : 78+15*slice=75+15*slice+3:=by omega
    rw [instruction] at classA
    exact classA
  have readSpace:=(actual_a_component_address p profile initial a b pre e consistent complete w constraints
    thread s d pc controlId control matrix half).1
  intro i
  obtain ⟨j,indexEq,byteEq⟩:=actual_a_component_copy_byte p profile initial a b pre e consistent complete w constraints
    thread s d pc controlId control matrix half size (78+15*slice) eventA writeA classA i
  let byte : PhysicalByte:=⟨4+((geometry p).threadId producer).cta.block,writeA.footprint.base.toNat+j.val⟩
  have resolved:=classified_shared_copy_byte_resolved p producer pre.fullWarps.2 false (78+15*slice) eventA writeA classA j
  have currentPhysical : writeA.atPhysical (memory p).layout byte (writeA.payload j):=
    ⟨writeA.footprint.byteAt j,writeA.atAddress_byteAt j,resolved⟩
  have readPhysical : readAccess.atPhysical (memory p).layout byte (readAccess.payload i):=
    ⟨readAccess.footprint.byteAt i,readAccess.atAddress_byteAt i,by rw [byteEq];exact resolved⟩
  have recovered:=current_slice_shared_read_value p profile initial a b pre e consistent complete w constraints
    producer thread producerActive active slice before false false effectA readId eventA readEvent
    writeA readAccess actualA reading currentClass readClass readSpace byte (writeA.payload j) (readAccess.payload i)
    currentPhysical readPhysical
  have selected : j.cast sizeA=aComponentCopyByte ((geometry p).threadId thread).lane element (i.cast size):=
    Fin.ext indexEq
  simpa only [selected] using recovered.trans (valuesA j)

#print axioms actual_a_component_input_bytes
end AmpereTiledMatmul.Verification
