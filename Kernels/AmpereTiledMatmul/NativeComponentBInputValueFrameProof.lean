import Kernels.AmpereTiledMatmul.NativeComponentBCopyByteFrameProof
import Kernels.AmpereTiledMatmul.NativeCurrentSliceReadValueFrameProof
import Kernels.AmpereTiledMatmul.ComponentBInputValueProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Actual ldMatrix input bytes are recovered from the real same-slice
peer copy and proved current-byte read laws,not a chosen read Oracle or Pre. -/
theorem actual_b_component_input_bytes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16)
    (s : MachineState) (d : MachineState.LdMatrixData loadBInstruction)
    (pc : s.pc=83) (clock : s.instruction=75+15*slice+9) (controlId readId : Nat)
    (control : (w.graph e).ldMatrix? controlId=
      some (⟨(geometry p).threadId thread,s.instruction,0,0⟩,d.record s))
    (matrix : Fin 2) (half : Fin 2)
    (reading : (w.graph e).event? readId=some
      (d.readEvent s (geometry p) thread (ldMatrixComponentIndex .two matrix half)))
    (size : (d.accesses (ldMatrixComponentIndex .two matrix half)).footprint.size=2) :
    ∀ i : Fin (d.accesses (ldMatrixComponentIndex .two matrix half)).footprint.size,
      (d.accesses (ldMatrixComponentIndex .two matrix half)).payload i=
        initial ⟨1,bCopyByteOffset p
          (warpPeer p thread (bComponentProducer ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩))
          slice (bComponentCopyByte ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩ (i.cast size))⟩ := by
  let element : Fin 4:=⟨2*matrix.val+half.val,by omega⟩
  let producer:=warpPeer p thread (bComponentProducer ((geometry p).threadId thread).lane element)
  have producerActive : tileInactive p producer p.m p.n=false:=
    (warp_peer_activity p thread _ pre.fullWarps.2).trans active
  obtain ⟨writeA,writeB,sizeA,sizeB,effectA,effectB,eventA,eventB,actualA,actualB,classA,classB,valuesA,valuesB⟩:=
    actual_slice_copy_write_classes p profile initial a b pre larger extension e complete w constraints producer producerActive slice before
  let component:=ldMatrixComponentIndex .two matrix half
  let readAccess:=d.accesses component
  let readEvent:=d.readEvent s (geometry p) thread component
  have readClass : SharedReadAt p thread (75+15*slice+9) readEvent readAccess:=by
    refine ⟨size,rfl,component.val+1,(d.order.rank component).val+1,?_⟩
    change EventOrigin.program ⟨(geometry p).threadId thread,s.instruction,component.val+1,(d.order.rank component).val+1⟩=
      .program ⟨(geometry p).threadId thread,75+15*slice+9,component.val+1,(d.order.rank component).val+1⟩
    rw [clock]
  have currentClass : SharedCopyWriteAt p producer true (75+15*slice+4) eventB writeB:=by
    have instruction : 79+15*slice=75+15*slice+4:=by omega
    rw [instruction] at classB
    exact classB
  have readSpace:=(actual_b_component_address p profile initial a b pre larger extension e complete w constraints
    thread s d pc controlId control matrix half).1
  intro i
  obtain ⟨j,indexEq,byteEq⟩:=actual_b_component_copy_byte p profile initial a b pre larger extension e complete w constraints
    thread s d pc controlId control matrix half size (79+15*slice) eventB writeB classB i
  let byte : PhysicalByte:=⟨4+((geometry p).threadId producer).cta.block,writeB.footprint.base.toNat+j.val⟩
  have resolved:=classified_shared_copy_byte_resolved p producer pre.fullWarps.2 true (79+15*slice) eventB writeB classB j
  have currentPhysical : writeB.atPhysical (memory p).layout byte (writeB.payload j):=
    ⟨writeB.footprint.byteAt j,writeB.atAddress_byteAt j,resolved⟩
  have readPhysical : readAccess.atPhysical (memory p).layout byte (readAccess.payload i):=
    ⟨readAccess.footprint.byteAt i,readAccess.atAddress_byteAt i,by rw [byteEq];exact resolved⟩
  have recovered:=current_slice_shared_read_value p profile initial a b pre larger extension e complete w constraints
    producer thread producerActive active slice before true true effectB readId eventB readEvent
    writeB readAccess actualB reading currentClass readClass readSpace byte (writeB.payload j) (readAccess.payload i)
    currentPhysical readPhysical
  have selected : j.cast sizeB=bComponentCopyByte ((geometry p).threadId thread).lane element (i.cast size):=
    Fin.ext indexEq
  simpa only [selected] using recovered.trans (valuesB j)

#print axioms actual_b_component_input_bytes
end AmpereTiledMatmul.NativeFrame
