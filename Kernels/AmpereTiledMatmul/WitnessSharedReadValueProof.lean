import Kernels.AmpereTiledMatmul.WitnessSharedSourceProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem ranked_a_read_value (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 8) (read : Nat)
    (event : Event SymbolicByte) (byte : PhysicalByte) (value : SymbolicByte) (source : WriteSource)
    (found : (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).event? read=some event)
    (origin : event.origin=.program
      ⟨(geometry p).threadId c.thread,83+15*slice.val,component.val+1,component.val+1⟩)
    (physical : (aMatrixAccess p c slice component).atPhysical (memory p).layout byte value)
    (selected : (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).rf byte source read) :
    (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).toByteGraph.sourceValue byte source value := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=rankedGraph p e
  let w:=rankedWitness p e
  let producer:=warpPeer p c.thread (aComponentProducer ((geometry p).threadId c.thread).lane component)
  have active : tileInactive p producer p.m p.n=false:=
    (warp_peer_activity p c.thread _ c.pre.fullWarps.2).trans c.active
  let supplier : ActiveInput p:=⟨c.initial,c.a,c.b,c.pre,producer,active⟩
  obtain ⟨current,access,here,classified,written⟩:=a_read_current_copy p profile c slice component w byte value physical
  have memory:=classified_copy_memory p profile c.initial e w producer false _ current _ access here classified
  have writtenPhysical:=weak_store_byte_physical g current ((geometry p).threadId producer)
    access memory byte value written
  have point:=program_point_of_origin g read event _ found origin
  have phase : component.val+1≤8:=by have bound:=component.isLt;omega
  have sourceCurrent:=ranked_shared_source_current p profile supplier slice false false current read _ access
    ⟨(geometry p).threadId c.thread,83+15*slice.val,component.val+1,component.val+1⟩
    byte value here classified writtenPhysical point rfl phase
  have same : source=.event current:=selected.1.trans sourceCurrent
  rw [same]
  exact written

theorem ranked_b_read_value (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 4) (read : Nat)
    (event : Event SymbolicByte) (byte : PhysicalByte) (value : SymbolicByte) (source : WriteSource)
    (found : (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).event? read=some event)
    (origin : event.origin=.program
      ⟨(geometry p).threadId c.thread,84+15*slice.val,component.val+1,component.val+1⟩)
    (physical : (bMatrixAccess p c slice component).atPhysical (memory p).layout byte value)
    (selected : (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).rf byte source read) :
    (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).toByteGraph.sourceValue byte source value := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=rankedGraph p e
  let w:=rankedWitness p e
  let producer:=warpPeer p c.thread (bComponentProducer ((geometry p).threadId c.thread).lane component)
  have active : tileInactive p producer p.m p.n=false:=
    (warp_peer_activity p c.thread _ c.pre.fullWarps.2).trans c.active
  let supplier : ActiveInput p:=⟨c.initial,c.a,c.b,c.pre,producer,active⟩
  obtain ⟨current,access,here,classified,written⟩:=b_read_current_copy p profile c slice component w byte value physical
  have memory:=classified_copy_memory p profile c.initial e w producer true _ current _ access here classified
  have writtenPhysical:=weak_store_byte_physical g current ((geometry p).threadId producer)
    access memory byte value written
  have point:=program_point_of_origin g read event _ found origin
  have phase : component.val+1≤8:=by have bound:=component.isLt;omega
  have sourceCurrent:=ranked_shared_source_current p profile supplier slice true true current read _ access
    ⟨(geometry p).threadId c.thread,84+15*slice.val,component.val+1,component.val+1⟩
    byte value here classified writtenPhysical point rfl phase
  have same : source=.event current:=selected.1.trans sourceCurrent
  rw [same]
  exact written

#print axioms ranked_a_read_value
#print axioms ranked_b_read_value
end AmpereTiledMatmul.Witness
