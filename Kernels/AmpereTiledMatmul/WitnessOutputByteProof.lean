import Kernels.AmpereTiledMatmul.WitnessOutputEventProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Forward physical bytes of every successful original C store, including
the actual event identity. No Observer/ValueAgreement premise occurs. -/
theorem actual_output_byte_write (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (i : Fin 4) (byte : Fin 4) (w : ConsistencyWitness) :
    ∃ id,
      (w.graph (observed p profile c.initial c.a c.b c.pre)).event? id=some
        ⟨.program ⟨(geometry p).threadId c.thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
          .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,
            none,some (outputAccess p c (finalAccumulator p c) i)⟩⟩ ∧
      (w.graph (observed p profile c.initial c.a c.b c.pre)).toByteGraph.writes id
        ⟨2,4*outputElementIndex p c.thread i+byte.val⟩
        (realBytes .f32 (finalAccumulator p c i) byte) := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=w.graph e
  let access:=outputAccess p c (finalAccumulator p c) i
  obtain ⟨id,found⟩:=actual_positive_output_event p profile c i
  have here : g.event? id=some
      ⟨.program ⟨(geometry p).threadId c.thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
        .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩:=
    found w.rf w.co w.sc
  have made:=(output_access_valid p c (finalAccumulator p c) i).1
  obtain ⟨size,layout⟩:=global_access_byte_layout p c.thread (outputStoreAddress p c.thread i)
    (outputStorePayload (finalAccumulator p c) i) 4 2
    (fun j=>4*outputElementIndex p c.thread i+j.val) access made
    (fun j=>output_store_byte_layout p c.initial c.a c.b c.pre c.thread c.active i j)
  let j : Fin access.footprint.size:=byte.cast size.symm
  obtain ⟨_,_,_,_,_,payload,_⟩:=MachineState.makeMemoryAccess_sound _ _ _ _ _ _ _ made
  have encoded : access.payload j=realBytes .f32 (finalAccumulator p c i) byte:=
    MemoryAccess.payload_apply_of_heq access _ size payload j
  have memoryHere : g.memory? id=some
      ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,none,some access⟩:=by
    simp [ExecutionGraph.memory?,here,Event.memory?]
  exact ⟨id,here,⟨_,memoryHere,access,rfl,access.footprint.byteAt j,
    (access.atAddress_byteAt j).trans (congrArg some encoded),layout j⟩⟩

#print axioms actual_output_byte_write
end AmpereTiledMatmul.Witness
