import Kernels.AmpereTiledMatmul.NativeOutputObserverValueFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every output cell byte is written by its actual launch owner with the
original product payload and is read unchanged by the final logical Observer. -/
theorem consistent_output_cell_observed_byte (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (row : Fin p.m.toNat) (column : Fin p.n.toNat) (byte : Fin 4) :
    e.observe ⟨2,4*(row.val*p.n.toNat+column.val)+byte.val⟩=
      realBytes .f32 (product p a b row column) byte := by
  obtain ⟨thread,i,active,rowEq,columnEq⟩:=output_owner_exists p initial a b pre row column
  obtain ⟨access,id,made,actual⟩:=consistent_actual_output_store_event p profile initial a b pre larger extension e complete w constraints thread active i
  have indexEq : outputElementIndex p thread i=row.val*p.n.toNat+column.val:=by
    dsimp only [outputElementIndex]
    rw [rowEq,columnEq]
  have productRow : outputRow p initial a b pre thread active i=row:=Fin.ext rowEq
  have productColumn : outputColumn p initial a b pre thread active i=column:=Fin.ext columnEq
  have productEq : outputProducts p initial a b pre thread active i=product p a b row column:=by
    simp only [outputProducts,productRow,productColumn]
  obtain ⟨size,layout⟩:=global_access_byte_layout p thread (outputStoreAddress p thread i)
    (outputStorePayload (outputProducts p initial a b pre thread active) i) 4 2
    (fun j=>4*outputElementIndex p thread i+j.val) access made
    (fun j=>output_store_byte_layout p initial a b pre thread active i j)
  let j : Fin access.footprint.size:=byte.cast size.symm
  let physical : PhysicalByte:=⟨2,4*outputElementIndex p thread i+byte.val⟩
  have mapped : (memory p).layout (access.footprint.byteAt j)=some physical:=layout j
  obtain ⟨_,_,_,_,_,payload,_⟩:=MachineState.makeMemoryAccess_sound _ _ _ _ _ _ _ made
  have payloadValue : access.payload j=realBytes .f32 (product p a b row column) byte:=by
    have known : access.payload j=realBytes .f32 (outputProducts p initial a b pre thread active i) byte:=
      MemoryAccess.payload_apply_of_heq access _ size payload j
    exact known.trans (congrArg (fun value : ℝ=>realBytes .f32 value byte) productEq)
  have memoryHere : (w.graph e).memory? id=some
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩:=by
    simp [ExecutionGraph.memory?,actual,Event.memory?]
  have written : (w.graph e).toByteGraph.writes id physical (access.payload j):=
    ⟨_,memoryHere,access,rfl,access.footprint.byteAt j,access.atAddress_byteAt j,extension.layout _ _ mapped⟩
  have covered:=e.domain.covers p.launch.device (outputStoreAddress p thread i+BitVec.ofNat 64 byte.val) physical
    (extension.layout _ _ (output_store_byte_layout p initial a b pre thread active i byte))
  obtain ⟨site,member,sitePhysical⟩:=List.mem_map.mp covered
  have output : site.physical.allocation=2:=by rw [sitePhysical]
  have siteWritten : (w.graph e).toByteGraph.writes id site.physical (access.payload j):=by
    rw [sitePhysical];exact written
  have observed:=C_observer_value_from_actual_write p profile initial a b pre larger extension e complete w constraints
    site member output id (access.payload j) siteWritten
  rw [sitePhysical] at observed
  simpa only [physical,indexEq] using observed.trans payloadValue

#print axioms consistent_output_cell_observed_byte
end AmpereTiledMatmul.NativeFrame
