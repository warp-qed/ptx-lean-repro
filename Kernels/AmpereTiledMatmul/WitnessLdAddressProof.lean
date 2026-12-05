import Kernels.AmpereTiledMatmul.WitnessLdGenerationProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem a_matrix_access_shape (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 8) :
    (aMatrixAccess p c slice component).footprint.space=.shared ((geometry p).threadId c.thread).cta ∧
    (aMatrixAccess p c slice component).footprint.base=aMatrixPointer p c.thread component := by
  have valid:=a_matrix_access_valid p c slice component
  obtain ⟨address,resolved,_,base,_⟩:=MachineState.makeMemoryAccess_sound _ _ _ _ _ _ _ valid.1
  have within:=(a_matrix_pointer_bounds p c.thread c.pre.fullWarps.2 component).2
  have rawSmall : (aMatrixPointer p c.thread component).toNat<2^32:=by
    have hw:=c.pre.fullWarps.2
    omega
  have truncRaw:=truncate32_fixed (aMatrixPointer p c.thread component) rawSmall
  have resolution : (memory p).addressing.resolve ((geometry p).threadId c.thread) .sharedCTA
      (aMatrixPointer p c.thread component)=some
        ⟨.shared ((geometry p).threadId c.thread).cta,aMatrixPointer p c.thread component⟩:=by
    simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncRaw]
  have addressEq:=Option.some.inj (resolved.symm.trans resolution)
  exact ⟨valid.2,base.trans (congrArg ByteAddress.offset addressEq)⟩

theorem b_matrix_access_shape (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 4) :
    (bMatrixAccess p c slice component).footprint.space=.shared ((geometry p).threadId c.thread).cta ∧
    (bMatrixAccess p c slice component).footprint.base=bMatrixPointer p c.thread component := by
  have valid:=b_matrix_access_valid p c slice component
  obtain ⟨address,resolved,_,base,_⟩:=MachineState.makeMemoryAccess_sound _ _ _ _ _ _ _ valid.1
  have within:=(b_matrix_pointer_bounds p c.thread c.pre.fullWarps.2 component).2
  have rawSmall : (bMatrixPointer p c.thread component).toNat<2^32:=by
    have hw:=c.pre.fullWarps.2
    omega
  have truncRaw:=truncate32_fixed (bMatrixPointer p c.thread component) rawSmall
  have resolution : (memory p).addressing.resolve ((geometry p).threadId c.thread) .sharedCTA
      (bMatrixPointer p c.thread component)=some
        ⟨.shared ((geometry p).threadId c.thread).cta,bMatrixPointer p c.thread component⟩:=by
    simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncRaw]
  have addressEq:=Option.some.inj (resolved.symm.trans resolution)
  exact ⟨valid.2,base.trans (congrArg ByteAddress.offset addressEq)⟩

theorem a_component_selection (lane : Fin 32) (matrix : Fin 4) (half : Fin 2) :
    aSelection lane (ldMatrixComponentIndex .four matrix half)=
      ldMatrixSelection .four false lane matrix half := by
  fin_cases matrix <;> fin_cases half <;> rfl

theorem b_component_selection (lane : Fin 32) (matrix : Fin 2) (half : Fin 2) :
    bSelection lane (ldMatrixComponentIndex .two matrix half)=
      ldMatrixSelection .two false lane matrix half := by
  fin_cases matrix <;> fin_cases half <;> rfl

theorem source_ld_form (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (side : Bool) :
    (sourceLdRecord p c slice side).format.isHalf=true ∧
      (((geometry p).threadId c.thread).lane.val<8*(sourceLdRecord p c slice side).count.registers →
        ∃ address,(sourceLdRecord p c slice side).address=some address ∧
          address.space=.shared ((geometry p).threadId c.thread).cta) := by
  cases side with
  | false=>exact ⟨rfl,fun _=>⟨⟨.shared ((geometry p).threadId c.thread).cta,
      (sharedARow p c.thread).setWidth 64⟩,rfl,rfl⟩⟩
  | true=>exact ⟨rfl,fun _=>⟨⟨.shared ((geometry p).threadId c.thread).cta,
      (sharedBRow p c.thread).setWidth 64⟩,rfl,rfl⟩⟩

theorem source_ld_row_alignment (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (side : Bool)
    (provided : ((geometry p).threadId c.thread).lane.val<
      8*(sourceLdRecord p c slice side).count.registers)
    (address : ByteAddress) (found : (sourceLdRecord p c slice side).address=some address) :
    address.offset.toNat%16=0 := by
  cases side with
  | false=>
    change some (⟨.shared ((geometry p).threadId c.thread).cta,
      (sharedARow p c.thread).setWidth 64⟩ : ByteAddress)=some address at found
    have addressEq:=Option.some.inj found
    rw [← addressEq]
    exact a_row_raw_aligned p c
  | true=>
    change some (⟨.shared ((geometry p).threadId c.thread).cta,
      (sharedBRow p c.thread).setWidth 64⟩ : ByteAddress)=some address at found
    have addressEq:=Option.some.inj found
    rw [← addressEq]
    exact b_row_raw_aligned p c provided

theorem source_ld_sources (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (side : Bool) :
    ∀ (matrix : Fin (sourceLdRecord p c slice side).count.registers) (half : Fin 2),
      some ((sourceLdRecord p c slice side).source
        (ldMatrixComponentIndex (sourceLdRecord p c slice side).count matrix half))=
      ldMatrixExpectedAddress (sourceLdRecord p c slice side).count
        (sourceLdRecord p c slice side).transpose ((geometry p).threadId c.thread).lane matrix half
          (fun lane=>((sourceLdGroup p profile c slice side).record lane).address) := by
  cases side with
  | false=>
    intro matrix half
    change Fin 4 at matrix
    have shape:=a_matrix_access_shape p c slice (ldMatrixComponentIndex .four matrix half)
    change some (⟨(aMatrixAccess p c slice (ldMatrixComponentIndex .four matrix half)).footprint.space,
      (aMatrixAccess p c slice (ldMatrixComponentIndex .four matrix half)).footprint.base⟩ : ByteAddress)=
      ldMatrixExpectedAddress .four false ((geometry p).threadId c.thread).lane matrix half
        (fun lane=>some ⟨.shared ((geometry p).threadId (warpPeer p c.thread lane)).cta,
          (sharedARow p (warpPeer p c.thread lane)).setWidth 64⟩)
    rw [shape.1,shape.2]
    simp only [ldMatrixExpectedAddress,Option.map_some,aMatrixPointer,a_component_selection ((geometry p).threadId c.thread).lane matrix half,warp_peer_cta]
  | true=>
    intro matrix half
    change Fin 2 at matrix
    have shape:=b_matrix_access_shape p c slice (ldMatrixComponentIndex .two matrix half)
    change some (⟨(bMatrixAccess p c slice (ldMatrixComponentIndex .two matrix half)).footprint.space,
      (bMatrixAccess p c slice (ldMatrixComponentIndex .two matrix half)).footprint.base⟩ : ByteAddress)=
      ldMatrixExpectedAddress .two false ((geometry p).threadId c.thread).lane matrix half
        (fun lane=>some ⟨.shared ((geometry p).threadId (warpPeer p c.thread lane)).cta,
          (sharedBRow p (warpPeer p c.thread lane)).setWidth 64⟩)
    rw [shape.1,shape.2]
    simp only [ldMatrixExpectedAddress,Option.map_some,bMatrixPointer,b_component_selection ((geometry p).threadId c.thread).lane matrix half,warp_peer_cta]

#print axioms a_matrix_access_shape
#print axioms b_matrix_access_shape
#print axioms source_ld_form
#print axioms source_ld_row_alignment
#print axioms source_ld_sources
end AmpereTiledMatmul.Witness
