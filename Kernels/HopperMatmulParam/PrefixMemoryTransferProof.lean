import Kernels.HopperMatmulParam.PrefixMemoryBaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Actual TMA data, descriptor and lifecycle events preserve the memory
classification. Descriptor source binding uses the real entry image. -/
theorem TmaTransfer.prefix_memory (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (spec : Tma2DInstruction)
    (state next : MachineState) (transfer : TmaTransfer p initial thread oracle spec state next)
    (role : Fin 2) (shared : spec.destinationSpace=.sharedCTA)
    (pointer : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))
    (property : StatePrefixMemory p initial state) : StatePrefixMemory p initial next:=by
  obtain ⟨x,y,destination,barrier,descriptor,effects,query,hx,hy,hd,hb,descriptorRead,elements,events,queries⟩:=
    transfer.fixed_descriptor_data p initial a b pre thread oracle spec state next role pointer
  obtain ⟨raw,descriptorAccess,readPointer,made,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec (inputMap p role) descriptor descriptorRead
  have rawEq:=Except.ok.inj (readPointer.symm.trans pointer)
  subst raw
  intro event operation member memoryHere
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation old memoryHere
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((issue | descriptorIssue | descriptorHere) | effect) | completion
    · subst event;cases memoryHere
    · subst event;cases memoryHere
    · subst event
      rw [descriptorEq] at memoryHere
      cases memoryHere
      refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
      intro access selected
      rcases selected with selected | selected
      · cases selected
        exact made_descriptor_prefix_access p initial a b pre thread role (inputMap p role) descriptorAccess made
      · cases selected
    · obtain ⟨element,q,reversed,n,piece,bound,step,inPiece⟩:=
        MachineState.tma2DElements_event_provenance state (geometry p) thread (memory p initial)
          oracle spec (inputMap p role) x.toInt y.toInt destination query effects elements event effect
      exact tma_element_prefix_access p initial a b pre thread oracle state spec role x.toInt y.toInt
        destination q n element reversed piece event operation shared step inPiece memoryHere
    · subst event;cases memoryHere

/-- Matrix-operand reads retain the checked f16 size/alignment; result values
are still arbitrary until the existing WGMMA synchronization rule applies. -/
theorem prefix_memory_after_multiply (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (state next : MachineState)
    (data : MachineState.WgmmaData multiplySpec)
    (valid : data.Valid state next (geometry p) thread (memory p initial) oracle)
    (property : StatePrefixMemory p initial state) : StatePrefixMemory p initial next:=by
  intro event operation member memoryHere
  rcases data.memory_access_shape state next (geometry p) thread (memory p initial) oracle valid
      event operation member memoryHere with old | ⟨well,readonly,shape⟩
  · exact property event operation old memoryHere
  · refine ⟨well,?_⟩
    intro access selected
    obtain ⟨space,size,aligned⟩:=shape access selected
    left
    exact ⟨⟨_,space⟩,size,aligned⟩

#print axioms TmaTransfer.prefix_memory
#print axioms prefix_memory_after_multiply
end HopperMatmulParam
