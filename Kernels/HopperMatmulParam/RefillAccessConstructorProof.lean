import Kernels.HopperMatmulParam.RefillMatrixDataProof
import Kernels.HopperMatmulParam.PrefillAccessConstructorProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
theorem IterationSnapshot.refill_access_constructors
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (index : Nat) (counter tripCount : BitVec 32)
    (producer : Bool) (entry : MachineState)
    (snapshot : IterationSnapshot p initial profile thread (e.execution.oracle thread) index counter tripCount producer entry)
    (registers : DescriptorRegisters p entry)
    (tripOriginal : tripCount=p.slices) (before : counter.toNat<tripCount.toNat)
    (active : (refillFlag counter tripCount && producer)=true) :
    ∃ first second,
      first=expectResult p thread (stageIndex counter)
        (refillDispatch counter tripCount producer snapshot.computed.final) ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (refillTmaSpec 0) first second ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (refillTmaSpec 1) second snapshot.refilled ∧
      ATileAccesses p initial thread first.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 0))
        (counter.toNat+2) (original_refill_slice_bound p initial a b pre counter tripCount producer tripOriginal before active)
        a second.events ∧
      BTileAccesses p initial thread second.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 1))
        (counter.toNat+2) (original_refill_slice_bound p initial a b pre counter tripCount producer tripOriginal before active)
        b snapshot.refilled.events := by
  rcases snapshot.refillData with ⟨enabled,first,second,firstEq,da,db⟩ | ⟨disabled,unchanged⟩
  · have maps:=snapshot.refill_descriptor_pointers p initial profile thread (e.execution.oracle thread)
      index counter tripCount producer entry registers first second firstEq da
    have bound:=original_refill_slice_bound p initial a b pre counter tripCount producer tripOriginal before active
    have range : tripCount.toNat≤2^27:=by rw [tripOriginal];exact pre_slice_bound p initial a b pre
    have signed : (refillX counter).toInt=16*((counter.toNat+2:Int)):=by
      rw [refill_x_word counter tripCount range before]
      exact signed_tile_coordinate p initial a b pre (counter.toNat+2) bound
    have firstX : first.registers 10=some (.bits 32 (refillX counter)):=by
      rw [firstEq]
      exact active_refill_x_register counter tripCount producer snapshot.computed.final active
    have secondX : second.registers 10=some (.bits 32 (refillX counter)):=
      (congrFun da.registers 10).trans firstX
    have firstPointer (role : Fin 2) :
        first.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)):=by
      rw [firstEq]
      exact (refill_dispatch_pointer_register counter tripCount producer snapshot.computed.final role).trans
        (snapshot.computed.tma_pointer_register role)
    have secondPointer (role : Fin 2) :
        second.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)):=
      (congrFun da.registers (11+role.val)).trans (firstPointer role)
    have refilledInThread:=snapshot.refill_events_in_thread p profile initial e admission complete thread
      index counter tripCount producer entry
    have secondInThread : second.events⊆e.execution.threadEvents thread:=
      fun _ member=>refilledInThread (db.events_subset member)
    have coordsA:=refill_tma_coordinates p thread first 0 (refillX counter) firstX
    have coordsB:=refill_tma_coordinates p thread second 1 (refillX counter) secondX
    have aValues : ATileAccesses p initial thread first.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 0))
        (counter.toNat+2) bound a second.events:=by
      obtain ⟨destination,destinationRead,values⟩:=da.a_element_access_constructors p profile initial a b pre
        e thread first second (refillTmaSpec 0) (counter.toNat+2) bound
        (refillX counter) maps.1 coordsA.1 coordsA.2 signed secondInThread
      have destinationEq:=Except.ok.inj (destinationRead.symm.trans
        (refill_tma_destination p thread first counter 0 (firstPointer 0)))
      subst destination
      exact values
    have bValues : BTileAccesses p initial thread second.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 1))
        (counter.toNat+2) bound b snapshot.refilled.events:=by
      obtain ⟨destination,destinationRead,values⟩:=db.b_element_access_constructors p profile initial a b pre
        e thread second snapshot.refilled (refillTmaSpec 1) (counter.toNat+2) bound
        (refillX counter) maps.2 coordsB.1 coordsB.2 signed refilledInThread
      have destinationEq:=Except.ok.inj (destinationRead.symm.trans
        (refill_tma_destination p thread second counter 1 (secondPointer 1)))
      subst destination
      exact values
    exact ⟨first,second,firstEq,da,db,aValues,bValues⟩
  · rw [disabled] at active
    cases active

#print axioms IterationSnapshot.refill_access_constructors
end HopperMatmulParam
