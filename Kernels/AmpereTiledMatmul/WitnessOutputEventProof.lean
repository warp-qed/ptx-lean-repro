import Kernels.AmpereTiledMatmul.WitnessNativeReadValueProof
import Kernels.AmpereTiledMatmul.WitnessOutputTraceProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every output-register store is found in the actual complete graph by
a successful original interpreter prefix, without Consistent as premise. -/
theorem actual_positive_output_event (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (i : Fin 4) :
    ∃ id,∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).event? id=some
        ⟨.program ⟨(geometry p).threadId c.thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
          .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,
            none,some (outputAccess p c (finalAccumulator p c) i)⟩⟩ := by
  let e:=observed p profile c.initial c.a c.b c.pre
  obtain ⟨state,clock,runStores⟩:=actual_output_store_trace p profile c defaultTail
  let index:=91+15*(p.k.toNat/16)+(i.val+1)
  let after:=stores p c (finalAccumulator p c) state (i.val+1)
  have reached : runState p profile c.thread (e.execution.oracle c.thread) index=after:=by
    rw [observed_active_oracle p profile c]
    exact runStores (i.val+1) (by have bound:=i.isLt;omega)
  have stepsEq : e.execution.steps c.thread=96+15*(p.k.toNat/16):=by
    change (if tileInactive p c.thread p.m p.n then 21 else 96+15*(p.k.toNat/16))=_
    rw [c.active]
    rfl
  have bound : index≤e.execution.steps c.thread:=by
    rw [stepsEq]
    dsimp only [index]
    have within:=i.isLt
    omega
  let event : Event SymbolicByte:=
    ⟨.program ⟨(geometry p).threadId c.thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
      .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,
        none,some (outputAccess p c (finalAccumulator p c) i)⟩⟩
  have member : event∈after.events:=by
    change event∈(stores p c (finalAccumulator p c) state (i.val+1)).events
    simp only [stores,i.isLt,↓reduceDIte]
    change event∈(stores p c (finalAccumulator p c) state i.val).events++[_]
    rw [stores_instruction p c (finalAccumulator p c) state i.val (by omega),clock]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  exact observed_event_of_prefix e (kernel_admitted p profile c.initial c.a c.b c.pre)
    c.thread index bound after reached event member

#print axioms actual_positive_output_event
end AmpereTiledMatmul.Witness
