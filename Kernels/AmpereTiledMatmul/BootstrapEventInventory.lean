import Kernels.AmpereTiledMatmul.BootstrapComplete
import Kernels.AmpereTiledMatmul.ObservationDomainProof
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

theorem parameter_prefix_event_length (p : Params) (t : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) (count : Nat) (bound : count≤6) :
    (parameterPrefix p t answers count).events.length=count+1 := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    have active : count<6 := by omega
    simp only [parameterPrefix,active,reduceDIte,parameterResult,MachineState.write,
      MachineState.advance,MachineState.emitMemory,List.length_append,List.length_singleton]
    rw [ih (by omega)]

theorem entry_events (cta : Fin 2) (lane : Fin 32) :
    (entry cta lane).events=(start cta lane).events := by
  have a:=tile_address_prefix_frame params (thread cta lane) params.m params.n
    (inputs cta).k (start cta lane) 6 (by decide)
  have b:=copy_pointer_prefix_frame params (thread cta lane) params.m params.n
    (inputs cta).k params.a params.b (start cta lane) 20 (by decide)
  have c:=shared_init_prefix_frame params (thread cta lane) params.m params.n
    (inputs cta).k params.a params.b (start cta lane) 29 (by decide)
  exact c.2.2.2.2.trans (b.2.2.2.2.trans a.2.2.2.2)

theorem guarded_events (cta : Fin 2) (lane : Fin 32) :
    (guarded cta lane).events=(start cta lane).events := by
  have first : (guarded cta lane).events=(entry cta lane).events := by
    cases active : firstLoopInactive (inputs cta).k <;>
      simp [guarded,afterFirstLoopGuard,afterFirstLoopCompare,active,
        MachineState.write,MachineState.advance]
  exact first.trans (entry_events cta lane)

theorem guarded_event_length (cta : Fin 2) (lane : Fin 32) :
    (guarded cta lane).events.length=7 := by
  rw [guarded_events]
  exact parameter_prefix_event_length params (thread cta lane) (answers cta) 6 (by decide)

theorem copies_event_length (lane : Fin 32) : (afterCopyB lane).events.length=13 := by
  simp [afterCopyB,afterCopyA,MachineState.advance,List.length_append,
    cpAsyncEvents_size,guarded_event_length]

theorem publication_event_length (lane : Fin 32) : (published lane).events.length=17 := by
  have h:=publication_actual_events params (thread 1 lane) (afterCopyB lane)
  change (copyPublished params (thread 1 lane) (afterCopyB lane)).events.length=17
  rw [h,List.length_append,copies_event_length]
  rfl

theorem ld_event_length (spec : LdMatrixInstruction) (d : MachineState.LdMatrixData spec)
    (s : MachineState) (lane : Fin 32) :
    (d.next s (geometry params) (thread 1 lane)).events.length=
      s.events.length+1+2*spec.count.registers := by
  rw [d.emitted_events]
  simp [List.length_append,List.length_map]
  omega

theorem loaded_a_event_length (lane : Fin 32) : (loadedA lane).events.length=26 := by
  have h:=ld_event_length loadAInstruction (dataA lane) (published lane) lane
  simpa [loadedA,publication_event_length,loadAInstruction,LdMatrixCount.registers] using h

theorem loaded_b_event_length (lane : Fin 32) : (loadedB lane).events.length=31 := by
  have h:=ld_event_length loadBInstruction (dataB lane) (loadedA lane) lane
  simpa [loadedB,loaded_a_event_length,loadBInstruction,LdMatrixCount.registers] using h

theorem multiplied_event_length (lane : Fin 32) : (multiplied lane).events.length=32 := by
  have h:=MachineState.MmaData.emitted_event mmaData (loadedB lane)
    (geometry params) (thread 1 lane) mmaInstruction
  change (mmaData.next (loadedB lane) (geometry params) (thread 1 lane) mmaInstruction).events.length=32
  rw [h,List.length_append,loaded_b_event_length]
  rfl

theorem cycle_end_event_length (lane : Fin 32) : (cycleEnd lane).events.length=34 := by
  simp [cycleEnd,tailPrefix,tailBarrier,MachineState.emitKinds,MachineState.write,
    MachineState.advance,List.length_append,multiplied_event_length]

theorem output_entry_event_length (lane : Fin 32) : (outputEntry lane).events.length=34 := by
  have events:=(loop_guard_control (cycleEnd lane) 16 (inputs 1).k).2.2.2.1
  change (loopGuarded (cycleEnd lane) 16 (inputs 1).k).events.length=34
  rw [events,cycle_end_event_length]

theorem before_stores_event_length (cta : Fin 2) (lane : Fin 32) :
    (beforeStores cta lane).events.length=(if cta.val=0 then 7 else 34) := by
  fin_cases cta
  · have f:=(output_address_frame params (thread 0 lane) params.n (inputs 0).c
      (guarded 0 lane) 14 (by decide)).2.2.2.2
    change (outputAddressPrefix params (thread 0 lane) params.n (inputs 0).c
      (guarded 0 lane) 14).events.length=7
    rw [f,guarded_event_length]
  · have f:=(output_address_frame params (thread 1 lane) params.n (inputs 1).c
      (outputEntry lane) 14 (by decide)).2.2.2.2
    change (outputAddressPrefix params (thread 1 lane) params.n (inputs 1).c
      (outputEntry lane) 14).events.length=34
    rw [f,output_entry_event_length]

theorem store_prefix_event_length (cta : Fin 2) (lane : Fin 32) (count : Nat) (bound : count≤4) :
    (storePrefix cta lane count).events.length=(beforeStores cta lane).events.length+count := by
  induction count with
  | zero=>simp [storePrefix]
  | succ count ih=>
    have active : count<4 := by omega
    simp only [storePrefix,active,reduceDIte,storeResult,MachineState.emitMemory,
      MachineState.advance,List.length_append,List.length_singleton]
    rw [ih (by omega)]
    omega

theorem closed_event_length (cta : Fin 2) (lane : Fin 32) :
    (closedState cta lane).events.length=(if cta.val=0 then 12 else 39) := by
  have h:=store_prefix_event_length cta lane 4 (by decide)
  simp only [closedState,exitedState,List.length_append,List.length_singleton]
  rw [h,before_stores_event_length]
  split <;> rfl

#print axioms parameter_prefix_event_length
#print axioms entry_events
#print axioms guarded_events
#print axioms guarded_event_length
#print axioms copies_event_length
#print axioms publication_event_length
#print axioms ld_event_length
#print axioms loaded_a_event_length
#print axioms loaded_b_event_length
#print axioms multiplied_event_length
#print axioms cycle_end_event_length
#print axioms output_entry_event_length
#print axioms before_stores_event_length
#print axioms store_prefix_event_length
#print axioms closed_event_length
end AmpereTiledMatmul.ParameterDependencyForward
