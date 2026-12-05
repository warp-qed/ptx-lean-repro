import Kernels.AmpereTiledMatmul.MatrixRowAddressProof
import Kernels.AmpereTiledMatmul.SharedUntaintedProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def ActualMatrixRow (p : Params) (thread : ThreadCoord (geometry p)) (record : LdMatrixRecord) : Prop :=
  (record.pc=82 ∧ record.count=.four ∧ record.transpose=false ∧ record.format=.f16 ∧
    record.address=some (actualSharedARow p thread)) ∨
  (record.pc=83 ∧ record.count=.two ∧ record.transpose=false ∧ record.format=.f16 ∧
    record.address=some (actualSharedBRow p thread))

def ActualMatrixRows (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) : Prop :=
  ∀ event record,event∈state.events → event.kind=.ldMatrix record →
    ActualMatrixRow p thread record ∧
      ∃ instruction,event.origin=.program ⟨(geometry p).threadId thread,instruction,0,0⟩

theorem matrix_rows_events_eq (p : Params) (thread : ThreadCoord (geometry p))
    (before after : MachineState) (old : ActualMatrixRows p thread before)
    (events : after.events=before.events) : ActualMatrixRows p thread after := by
  intro event record member kind
  rw [events] at member
  exact old event record member kind

theorem matrix_rows_copy_events (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (readA readB : Option (MemoryAccess SymbolicByte))
    (writeA writeB : MemoryAccess SymbolicByte)
    (old : ActualMatrixRows p thread s)
    (events : next.events=s.events++
      cpAsyncEvents ((geometry p).threadId thread) s.instruction readA writeA++
      cpAsyncEvents ((geometry p).threadId thread) (s.instruction+1) readB writeB) :
    ActualMatrixRows p thread next := by
  intro event record member kind
  rw [events] at member
  rcases List.mem_append.mp member with earlier | freshB
  · rcases List.mem_append.mp earlier with member | freshA
    · exact old event record member kind
    · cases readA <;> simp only [cpAsyncEvents,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at freshA
      all_goals rcases freshA with fresh | fresh
      all_goals try solve | subst event;cases kind
      all_goals rcases fresh with fresh | fresh
      all_goals subst event;cases kind
  · cases readB <;> simp only [cpAsyncEvents,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at freshB
    all_goals rcases freshB with fresh | fresh
    all_goals try solve | subst event;cases kind
    all_goals rcases fresh with fresh | fresh
    all_goals subst event;cases kind

theorem matrix_rows_publication (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (old : ActualMatrixRows p thread s) :
    ActualMatrixRows p thread (copyPublished p thread s) := by
  intro event record member kind
  rw [publication_actual_events] at member
  rcases List.mem_append.mp member with member | fresh
  · exact old event record member kind
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with rfl | rfl | rfl | rfl <;> cases kind

theorem matrix_rows_ldMatrix (p : Params) (thread : ThreadCoord (geometry p))
    (spec : LdMatrixInstruction) (d : MachineState.LdMatrixData spec) (s : MachineState)
    (old : ActualMatrixRows p thread s) (actual : ActualMatrixRow p thread (d.record s)) :
    ActualMatrixRows p thread (d.next s (geometry p) thread) := by
  intro event record member kind
  rw [d.emitted_events] at member
  rcases List.mem_append.mp member with earlier | reads
  · rcases List.mem_append.mp earlier with member | control
    · exact old event record member kind
    · simp only [List.mem_singleton] at control
      subst event
      have same : d.record s=record:=EventKind.ldMatrix.inj kind
      exact ⟨by simpa only [same] using actual, s.instruction,rfl⟩
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp reads
    cases kind

theorem matrix_rows_mma (p : Params) (thread : ThreadCoord (geometry p))
    (spec : Mma16816Instruction) (d : MachineState.MmaData) (s : MachineState)
    (old : ActualMatrixRows p thread s) :
    ActualMatrixRows p thread (d.next s (geometry p) thread spec) := by
  intro event record member kind
  rw [d.emitted_event] at member
  rcases List.mem_append.mp member with member | fresh
  · exact old event record member kind
  · simp only [List.mem_singleton] at fresh
    subst event;cases kind

theorem matrix_rows_tail (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (a b : BitVec 64) (counter : Word) (old : ActualMatrixRows p thread s) :
    ActualMatrixRows p thread (tailPrefix p thread s a b counter 4) := by
  intro event record member kind
  change event∈s.events++[_,_] at member
  rcases List.mem_append.mp member with member | fresh
  · exact old event record member kind
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with rfl | rfl <;> cases kind

theorem matrix_rows_exit (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (old : ActualMatrixRows p thread s) :
    ActualMatrixRows p thread (exitResult p thread s) := by
  intro event record member kind
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with member | fresh
  · exact old event record member kind
  · simp only [List.mem_singleton] at fresh
    subst event;cases kind

theorem matrix_rows_store (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (write : MemoryAccess SymbolicByte) (old : ActualMatrixRows p thread s) :
    ActualMatrixRows p thread ((s.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩).advance) := by
  intro event record member kind
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with member | fresh
  · exact old event record member kind
  · simp only [List.mem_singleton] at fresh
    subst event;cases kind

#print axioms matrix_rows_ldMatrix
end AmpereTiledMatmul.Verification
