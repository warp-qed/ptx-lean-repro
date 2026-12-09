import Kernels.HopperMatmulParam.WitnessCtaProof
import Common.PTX.MemoryModel.Protocols.MBarrierProtocol
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- State of the chosen existential opaque-object serialization. This does
not replace the common signed transaction semantics or restrict any
universally quantified execution. Each actual tile transfers 2048+256 bytes. -/
def phaseCounts (phase pending : Nat) (transactions : Int) : MBarrierCounts :=
  ⟨.v0,phase,phase,1,pending,transactions,false,0⟩

def phaseReports (phase : Nat) : Nat → Option (Bool×BitVec 8) :=
  fun earlier=>if earlier<phase then some (false,0) else none

def phaseLife (phase pending : Nat) (transactions : Int) : MBarrierLife :=
  ⟨0,some (phaseCounts phase pending transactions),phaseReports phase⟩

theorem phase_counts_valid (phase pending : Nat) (transactions : Int)
    (pendingBound : pending≤1) (lower : -1048575≤transactions)
    (upper : transactions≤1048575) : (phaseCounts phase pending transactions).valid := by
  simp [phaseCounts,MBarrierCounts.valid,MBarrierLayout.arrivalLimit,
    mbarrierTransactionLimit]
  omega

theorem phase_counts_arrive (phase : Nat) :
    (phaseCounts phase 1 0).update (.arrive 1 false 2304 false)=
      .ok (phaseCounts phase 0 2304) := by
  have before:=phase_counts_valid phase 1 0 (by omega) (by decide) (by decide)
  have after:=phase_counts_valid phase 0 2304 (by omega) (by decide) (by decide)
  simp [MBarrierCounts.update,MBarrierCounts.rawUpdate,before,phaseCounts,
    MBarrierCounts.finish,phase_counts_valid,MBarrierCounts.valid,MBarrierLayout.arrivalLimit,
    mbarrierTransactionLimit,MBarrierCounts.complete,bind,pure,Except.bind,Except.pure]

theorem phase_counts_complete_a (phase : Nat) :
    (phaseCounts phase 0 2304).update (.completeTx 2048)=
      .ok (phaseCounts phase 0 256) := by
  have before:=phase_counts_valid phase 0 2304 (by omega) (by decide) (by decide)
  simp [MBarrierCounts.update,MBarrierCounts.rawUpdate,before,phaseCounts,
    MBarrierCounts.finish,MBarrierCounts.valid,MBarrierLayout.arrivalLimit,
    mbarrierTransactionLimit,MBarrierCounts.complete,bind,pure,Except.bind,Except.pure]

theorem phase_counts_complete_b (phase : Nat) :
    (phaseCounts phase 0 256).update (.completeTx 256)=
      .ok (phaseCounts (phase+1) 1 0) := by
  have before:=phase_counts_valid phase 0 256 (by omega) (by decide) (by decide)
  simp [MBarrierCounts.update,MBarrierCounts.rawUpdate,before,phaseCounts,
    MBarrierCounts.finish,MBarrierCounts.valid,MBarrierLayout.arrivalLimit,
    mbarrierTransactionLimit,MBarrierCounts.complete,MBarrierCounts.advancePhase,
    bind,pure,Except.bind,Except.pure]

theorem phase_reports_next (phase : Nat) :
    PTX.put (phaseReports phase) phase (some (false,0))=phaseReports (phase+1) := by
  funext earlier
  simp only [PTX.put,phaseReports]
  split_ifs <;> simp_all <;> omega

theorem phase_initialize :
    MBarrierLife.initial.apply 0 (.initialize .v0 1)=.ok (phaseLife 0 1 0) := by
  simp [MBarrierLife.apply,MBarrierLife.initial,MBarrierCounts.initialize,
    MBarrierLayout.arrivalLimit,phaseLife,phaseCounts,phaseReports,Except.mapError,
    bind,pure,Except.bind,Except.pure]
  funext earlier
  simp [phaseReports]

theorem phase_arrive (phase : Nat) :
    (phaseLife phase 1 0).apply phase (.update (.arrive 1 false 2304 false) none)=
      .ok (phaseLife phase 0 2304) := by
  simp only [phaseLife,MBarrierLife.apply,phase_counts_arrive,
    Except.mapError,bind,pure,Except.bind,Except.pure]
  simp [phaseCounts,phase_reports_next]


theorem phase_complete_a (phase : Nat) :
    (phaseLife phase 0 2304).apply phase (.update (.completeTx 2048) none)=
      .ok (phaseLife phase 0 256) := by
  simp only [phaseLife,MBarrierLife.apply,phase_counts_complete_a,
    Except.mapError,bind,pure,Except.bind,Except.pure]
  simp [phaseCounts,phase_reports_next]


theorem phase_complete_b (phase : Nat) :
    (phaseLife phase 0 256).apply phase (.update (.completeTx 256) none)=
      .ok (phaseLife (phase+1) 1 0) := by
  simp only [phaseLife,MBarrierLife.apply,phase_counts_complete_b,
    Except.mapError,bind,pure,Except.bind,Except.pure]
  simp only [phaseCounts,if_pos rfl]
  apply congrArg Except.ok
  congr 1
  exact phase_reports_next phase


def phaseWait (phase : Nat) : MBarrierWaitRecord :=
  ⟨.primary,.parity (BitVec.ofNat 32 (phase%2)),true,none⟩

theorem phase_wait (phase : Nat) :
    (phaseLife (phase+1) 1 0).apply phase (.wait (phaseWait phase))=
      .ok (phaseLife (phase+1) 1 0) := by
  have modulo : phase%2<2^32:=by have h:=Nat.mod_lt phase (by decide : 0<2);omega
  simp [MBarrierLife.apply,phaseLife,MBarrierLife.checkWait,phaseWait,
    phaseCounts,MBarrierWaitRecord.targetParityValid,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt modulo,bind,pure,Except.bind,Except.pure]

#print axioms phase_initialize
#print axioms phase_arrive
#print axioms phase_complete_a
#print axioms phase_complete_b
#print axioms phase_wait
end HopperMatmulParam.Witness
