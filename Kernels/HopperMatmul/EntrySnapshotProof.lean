import Kernels.HopperMatmul.EntryFramesProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

structure EntrySnapshot (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) where
  mapA : BitVec 64
  mapB : BitVec 64
  output : BitVec 64
  tripCount : BitVec 32
  parameterWords :
    (runState p profile thread O 4).registers 20=some (.bits 64 mapA) ∧
    (runState p profile thread O 4).registers 21=some (.bits 64 mapB) ∧
    (runState p profile thread O 4).registers 22=some (.bits 64 output) ∧
    (runState p profile thread O 4).registers 4=some (.bits 32 tripCount)
  prefill : MachineState
  prefillRun : runState p profile thread O (prefillSteps p thread)=prefill
  prefillData : PrefillData p thread O (prefillEntry p thread (runState p profile thread O 4)) prefill
  readyRun : runState p profile thread O (prefillSteps p thread+6)=loopReady p thread prefill
  readyPC : (loopReady p thread prefill).pc=24
  readyRunning : (loopReady p thread prefill).status=.running
  readyInputs : LoopInputs 0 tripCount (producerFlag p thread) (loopReady p thread prefill)
  readyThread : (loopReady p thread prefill).registers 5=some (.bits 32 (threadWord p thread))
  readyMapA : (loopReady p thread prefill).registers 20=some (.bits 64 mapA)
  readyMapB : (loopReady p thread prefill).registers 21=some (.bits 64 mapB)
  readyOutput : (loopReady p thread prefill).registers 22=some (.bits 64 output)
  readyAccumulator : ∀ element : Fin 4,
    (loopReady p thread prefill).registers (30+element.val)=some (.real .f32 0)

def EntrySnapshot.ready {p : Params} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} (snapshot : EntrySnapshot p profile thread O) : MachineState :=
  loopReady p thread snapshot.prefill

theorem complete_entry (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∃ snapshot : EntrySnapshot p profile thread O,True := by
  obtain ⟨a,b,c,trip,ha,hb,hc,ht⟩:=complete_parameter_words p profile thread O steps complete
  obtain ⟨prefill,ready,prefillRun,data,readyRun,readyEq,readyPC,readyRunning,counter,accumulators⟩:=
    complete_loop_ready p profile thread O steps complete
  rw [readyEq] at readyRun readyPC readyRunning counter accumulators
  have registers:=data.registers
  have parameterFrame (slot : ParameterSlot) :
      (loopReady p thread prefill).registers (slotDst slot)=
        (runState p profile thread O 4).registers (slotDst slot) :=
    (loop_ready_preserves_parameters p thread prefill slot).trans
      ((congrFun registers (slotDst slot)).trans
        (prefill_entry_parameter p thread (runState p profile thread O 4) slot))
  have readyProducer : (loopReady p thread prefill).registers 0=
      some (.predicate (producerFlag p thread)) :=
    (loop_ready_control_registers p thread prefill).1.trans
      ((congrFun registers 0).trans (prefill_entry_producer p thread (runState p profile thread O 4)))
  have readyThread : (loopReady p thread prefill).registers 5=
      some (.bits 32 (threadWord p thread)) :=
    (loop_ready_control_registers p thread prefill).2.trans
      ((congrFun registers 5).trans (prefill_entry_thread p thread (runState p profile thread O 4)))
  exact ⟨⟨a,b,c,trip,⟨ha,hb,hc,ht⟩,prefill,prefillRun,data,readyRun,readyPC,readyRunning,
    ⟨counter,(parameterFrame 3).trans ht,readyProducer⟩,readyThread,
    (parameterFrame 0).trans ha,(parameterFrame 1).trans hb,(parameterFrame 2).trans hc,
    accumulators⟩,trivial⟩

#print axioms complete_entry
end HopperMatmul
