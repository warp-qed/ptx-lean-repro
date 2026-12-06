import Kernels.HopperMatmulParam.EntryFramesProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

structure EntrySnapshot (p : Params) (initial : InitialMemory) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) where
  mapA : BitVec 64
  mapB : BitVec 64
  output : BitVec 64
  tripCount : BitVec 32
  parameterWords :
    (runState p profile initial thread O 4).registers 20=some (.bits 64 mapA) ∧
    (runState p profile initial thread O 4).registers 21=some (.bits 64 mapB) ∧
    (runState p profile initial thread O 4).registers 22=some (.bits 64 output) ∧
    (runState p profile initial thread O 4).registers 4=some (.bits 32 tripCount)
  prefill : MachineState
  prefillRun : runState p profile initial thread O (prefillSteps p thread)=prefill
  prefillData : PrefillData p initial thread O (prefillEntry p thread (runState p profile initial thread O 4)) prefill
  readyRun : runState p profile initial thread O (prefillSteps p thread+6)=loopReady p thread prefill
  readyPC : (loopReady p thread prefill).pc=24
  readyRunning : (loopReady p thread prefill).status=.running
  readyInputs : LoopInputs 0 tripCount (producerFlag p thread) (loopReady p thread prefill)
  readyThread : (loopReady p thread prefill).registers 5=some (.bits 32 (threadWord p thread))
  readyMapA : (loopReady p thread prefill).registers 20=some (.bits 64 mapA)
  readyMapB : (loopReady p thread prefill).registers 21=some (.bits 64 mapB)
  readyOutput : (loopReady p thread prefill).registers 22=some (.bits 64 output)
  readyAccumulator : ∀ element : Fin 4,
    (loopReady p thread prefill).registers (30+element.val)=some (.real .f32 0)

def EntrySnapshot.ready {p : Params} {initial : InitialMemory} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} (snapshot : EntrySnapshot p initial profile thread O) : MachineState :=
  loopReady p thread snapshot.prefill

theorem complete_entry (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    ∃ snapshot : EntrySnapshot p initial profile thread O,True:=by
  have entry:=actual_fixed_entry p profile initial a b pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at entry
  have values:=fixed_entry_inputs p thread
  obtain ⟨prefill,ready,prefillRun,data,readyRun,readyEq,readyPC,readyRunning,counter,accumulators⟩:=
    complete_loop_ready p initial profile a b pre thread O steps complete
  rw [readyEq] at readyRun readyPC readyRunning counter accumulators
  have registers:=data.registers
  have parameterFrame (register : Register)
      (input : register=4 ∨ register=20 ∨ register=21 ∨ register=22) :
      (loopReady p thread prefill).registers register=(fixedEntry p thread).registers register:=by
    have preserved:=(loop_ready_preserves_input p thread prefill register input).trans
      ((congrFun registers register).trans
        (prefill_entry_input p thread (runState p profile initial thread O 4) register input))
    rw [entry] at preserved
    exact preserved
  have readyProducer : (loopReady p thread prefill).registers 0=
      some (.predicate (producerFlag p thread)) :=
    (loop_ready_control_registers p thread prefill).1.trans
      ((congrFun registers 0).trans (prefill_entry_producer p thread (runState p profile initial thread O 4)))
  have readyThread : (loopReady p thread prefill).registers 5=
      some (.bits 32 (threadWord p thread)) :=
    (loop_ready_control_registers p thread prefill).2.trans
      ((congrFun registers 5).trans (prefill_entry_thread p thread (runState p profile initial thread O 4)))
  have parameters :
      (runState p profile initial thread O 4).registers 20=some (.bits 64 p.parameterWindow.base) ∧
      (runState p profile initial thread O 4).registers 21=some (.bits 64 (p.parameterWindow.base+128)) ∧
      (runState p profile initial thread O 4).registers 22=some (.bits 64 p.c) ∧
      (runState p profile initial thread O 4).registers 4=some (.bits 32 p.slices):=by
    rw [entry];exact ⟨values.1,values.2.1,values.2.2.1,values.2.2.2.1⟩
  exact ⟨⟨p.parameterWindow.base,p.parameterWindow.base+128,p.c,p.slices,parameters,
    prefill,prefillRun,data,readyRun,readyPC,readyRunning,
    ⟨counter,(parameterFrame 4 (by simp)).trans values.2.2.2.1,readyProducer⟩,readyThread,
    (parameterFrame 20 (by simp)).trans values.1,
    (parameterFrame 21 (by simp)).trans values.2.1,
    (parameterFrame 22 (by simp)).trans values.2.2.1,accumulators⟩,trivial⟩

/-- Any snapshot of the actual source prefix has the host's exact input
values. A snapshot cannot supply a different descriptor, C or trip count. -/
theorem EntrySnapshot.fixed_inputs (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (snapshot : EntrySnapshot p initial profile thread oracle) :
    snapshot.mapA=p.parameterWindow.base ∧ snapshot.mapB=p.parameterWindow.base+128 ∧
      snapshot.output=p.c ∧ snapshot.tripCount=p.slices:=by
  have actual:=actual_fixed_entry p profile initial a b pre thread oracle
  change runState p profile initial thread oracle 4=fixedEntry p thread at actual
  have words:=snapshot.parameterWords
  rw [actual] at words
  have known:=fixed_entry_inputs p thread
  have inject64 (x y : BitVec 64)
      (equal : (some (.bits 64 x):Option Scalar)=some (.bits 64 y)) : x=y:=by
    have decoded:=congrArg (fun value : Option Scalar=>
      value.bind (fun scalar=>(MachineState.bits 64 scalar).toOption)) equal
    simpa [MachineState.bits,Except.toOption] using decoded
  have inject32 (x y : BitVec 32)
      (equal : (some (.bits 32 x):Option Scalar)=some (.bits 32 y)) : x=y:=by
    have decoded:=congrArg (fun value : Option Scalar=>
      value.bind (fun scalar=>(MachineState.bits 32 scalar).toOption)) equal
    simpa [MachineState.bits,Except.toOption] using decoded
  exact ⟨inject64 _ _ (words.1.symm.trans known.1),
    inject64 _ _ (words.2.1.symm.trans known.2.1),
    inject64 _ _ (words.2.2.1.symm.trans known.2.2.1),
    inject32 _ _ (words.2.2.2.symm.trans known.2.2.2.1)⟩

#print axioms EntrySnapshot.fixed_inputs
#print axioms complete_entry
end HopperMatmulParam
