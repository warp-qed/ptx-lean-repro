import Kernels.HopperMatmulParam.WitnessLoopProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Proof annotations for the chosen existential data stream. Every node
retains the actual interpreter iteration, one successful poll, and its
concrete A/B/result answers. This adds no execution or consistency rule. -/
inductive SelectedLoopTrace (p : Params) (initial : InitialMemory)
    (profile : MachineProfile) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (answers : LoopAnswers) (tripCount : BitVec 32) (producer : Bool) :
    Nat → BitVec 32 → MachineState → Nat → MachineState → Prop where
  | finish {index counter entry}
      (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
      (maps : ∀ role : Fin 2,entry.registers (20+role.val)=
        some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
      (single : snapshot.computed.steps=19)
      (a : snapshot.computed.data.a.values=answers.a counter.toNat)
      (b : (fun i=>(snapshot.computed.data.b i).2)=answers.b counter.toNat)
      (result : snapshot.computed.data.result=answers.result counter.toNat)
      (exit : loopFlag counter tripCount=false) :
      SelectedLoopTrace p initial profile thread O answers tripCount producer
        index counter entry snapshot.steps snapshot.final
  | advance {index counter entry}
      (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
      (maps : ∀ role : Fin 2,entry.registers (20+role.val)=
        some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
      (single : snapshot.computed.steps=19)
      (a : snapshot.computed.data.a.values=answers.a counter.toNat)
      (b : (fun i=>(snapshot.computed.data.b i).2)=answers.b counter.toNat)
      (result : snapshot.computed.data.result=answers.result counter.toNat)
      (again : loopFlag counter tripCount=true) {count final}
      (tail : SelectedLoopTrace p initial profile thread O answers tripCount producer
        (index+snapshot.steps) (nextCounter counter) snapshot.final count final) :
      SelectedLoopTrace p initial profile thread O answers tripCount producer
        index counter entry (count+snapshot.steps) final

theorem SelectedLoopTrace.projection
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {answers : LoopAnswers}
    {tripCount : BitVec 32} {producer : Bool} {index count : Nat}
    {counter : BitVec 32} {entry final : MachineState}
    (trace : SelectedLoopTrace p initial profile thread O answers tripCount producer
      index counter entry count final) :
    LoopTrace p initial profile thread O tripCount producer index counter entry count final := by
  induction trace with
  | finish snapshot maps single a b result exit=>exact .finish snapshot exit
  | advance snapshot maps single a b result again tail ih=>exact .advance snapshot again ih
end HopperMatmulParam.Witness
