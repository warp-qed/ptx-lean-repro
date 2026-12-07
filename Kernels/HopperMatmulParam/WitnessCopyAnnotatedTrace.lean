import Kernels.HopperMatmulParam.WitnessIterationTransferFactsProof
import Kernels.HopperMatmulParam.WitnessSelectedTrace
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
/-- Proof annotations on the same selected interpreter runs, retaining
per-iteration actual copy access/value provenance. -/
inductive CopyAnnotatedLoopTrace (p : Params) (initial : InitialMemory)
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
      (copies : RefillDataAccessFacts p initial thread O counter producer snapshot.computed.final snapshot.refilled)
      (exit : loopFlag counter tripCount=false) :
      CopyAnnotatedLoopTrace p initial profile thread O answers tripCount producer
        index counter entry snapshot.steps snapshot.final
  | advance {index counter entry}
      (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
      (maps : ∀ role : Fin 2,entry.registers (20+role.val)=
        some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
      (single : snapshot.computed.steps=19)
      (a : snapshot.computed.data.a.values=answers.a counter.toNat)
      (b : (fun i=>(snapshot.computed.data.b i).2)=answers.b counter.toNat)
      (result : snapshot.computed.data.result=answers.result counter.toNat)
      (copies : RefillDataAccessFacts p initial thread O counter producer snapshot.computed.final snapshot.refilled)
      (again : loopFlag counter tripCount=true) {count final}
      (tail : CopyAnnotatedLoopTrace p initial profile thread O answers tripCount producer
        (index+snapshot.steps) (nextCounter counter) snapshot.final count final) :
      CopyAnnotatedLoopTrace p initial profile thread O answers tripCount producer
        index counter entry (count+snapshot.steps) final

theorem CopyAnnotatedLoopTrace.projection
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {answers : LoopAnswers}
    {tripCount : BitVec 32} {producer : Bool} {index count : Nat}
    {counter : BitVec 32} {entry final : MachineState}
    (trace : CopyAnnotatedLoopTrace p initial profile thread O answers tripCount producer
      index counter entry count final) :
    SelectedLoopTrace p initial profile thread O answers tripCount producer index counter entry count final := by
  induction trace with
  | finish snapshot maps single a b result copies exit=>exact .finish snapshot maps single a b result exit
  | advance snapshot maps single a b result copies again tail ih=>exact .advance snapshot maps single a b result again ih
#print axioms CopyAnnotatedLoopTrace.projection
end HopperMatmulParam.Witness
