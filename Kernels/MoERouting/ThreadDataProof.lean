import Kernels.MoERouting.RunProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

inductive ThreadOutcome where
  | inactive
  | active (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte)
structure ThreadData where
  answers : ∀ slot,ParameterAnswer slot
  leftPtr : BitVec 64
  rightPtr : BitVec 64
  outputPtr : BitVec 64
  n : BitVec 32
  outcome : ThreadOutcome
def ThreadData.state (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) : MachineState :=
  parameterPrefix p thread d.answers 4
def ThreadData.valid (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) : Prop :=
  (d.answers 0).value=.bits 64 d.leftPtr ∧ (d.answers 1).value=.bits 64 d.rightPtr ∧
  (d.answers 2).value=.bits 64 d.outputPtr ∧ (d.answers 3).value=.bits 32 d.n ∧
  match d.outcome with
  | .inactive=>inactive p thread d.n=true
  | .active left right read0 read1 write=>
    inactive p thread d.n=false ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (d.leftPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
      ⟨4,by decide,realBytes .f32 left⟩ 4=.ok read0 ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (d.rightPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
      ⟨4,by decide,realBytes .f32 right⟩ 4=.ok read1 ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (d.outputPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
      (encodeInteger .w32 (routeWord left right)) 4=.ok write
def ThreadData.oracleAnswers (d : ThreadData) (O : Oracle) : Prop :=
  (∀ slot,O slot.val=.scalar (d.answers slot).value) ∧
  match d.outcome with
  | .inactive=>True
  | .active left right _ _ _=>O 4=.scalar (.real .f32 left) ∧ O 5=.scalar (.real .f32 right)
def ThreadData.exitInstruction (d : ThreadData) : Nat :=
  match d.outcome with | .inactive=>11 | .active ..=>20
noncomputable def ThreadData.final (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) :
    MachineState :=
  match d.outcome with
  | .inactive=>exitResult p thread (afterGuard p thread (d.state p thread) d.n)
  | .active left right read0 read1 write=>
    exitResult p thread (outputResult p thread
      (outputPointer (decisionState p thread (d.state p thread) d.n
        d.leftPtr d.rightPtr left right read0 read1) d.outputPtr
          (BitVec.ofNat 64 ((indexWord p thread).toNat*4))) write)

theorem complete_thread_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∃ d : ThreadData,d.valid p thread ∧ d.oracleAnswers O ∧
      runState p profile thread O steps=d.final p thread := by
  obtain ⟨answers,ho,hprefix⟩:=complete_parameter_normal_form p profile thread O steps complete
  obtain ⟨leftPtr,rightPtr,outputPtr,n,hl,hr,hout,hn,branch⟩:=
    complete_run_normal_form p profile thread O steps complete
  have h0 : (answers 0).value=.bits 64 leftPtr:=OracleValue.scalar.inj ((ho 0).symm.trans hl)
  have h1 : (answers 1).value=.bits 64 rightPtr:=OracleValue.scalar.inj ((ho 1).symm.trans hr)
  have h2 : (answers 2).value=.bits 64 outputPtr:=OracleValue.scalar.inj ((ho 2).symm.trans hout)
  have h3 : (answers 3).value=.bits 32 n:=OracleValue.scalar.inj ((ho 3).symm.trans hn)
  rcases branch with ⟨active,bound,final⟩ | ⟨active,left,right,read0,read1,write,o0,o1,ha,hb,hw,bound,final⟩
  · let d : ThreadData:=⟨answers,leftPtr,rightPtr,outputPtr,n,.inactive⟩
    refine ⟨d,⟨h0,h1,h2,h3,active⟩,⟨ho,trivial⟩,?_⟩
    simpa only [d,ThreadData.final,ThreadData.state,hprefix 4 (by omega)] using final
  · let d : ThreadData:=⟨answers,leftPtr,rightPtr,outputPtr,n,.active left right read0 read1 write⟩
    refine ⟨d,⟨h0,h1,h2,h3,active,ha,hb,hw⟩,⟨ho,o0,o1⟩,?_⟩
    simpa only [d,ThreadData.final,ThreadData.state,hprefix 4 (by omega)] using final

def inputOperation (p : Params) (thread : ThreadCoord (geometry p))
    (read : MemoryAccess SymbolicByte) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some read,none⟩
def outputOperation (p : Params) (thread : ThreadCoord (geometry p))
    (write : MemoryAccess SymbolicByte) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩
def inputEvent (p : Params) (thread : ThreadCoord (geometry p))
    (clock : Nat) (read : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,clock,0,0⟩,.memory (inputOperation p thread read)⟩
def outputEvent (p : Params) (thread : ThreadCoord (geometry p))
    (write : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,19,0,0⟩,.memory (outputOperation p thread write)⟩
def exitEvent (p : Params) (thread : ThreadCoord (geometry p)) (clock : Nat) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,clock,0,0⟩,.threadExit⟩
def ThreadData.events (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) :
    List (Event SymbolicByte) :=
  [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++
  (List.finRange 4).map (fun slot=>parameterEvent p thread slot (d.answers slot).encoded (d.answers slot).size)++
  (match d.outcome with
    | .inactive=>[]
    | .active _ _ read0 read1 write=>
      [inputEvent p thread 13 read0,inputEvent p thread 15 read1,outputEvent p thread write])++
  [exitEvent p thread d.exitInstruction]

theorem parameter_prefix_events (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) :
    (parameterPrefix p thread answers 4).events=
      [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++
      (List.finRange 4).map (fun slot=>parameterEvent p thread slot (answers slot).encoded (answers slot).size) := by
  simp [parameterPrefix,parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    MachineState.initial,parameterEvent,List.finRange]

theorem final_events (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread) : (d.final p thread).events=d.events p thread := by
  have frame:=parameter_prefix_frame p thread d.answers 4 (by omega)
  have clock:=frame.2.2.2
  have parameters:=parameter_prefix_events p thread d.answers
  rcases valid with ⟨h0,h1,h2,h3,outcome⟩
  cases kind : d.outcome with
  | inactive=>
    rw [kind] at outcome
    simp [ThreadData.final,ThreadData.events,ThreadData.exitInstruction,kind,ThreadData.state,
      exitResult,afterGuard,outcome,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.advance,MachineState.write,MachineState.emitMemory,clock,parameters,exitEvent]
  | active left right read0 read1 write=>
    rw [kind] at outcome
    simp [ThreadData.final,ThreadData.events,ThreadData.exitInstruction,kind,ThreadData.state,
      exitResult,outputResult,outputPointer,decisionState,scorePairState,selectedState,compared,
      secondResult,secondPointer,inputResult,afterInputPointer,afterOffset,
      afterGuard,outcome.1,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.advance,MachineState.write,MachineState.emitMemory,clock,parameters,
      exitEvent,inputEvent,outputEvent,inputOperation,outputOperation,List.append_assoc]

#print axioms complete_thread_data
#print axioms parameter_prefix_events
#print axioms final_events
end MoERouting
