import Kernels.MoECombine.ActiveRunProof
import Kernels.MoECombine.AddressArithmeticProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem complete_row_inactive (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited)
    (guard : runState p profile thread O 15=afterRowGuard p thread (runState p profile thread O 5) p.arena.n)
    (inactive : rowInactive p thread p.arena.n=true) :
    16≤steps ∧ runState p profile thread O steps=
      exitResult p thread (afterRowGuard p thread (runState p profile thread O 5) p.arena.n) := by
  have base:=complete_parameter_prefix p profile thread O steps complete 5 (by omega)
  have frame:=coordinate_prefix_frame p thread (runState p profile thread O 5) 8 (by omega)
  have running : (runState p profile thread O 15).status=.running:=by
    rw [guard]
    simp [afterRowGuard,afterRowCompare,inactive,MachineState.advance,MachineState.write,
      frame.2.1,base.2.1]
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p) O
    steps 15 complete running
  have final:=row_out_of_range_exits p profile thread O _ p.arena.n base.2.1 inactive guard
  have exited : (runState p profile thread O 16).status=.exited:=by rw [final];rfl
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O 16 (steps-16) exited
  have count : 16+(steps-16)=steps:=by omega
  rw [count] at freeze
  exact ⟨by omega,freeze.trans final⟩

theorem complete_col_inactive (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited)
    (guard : runState p profile thread O 17=afterColGuard p thread (runState p profile thread O 5) p.arena.n p.arena.h)
    (activeRow : rowInactive p thread p.arena.n=false) (inactive : colInactive p thread p.arena.h=true) :
    18≤steps ∧ runState p profile thread O steps=
      exitResult p thread (afterColGuard p thread (runState p profile thread O 5) p.arena.n p.arena.h) := by
  have base:=complete_parameter_prefix p profile thread O steps complete 5 (by omega)
  have frame:=coordinate_prefix_frame p thread (runState p profile thread O 5) 8 (by omega)
  have running : (runState p profile thread O 17).status=.running:=by
    rw [guard]
    simp [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,activeRow,inactive,
      MachineState.advance,MachineState.write,frame.2.1,base.2.1]
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p) O
    steps 17 complete running
  have final:=col_out_of_range_exits p profile thread O _ p.arena.n p.arena.h base.2.1 activeRow inactive guard
  have exited : (runState p profile thread O 18).status=.exited:=by rw [final];rfl
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O 18 (steps-18) exited
  have count : 18+(steps-18)=steps:=by omega
  rw [count] at freeze
  exact ⟨by omega,freeze.trans final⟩

inductive ThreadOutcome where
  | rowInactive
  | colInactive
  | active (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte)
structure ThreadData where
  answers : ∀ slot,ParameterAnswer slot
  outcome : ThreadOutcome
def ThreadData.state (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) : MachineState :=
  parameterPrefix p thread d.answers 5
def ThreadData.valid (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) : Prop :=
  (∀ slot,(d.answers slot).value=(expectedAnswer p slot).value) ∧
  match d.outcome with
  | .rowInactive=>rowInactive p thread p.arena.n=true
  | .colInactive=>rowInactive p thread p.arena.n=false ∧ colInactive p thread p.arena.h=true
  | .active left right readA readB write=>
    rowInactive p thread p.arena.n=false ∧ colInactive p thread p.arena.h=false ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (p.arena.pointer 6+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      ⟨4,by decide,realBytes .f32 left⟩ 4=.ok readA ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (p.arena.pointer 7+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      ⟨4,by decide,realBytes .f32 right⟩ 4=.ok readB ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (p.arena.pointer 8+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      ⟨4,by decide,realBytes .f32 (left+right)⟩ 4=.ok write
def ThreadData.oracleAnswers (d : ThreadData) (O : Oracle) : Prop :=
  (∀ slot,O slot.val=.scalar (d.answers slot).value) ∧
  match d.outcome with
  | .rowInactive | .colInactive=>True
  | .active left right _ _ _=>O 5=.scalar (.real .f32 left) ∧ O 6=.scalar (.real .f32 right)
def ThreadData.exitInstruction (d : ThreadData) : Nat :=
  match d.outcome with | .rowInactive=>16 | .colInactive=>18 | .active ..=>29
def ThreadData.final (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) : MachineState :=
  match d.outcome with
  | .rowInactive=>exitResult p thread (afterRowGuard p thread (d.state p thread) p.arena.n)
  | .colInactive=>exitResult p thread (afterColGuard p thread (d.state p thread) p.arena.n p.arena.h)
  | .active left right readA readB write=>activeFinal p thread (d.state p thread) left right readA readB write

theorem consistent_thread_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    ∃ d : ThreadData,d.valid p thread ∧ d.oracleAnswers (e.execution.oracle thread) ∧
      runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)=d.final p thread := by
  obtain ⟨answers,oracle,states⟩:=complete_parameter_normal_form p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)
  have values : ∀ slot,(answers slot).value=(expectedAnswer p slot).value:=by
    intro slot
    exact OracleValue.scalar.inj ((oracle slot).symm.trans
      (consistent_parameters p profile initial first second pre e consistent complete thread slot))
  have rowGuard:=consistent_row_guard p profile initial first second pre e consistent complete thread
  cases hr : rowInactive p thread p.arena.n with
  | true=>
    obtain ⟨bound,final⟩:=complete_row_inactive p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread) rowGuard hr
    let d : ThreadData:=⟨answers,.rowInactive⟩
    refine ⟨d,⟨values,hr⟩,⟨oracle,trivial⟩,?_⟩
    simpa only [d,ThreadData.final,ThreadData.state,states 5 (by omega)] using final
  | false=>
    have colGuard:=consistent_col_guard p profile initial first second pre e consistent complete thread hr
    cases hc : colInactive p thread p.arena.h with
    | true=>
      obtain ⟨bound,final⟩:=complete_col_inactive p profile thread (e.execution.oracle thread)
        (e.execution.steps thread) (complete thread) colGuard hr hc
      let d : ThreadData:=⟨answers,.colInactive⟩
      refine ⟨d,⟨values,hr,hc⟩,⟨oracle,trivial⟩,?_⟩
      simpa only [d,ThreadData.final,ThreadData.state,states 5 (by omega)] using final
    | false=>
      obtain ⟨left,right,readA,readB,write,oA,oB,aA,aB,aW,bound,final⟩:=
        consistent_active_run p profile initial first second pre e consistent complete thread hr hc
      let d : ThreadData:=⟨answers,.active left right readA readB write⟩
      refine ⟨d,⟨values,hr,hc,aA,aB,aW⟩,⟨oracle,oA,oB⟩,?_⟩
      simpa only [d,ThreadData.final,ThreadData.state,states 5 (by omega)] using final

def inputOperation (p : Params) (thread : ThreadCoord (geometry p)) (access : MemoryAccess SymbolicByte) :
    MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩
def outputOperation (p : Params) (thread : ThreadCoord (geometry p)) (access : MemoryAccess SymbolicByte) :
    MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩
def inputEvent (p : Params) (thread : ThreadCoord (geometry p)) (clock : Nat)
    (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,clock,0,0⟩,.memory (inputOperation p thread access)⟩
def outputEvent (p : Params) (thread : ThreadCoord (geometry p)) (access : MemoryAccess SymbolicByte) :
    Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,28,0,0⟩,.memory (outputOperation p thread access)⟩
def exitEvent (p : Params) (thread : ThreadCoord (geometry p)) (clock : Nat) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,clock,0,0⟩,.threadExit⟩
def ThreadData.events (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) :
    List (Event SymbolicByte) :=
  [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++
  (List.finRange 5).map (fun slot=>parameterEvent p thread slot (d.answers slot).encoded (d.answers slot).size)++
  (match d.outcome with
    | .rowInactive=>[]
    | .colInactive=>[]
    | .active _ _ readA readB write=>[inputEvent p thread 25 readA,inputEvent p thread 26 readB,outputEvent p thread write])++
  [exitEvent p thread d.exitInstruction]

theorem parameter_prefix_events (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) :
    (parameterPrefix p thread answers 5).events=
      [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++
      (List.finRange 5).map (fun slot=>parameterEvent p thread slot (answers slot).encoded (answers slot).size) := by
  simp [parameterPrefix,parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    MachineState.initial,parameterEvent,List.finRange]

theorem final_events (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread) : (d.final p thread).events=d.events p thread := by
  have frame:=parameter_prefix_frame p thread d.answers 5 (by omega)
  have clock:=frame.2.2.2
  have parameters:=parameter_prefix_events p thread d.answers
  have coords:=coordinate_prefix_frame p thread (d.state p thread) 8 (by omega)
  simp only [ThreadData.state] at coords
  rcases valid with ⟨values,outcome⟩
  cases kind : d.outcome with
  | rowInactive=>
    rw [kind] at outcome
    simp [ThreadData.final,ThreadData.events,ThreadData.exitInstruction,kind,ThreadData.state,
      exitResult,afterRowGuard,afterRowCompare,outcome,MachineState.advance,MachineState.write,
      coords.2.2.2.1,coords.2.2.2.2,ThreadData.state,clock,parameters,exitEvent]
  | colInactive=>
    rw [kind] at outcome
    simp [ThreadData.final,ThreadData.events,ThreadData.exitInstruction,kind,ThreadData.state,
      exitResult,afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,outcome.1,outcome.2,
      MachineState.advance,MachineState.write,coords.2.2.2.1,coords.2.2.2.2,
      ThreadData.state,clock,parameters,exitEvent]
  | active left right readA readB write=>
    rw [kind] at outcome
    have entry:=active_entry_frame p thread (d.state p thread) outcome.1 outcome.2.1
    simp only [ThreadData.state] at entry
    simp [ThreadData.final,ThreadData.events,ThreadData.exitInstruction,kind,activeFinal,
      exitResult,RealMemory.writeResult,RealMemory.readResult,sumState,
      MachineState.advance,MachineState.write,MachineState.emitMemory,
      entry.2.2.2.1,entry.2.2.2.2,ThreadData.state,clock,parameters,
      exitEvent,inputEvent,outputEvent,inputOperation,outputOperation,List.append_assoc]

#print axioms complete_row_inactive
#print axioms complete_col_inactive
#print axioms consistent_thread_data
#print axioms parameter_prefix_events
#print axioms final_events
end MoECombine
