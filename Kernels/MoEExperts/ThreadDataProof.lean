import Kernels.MoEExperts.InactiveRunProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

inductive ThreadOutcome where
  | rowInactive
  | colInactive
  | unselected (value : BitVec 32) (route write : MemoryAccess SymbolicByte)
  | selected (value : BitVec 32) (route : MemoryAccess SymbolicByte)
      (history : List IterationData) (write : MemoryAccess SymbolicByte)
structure ThreadData where
  answers : ∀ slot,ParameterAnswer slot
  outcome : ThreadOutcome
def ThreadData.state (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) : MachineState :=
  parameterPrefix p thread d.answers 9

def ThreadData.valid (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle) : Prop :=
  (∀ slot,(d.answers slot).value=(expectedAnswer p slot).value) ∧
  match d.outcome with
  | .rowInactive=>rowInactive p thread p.arena.n=true
  | .colInactive=>rowInactive p thread p.arena.n=false ∧ colInactive p thread p.arena.h=true
  | .unselected value route write=>
    rowInactive p thread p.arena.n=false ∧ colInactive p thread p.arena.h=false ∧
    routeDifferent p thread value=true ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (p.arena.pointer 2+routeOffset p thread) (encodeInteger .w32 value) 4=.ok route ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (outputAddress (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread))
      ⟨4,by decide,realBytes .f32 0⟩ 4=.ok write
  | .selected value route history write=>
    rowInactive p thread p.arena.n=false ∧ colInactive p thread p.arena.h=false ∧
    routeDifferent p thread value=false ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (p.arena.pointer 2+routeOffset p thread) (encodeInteger .w32 value) 4=.ok route ∧
    history.length=p.arena.d.toNat ∧
    HistoryValid p thread O (selectedEntry p thread (d.state p thread) value route) p.arena.d
      (p.arena.pointer 3+xRowBytes p thread)
      (selectedWeight p thread+columnBytes p thread) (strideBytes p) history ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (outputAddress (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread))
      ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩ 4=.ok write
def ThreadData.oracleAnswers (d : ThreadData) (O : Oracle) : Prop :=
  (∀ slot,O slot.val=.scalar (d.answers slot).value) ∧
  match d.outcome with
  | .rowInactive | .colInactive=>True
  | .unselected value .. | .selected value ..=>O 9=.scalar (.bits 32 value)
def ThreadData.exitInstruction (d : ThreadData) : Nat :=
  match d.outcome with
  | .rowInactive=>21
  | .colInactive=>23
  | .unselected ..=>38
  | .selected _ _ history _=>47+9*history.length
def ThreadData.final (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) : MachineState :=
  match d.outcome with
  | .rowInactive=>exitResult p thread (afterRowGuard p thread (d.state p thread) p.arena.n)
  | .colInactive=>exitResult p thread (afterColGuard p thread (d.state p thread) p.arena.n p.arena.h)
  | .unselected value route write=>unselectedFinal p thread (d.state p thread) value route write
  | .selected value route history write=>selectedFinal p thread (d.state p thread) value route history write

theorem consistent_thread_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    ∃ d : ThreadData,d.valid p thread (e.execution.oracle thread) ∧ d.oracleAnswers (e.execution.oracle thread) ∧
      runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)=d.final p thread := by
  obtain ⟨answers,oracle,states⟩:=complete_parameter_normal_form p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)
  have values : ∀ slot,(answers slot).value=(expectedAnswer p slot).value:=by
    intro slot
    exact OracleValue.scalar.inj ((oracle slot).symm.trans
      (consistent_parameters p profile initial routes inputs weights pre e consistent complete thread slot))
  have rowGuard:=consistent_row_guard p profile initial routes inputs weights pre e consistent complete thread
  cases hr : rowInactive p thread p.arena.n with
  | true=>
    obtain ⟨bound,final⟩:=complete_row_inactive p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread) rowGuard hr
    let d : ThreadData:=⟨answers,.rowInactive⟩
    refine ⟨d,⟨values,hr⟩,⟨oracle,trivial⟩,?_⟩
    simpa only [d,ThreadData.final,unselectedFinal,ThreadData.state,states 9 (by omega)] using final
  | false=>
    have colGuard:=consistent_col_guard p profile initial routes inputs weights pre e consistent complete thread hr
    cases hc : colInactive p thread p.arena.h with
    | true=>
      obtain ⟨bound,final⟩:=complete_col_inactive p profile thread (e.execution.oracle thread)
        (e.execution.steps thread) (complete thread) colGuard hr hc
      let d : ThreadData:=⟨answers,.colInactive⟩
      refine ⟨d,⟨values,hr,hc⟩,⟨oracle,trivial⟩,?_⟩
      simpa only [d,ThreadData.final,unselectedFinal,ThreadData.state,states 9 (by omega)] using final
    | false=>
      obtain ⟨value,route,query,access,reached⟩:=consistent_route_dispatch p profile initial routes inputs weights
        pre e consistent complete thread hr hc
      have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
        (e.execution.steps thread) (complete thread) 9 (by omega)
      have params : ∀ slot : ParameterSlot,
          (runState p profile thread (e.execution.oracle thread) 9).registers (slotDst slot)=
            some (expectedAnswer p slot).value:=
        consistent_parameter_registers p profile initial routes inputs weights pre e consistent complete thread
      cases selected : routeDifferent p thread value with
      | true=>
        obtain ⟨write,actual,bound,final⟩:=complete_unselected_route p profile thread (e.execution.oracle thread)
          (e.execution.steps thread) _ value route base.2.1 params hr hc selected (complete thread) reached
        let d : ThreadData:=⟨answers,.unselected value route write⟩
        refine ⟨d,⟨values,hr,hc,selected,access,actual⟩,⟨oracle,query⟩,?_⟩
        simpa only [d,ThreadData.final,unselectedFinal,ThreadData.state,states 9 (by omega)] using final
      | false=>
        obtain ⟨history,write,length,valid,actual,bound,final⟩:=complete_selected_route p profile thread
          (e.execution.oracle thread) (e.execution.steps thread) _ value route base.1 base.2.1 params
          hr hc selected (complete thread) reached
        let d : ThreadData:=⟨answers,.selected value route history write⟩
        refine ⟨d,⟨values,hr,hc,selected,access,length,?_,actual⟩,⟨oracle,query⟩,?_⟩
        · simpa only [d,ThreadData.state,states 9 (by omega)] using valid
        · simpa only [d,ThreadData.final,unselectedFinal,ThreadData.state,states 9 (by omega)] using final

#print axioms consistent_thread_data
end MoEExperts
