import Common.Proof.Execution.Collectives.WgmmaDataRules
import Common.Proof.Execution.Collectives.WgmmaInputBindingRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

private theorem operandSource_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value:=by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- Recover every ACTUAL shared-A read from the successful operand reader.
Both its scalar and memory event come from that reader, not a matrix oracle
or an application specification. The register-A case is excluded only by
this actual returned storage record being shared. -/
theorem readWgmmaA_shared_actual (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs) (descriptor : WgmmaDescriptor) (transpose : Bool)
    (success : state.readWgmmaA geometry thread memory oracle spec=.ok result)
    (storage : result.storage=.shared descriptor transpose) (element : Fin 8) :
    ∃ access : MemoryAccess SymbolicByte,
      wgmmaSharedRead memory (geometry.threadId thread) oracle (state.query+element.val) spec.format descriptor transpose
        (wgmma64A (wgmmaThreadLane (geometry.threadId thread)) element).row.val
        (wgmma64A (wgmmaThreadLane (geometry.threadId thread)) element).column.val=.ok (access,result.values element) ∧
      wgmmaReadEvent (geometry.threadId thread) state.instruction element.val access∈result.events:=by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,readValues,success⟩:=operandSource_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    cases storage
  | shared register actualTranspose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,readOperand,success⟩:=operandSource_bind_success _ _ _ success
    obtain ⟨raw,readBits,success⟩:=operandSource_bind_success _ _ _ success
    obtain ⟨reads,readValues,success⟩:=operandSource_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    cases storage
    refine ⟨(reads element).1,?_,?_⟩
    · exact traverseFin_success 8 _ reads readValues element
    · exact List.mem_map.mpr ⟨element,by simp,rfl⟩

/-- All shared-A input events remain in the actual successful issue's next
state, with their original payload read and source identity. -/
theorem WgmmaData.shared_a_actual {spec : WgmmaInstruction} (data : WgmmaData spec)
    (state next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) (valid : data.Valid state next geometry thread memory oracle)
    (descriptor : WgmmaDescriptor) (transpose : Bool)
    (storage : (data.record state).aStorage=.shared descriptor transpose) (element : Fin 8) :
    ∃ access : MemoryAccess SymbolicByte,
      wgmmaSharedRead memory (geometry.threadId thread) oracle (state.query+element.val) spec.format descriptor transpose
        (wgmma64A (wgmmaThreadLane (geometry.threadId thread)) element).row.val
        (wgmma64A (wgmmaThreadLane (geometry.threadId thread)) element).column.val=.ok (access,(data.record state).a element) ∧
      wgmmaReadEvent (geometry.threadId thread) state.instruction element.val access∈next.events:=by
  obtain ⟨access,read,member⟩:=readWgmmaA_shared_actual state geometry thread memory oracle spec data.a descriptor transpose
    valid.aInputs storage element
  refine ⟨access,read,?_⟩
  rw [valid.nextState,data.emitted_events]
  exact List.mem_append_left _ (List.mem_append_right _ member)

/-- The B-side uses the actual evaluator's per-piece read, for every dense
m64nNk16 width supported by the retained evaluator. -/
theorem WgmmaData.shared_b_actual {spec : WgmmaInstruction} (data : WgmmaData spec)
    (state next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) (valid : data.Valid state next geometry thread memory oracle)
    (piece : Fin (spec.n.val+1)) :
    wgmmaSharedRead memory (geometry.threadId thread) oracle (data.a.query+piece.val) spec.format
      (data.record state).bDescriptor spec.transposeB
      (wgmma64B spec.n (wgmmaThreadLane (geometry.threadId thread)) piece).column.val
      (wgmma64B spec.n (wgmmaThreadLane (geometry.threadId thread)) piece).row.val=.ok (data.b piece) ∧
    wgmmaReadEvent (geometry.threadId thread) state.instruction (8+piece.val) (data.b piece).1∈next.events:=by
  refine ⟨valid.bReads piece,?_⟩
  rw [valid.nextState,data.emitted_events]
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨piece,by simp,rfl⟩

theorem WgmmaData.actual_async_issue_mem {spec : WgmmaInstruction} (data : WgmmaData spec)
    (state next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) (valid : data.Valid state next geometry thread memory oracle) :
    WgmmaData.issue state geometry thread∈next.events:=by
  rw [valid.nextState,data.emitted_events]
  simp

#print axioms readWgmmaA_shared_actual
#print axioms WgmmaData.shared_a_actual
#print axioms WgmmaData.shared_b_actual
#print axioms WgmmaData.actual_async_issue_mem
end PTX.Model.MachineState
