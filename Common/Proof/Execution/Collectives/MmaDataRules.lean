import Common.PTX.MemoryModel.Protocols.MmaProtocol
import Common.Proof.Values.FiniteRules
import Common.Proof.Execution.State.MatrixRegisterRules

namespace PTX.Model.MachineState
private theorem mmaData_bind_success {α β : Type} (value : Except MachineFault α)
    (action : α → Except MachineFault β) (result : β) (h : (value >>= action)=.ok result) :
    ∃ input,value=.ok input ∧ action input=.ok result := by
  cases value with
  | error fault=>cases h
  | ok input=>exact ⟨input,rfl,h⟩

structure MmaData where
  a : Fin 4 → Fin 2 → ℝ
  b : Fin 2 → Fin 2 → ℝ
  accumulator : Fin 4 → ℝ
  result : Fin 4 → ℝ

def MmaData.record (d : MmaData) (s : MachineState) (spec : Mma16816Instruction) : Mma16816Record :=
  {pc:=s.pc,format:=spec.format
   a:=fun i=>d.a ⟨i.val/2,by omega⟩ ⟨i.val%2,by omega⟩
   b:=fun i=>d.b ⟨i.val/2,by omega⟩ ⟨i.val%2,by omega⟩
   accumulator:=d.accumulator,result:=d.result}

def MmaData.next (d : MmaData) (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : Mma16816Instruction) : MachineState :=
  let next : MachineState:={s with query:=s.query+4,events:=s.events++
    [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.mma16816 (d.record s spec)⟩]}
  (next.writeRegisters 4 spec.destination (fun i=>.real .f32 (d.result i))).advance

def MmaData.valid (d : MmaData) (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (spec : Mma16816Instruction) : Prop :=
  spec.format.isHalf=true ∧ ((List.finRange 4).map spec.destination).Nodup ∧
  (∀ i : Fin 4,(s.operand geometry thread (spec.a i) >>= packedHalf spec.format 2)=.ok (d.a i)) ∧
  (∀ i : Fin 2,(s.operand geometry thread (spec.b i) >>= packedHalf spec.format 2)=.ok (d.b i)) ∧
  (∀ i : Fin 4,(s.operand geometry thread (spec.accumulator i) >>= real .f32)=.ok (d.accumulator i)) ∧
  (∀ i : Fin 4,(readOracle oracle (s.query+i.val) >>=
    fun value=>(real .f32 value).mapError (fun _=>MachineFault.oracleType))=.ok (d.result i)) ∧
  next=d.next s geometry thread spec

theorem evalMma16816_data_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (spec : Mma16816Instruction)
    (h : s.evalMma16816 geometry thread oracle spec=.ok next) :
    ∃ d : MmaData,d.valid s next geometry thread oracle spec := by
  classical
  cases hf : spec.format.isHalf with
  | false=>simp [evalMma16816,hf,bind,Except.bind] at h
  | true=>
    by_cases hn : ((List.finRange 4).map spec.destination).Nodup
    · simp only [evalMma16816,hf,Bool.not_true,Bool.false_eq_true,ite_false,hn,not_true_eq_false] at h
      simp only [pure,Except.pure,bind,Except.bind] at h
      obtain ⟨a,ha,h⟩:=mmaData_bind_success _ _ _ h
      obtain ⟨b,hb,h⟩:=mmaData_bind_success _ _ _ h
      obtain ⟨c,hc,h⟩:=mmaData_bind_success _ _ _ h
      obtain ⟨d,hd,h⟩:=mmaData_bind_success _ _ _ h
      simp only [pure,Except.pure,Except.ok.injEq] at h
      exact ⟨⟨a,b,c,d⟩,hf,hn,traverseFin_success 4 _ a ha,
        traverseFin_success 2 _ b hb,traverseFin_success 4 _ c hc,traverseFin_success 4 _ d hd,h.symm⟩
    · simp [evalMma16816,hf,hn,bind,Except.bind] at h

theorem evalMma16816_of_data (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (spec : Mma16816Instruction)
    (d : MmaData) (valid : d.valid s next geometry thread oracle spec) :
    s.evalMma16816 geometry thread oracle spec=.ok next := by
  classical
  obtain ⟨hf,hregisters,ha,hb,hc,hd,hnext⟩:=valid
  have hA:=traverseFin_of_success 4 _ d.a ha
  have hB:=traverseFin_of_success 2 _ d.b hb
  have hC:=traverseFin_of_success 4 _ d.accumulator hc
  have hD:=traverseFin_of_success 4 _ d.result hd
  simp only [bind,Except.bind] at hA hB hC hD
  rw [hnext]
  simp [evalMma16816,hf,hregisters,hA,hB,hC,hD,MmaData.next,MmaData.record,
    pure,Except.pure,bind,Except.bind]

#print axioms evalMma16816_data_provenance
#print axioms evalMma16816_of_data
end PTX.Model.MachineState

namespace PTX.Model.MachineState
theorem MmaData.result_register (d : MmaData) (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : Mma16816Instruction)
    (distinct : ((List.finRange 4).map spec.destination).Nodup) (i : Fin 4) :
    (d.next s geometry thread spec).registers (spec.destination i)=some (.real .f32 (d.result i)) := by
  exact writeRegisters_lookup _ 4 spec.destination (fun i=>.real .f32 (d.result i)) distinct i

#print axioms MmaData.result_register
end PTX.Model.MachineState

namespace PTX.Model.MachineState

/-- The ISA result rule is applied to the actual event emitted by this
successful evaluation. Every group member is constrained by the shared
32-lane protocol, not an application-supplied matrix or expected output. -/
theorem evalMma16816_result_of_protocol (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (spec : Mma16816Instruction)
    (g : ExecutionGraph SymbolicByte) (matching : Mma16816Matching)
    (rules : g.Mma16816Protocol geometry matching)
    (h : s.evalMma16816 geometry thread oracle spec=.ok next) :
    ∃ d : MmaData,d.valid s next geometry thread oracle spec ∧
      ∀ id,g.mma16816? id=some (⟨geometry.threadId thread,s.instruction,0,0⟩,d.record s spec) →
        ∃ group,g.validMma16816Group matching id ⟨geometry.threadId thread,s.instruction,0,0⟩ (d.record s spec) group ∧
          (∀ lane,(group.point lane).thread ∈ geometry.threads) ∧
          ∀ i : Fin 4,next.registers (spec.destination i)=
            some (.real .f32 (mma16816Expected group.record (geometry.threadId thread).lane i)) := by
  obtain ⟨d,hd⟩:=evalMma16816_data_provenance s next geometry thread oracle spec h
  refine ⟨d,hd,?_⟩
  intro id he
  obtain ⟨group,hgroup,hlaunched,hresult⟩:=
    ExecutionGraph.mma16816_result_from_actual_group g geometry matching rules id
      ⟨geometry.threadId thread,s.instruction,0,0⟩ (d.record s spec) he
  refine ⟨group,hgroup,hlaunched,?_⟩
  intro i
  rw [hd.2.2.2.2.2.2]
  have hr:=d.result_register s geometry thread spec hd.2.1 i
  have hv : d.result i=mma16816Expected group.record (geometry.threadId thread).lane i := hresult i
  exact hr.trans (congrArg (fun value=>some (Scalar.real .f32 value)) hv)

theorem MmaData.emitted_event (d : MmaData) (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : Mma16816Instruction) :
    (d.next s geometry thread spec).events=s.events++
      [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.mma16816 (d.record s spec)⟩] := by
  unfold MmaData.next writeRegisters
  generalize h : List.finRange 4=registers
  have preserved : ∀ (registers : List (Fin 4)) (start : MachineState),
      (registers.foldl (fun state i=>state.write (spec.destination i) (.real .f32 (d.result i))) start).events=start.events := by
    intro registers
    induction registers with
    | nil=>intro start;rfl
    | cons i rest ih=>
      intro start
      change (rest.foldl _ (start.write (spec.destination i) (.real .f32 (d.result i)))).events=start.events
      exact ih _
  exact preserved registers _

#print axioms evalMma16816_result_of_protocol
#print axioms MmaData.emitted_event
end PTX.Model.MachineState
