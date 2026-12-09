import Common.PTX.Semantics.WgmmaMachine
import Common.PTX.MemoryModel.Protocols.WgmmaProtocol
import Common.Proof.Values.FiniteRules
import Common.Proof.Execution.State.MatrixRegisterRules

namespace PTX.Model.MachineState

private theorem wgmmaData_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (result : β) (h : (input >>= action)=.ok result) :
    ∃ value,input=.ok value ∧ action value=.ok result := by
  cases input with
  | error fault=>cases h
  | ok value=>exact ⟨value,rfl,h⟩

/-- Snapshot of the existing evaluator's actual operand reads and oracle
results. It contains no matrix-product equation or synchronization assumption. -/
structure WgmmaData (spec : WgmmaInstruction) where
  accumulate : Bool
  a : WgmmaAInputs
  bOperand : Scalar
  rawB : BitVec 64
  b : Fin (spec.n.val+1) → MemoryAccess SymbolicByte × ℝ
  accumulator : Fin spec.n.accumulators → ℝ
  result : Fin spec.n.accumulators → ℝ

def WgmmaData.record {spec : WgmmaInstruction} (d : WgmmaData spec)
    (s : MachineState) : WgmmaIssueRecord spec.n :=
  { pc:=s.pc,format:=spec.format,destination:=spec.destination
    aStorage:=d.a.storage,bDescriptor:=⟨d.rawB⟩,transposeB:=spec.transposeB
    accumulate:=d.accumulate,negateA:=spec.negateA,negateB:=spec.negateB
    a:=d.a.values,b:=fun i=>(d.b i).2,accumulator:=d.accumulator,result:=d.result }

def WgmmaData.operation {spec : WgmmaInstruction} (d : WgmmaData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry) : Event SymbolicByte :=
  ⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.wgmmaIssue spec.n (d.record s)⟩

def WgmmaData.issue (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) : Event SymbolicByte :=
  ⟨.program ⟨geometry.threadId thread,s.instruction,1,0⟩,
    .asyncIssue ⟨⟨geometry.threadId thread,s.instruction,0⟩,.group .wgmma⟩⟩

def WgmmaData.bEvents {spec : WgmmaInstruction} (d : WgmmaData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry) : List (Event SymbolicByte) :=
  (List.finRange (spec.n.val+1)).map (fun i=>
    wgmmaReadEvent (geometry.threadId thread) s.instruction (8+i.val) (d.b i).1)

def WgmmaData.next {spec : WgmmaInstruction} (d : WgmmaData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry) : MachineState :=
  let next : MachineState :=
    { s with
      query:=d.a.query+(spec.n.val+1)+spec.n.accumulators
      events:=s.events++[d.operation s geometry thread,WgmmaData.issue s geometry thread]++
        d.a.events++d.bEvents s geometry thread }
  (next.writeRegisters spec.n.accumulators spec.destination (fun i=>.real .f32 (d.result i))).advance

structure WgmmaData.Valid {spec : WgmmaInstruction} (d : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) : Prop where
  format : spec.format.isHalf=true
  distinct : ((List.finRange spec.n.accumulators).map spec.destination).Nodup
  scaleD : s.wgmmaScaleD spec.scaleD=.ok d.accumulate
  aInputs : s.readWgmmaA geometry thread environment oracle spec=.ok d.a
  bRegister : s.operand geometry thread (.register spec.b)=.ok d.bOperand
  bBits : bits 64 d.bOperand=.ok d.rawB
  bReads : ∀ i : Fin (spec.n.val+1),
    (let position:=wgmma64B spec.n (wgmmaThreadLane (geometry.threadId thread)) i
     wgmmaSharedRead environment (geometry.threadId thread) oracle (d.a.query+i.val)
       spec.format ⟨d.rawB⟩ spec.transposeB position.column.val position.row.val)=.ok (d.b i)
  accumulatorReads : (if d.accumulate then
      traverseFin spec.n.accumulators (fun i=>do
        real .f32 (←s.operand geometry thread (.register (spec.destination i))))
    else pure (fun _=>(0:ℝ)))=.ok d.accumulator
  resultReads : ∀ i : Fin spec.n.accumulators,
    ((readOracle oracle (d.a.query+(spec.n.val+1)+i.val) >>= real .f32).mapError
      (fun _=>MachineFault.oracleType))=.ok (d.result i)
  nextState : next=d.next s geometry thread

theorem evalWgmma_data_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (h : s.evalWgmma geometry thread environment oracle spec=.ok next) :
    ∃ d : WgmmaData spec,d.Valid s next geometry thread environment oracle := by
  classical
  cases hf : spec.format.isHalf with
  | false=>simp [evalWgmma,hf,bind,Except.bind] at h
  | true=>
    by_cases hn : ((List.finRange spec.n.accumulators).map spec.destination).Nodup
    · simp only [evalWgmma,hf,Bool.not_true,Bool.false_eq_true,ite_false,hn,not_true_eq_false] at h
      simp only [pure,Except.pure,bind,Except.bind] at h
      obtain ⟨acc,ha,h⟩:=wgmmaData_bind_success _ _ _ h
      obtain ⟨a,hA,h⟩:=wgmmaData_bind_success _ _ _ h
      obtain ⟨bOperand,hOperand,h⟩:=wgmmaData_bind_success _ _ _ h
      obtain ⟨rawB,hBits,h⟩:=wgmmaData_bind_success _ _ _ h
      obtain ⟨b,hB,h⟩:=wgmmaData_bind_success _ _ _ h
      cases acc with
      | false=>
        simp only [Bool.false_eq_true,ite_false] at h
        obtain ⟨d,hD,h⟩:=wgmmaData_bind_success _ _ _ h
        simp only [pure,Except.pure,Except.ok.injEq] at h
        refine ⟨⟨false,a,bOperand,rawB,b,fun _=>0,d⟩,?_⟩
        exact ⟨hf,hn,ha,hA,hOperand,hBits,traverseFin_success _ _ b hB,rfl,
          traverseFin_success _ _ d hD,h.symm⟩
      | true=>
        simp only [ite_true] at h
        obtain ⟨c,hC,h⟩:=wgmmaData_bind_success _ _ _ h
        obtain ⟨d,hD,h⟩:=wgmmaData_bind_success _ _ _ h
        simp only [pure,Except.pure,Except.ok.injEq] at h
        refine ⟨⟨true,a,bOperand,rawB,b,c,d⟩,?_⟩
        exact ⟨hf,hn,ha,hA,hOperand,hBits,traverseFin_success _ _ b hB,hC,
          traverseFin_success _ _ d hD,h.symm⟩
    · simp [evalWgmma,hf,hn,bind,Except.bind] at h

theorem evalWgmma_of_data (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (d : WgmmaData spec)
    (valid : d.Valid s next geometry thread environment oracle) :
    s.evalWgmma geometry thread environment oracle spec=.ok next := by
  classical
  have hB:=traverseFin_of_success _ _ d.b valid.bReads
  have hD:=traverseFin_of_success _ _ d.result valid.resultReads
  rw [valid.nextState]
  simp only [bind,Except.bind] at hB hD
  have hC:=valid.accumulatorReads
  cases hacc : d.accumulate with
  | false=>
    simp only [hacc,Bool.false_eq_true,ite_false,pure,Except.pure] at hC
    have hc0 : d.accumulator=(fun _=>0) := (Except.ok.inj hC).symm
    simp [evalWgmma,valid.format,valid.distinct,valid.scaleD,valid.aInputs,
      valid.bRegister,valid.bBits,hB,hacc,hc0,hD,
      WgmmaData.next,WgmmaData.record,WgmmaData.operation,WgmmaData.issue,WgmmaData.bEvents,
      pure,Except.pure,bind,Except.bind]
  | true=>
    simp only [hacc,ite_true,bind,Except.bind] at hC
    simp [evalWgmma,valid.format,valid.distinct,valid.scaleD,valid.aInputs,
      valid.bRegister,valid.bBits,hB,hacc,hC,hD,
      WgmmaData.next,WgmmaData.record,WgmmaData.operation,WgmmaData.issue,WgmmaData.bEvents,
      pure,Except.pure,bind,Except.bind]

theorem WgmmaData.result_register {spec : WgmmaInstruction} (d : WgmmaData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (distinct : ((List.finRange spec.n.accumulators).map spec.destination).Nodup)
    (i : Fin spec.n.accumulators) :
    (d.next s geometry thread).registers (spec.destination i)=some (.real .f32 (d.result i)) := by
  exact writeRegisters_lookup _ spec.n.accumulators spec.destination (fun i=>.real .f32 (d.result i)) distinct i

theorem WgmmaData.emitted_events {spec : WgmmaInstruction} (d : WgmmaData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry) :
    (d.next s geometry thread).events=s.events++
      [d.operation s geometry thread,WgmmaData.issue s geometry thread]++
        d.a.events++d.bEvents s geometry thread := by
  exact writeRegisters_events _ spec.n.accumulators spec.destination (fun i=>.real .f32 (d.result i))

/-- Apply the existing guarded product rule to the exact issue record emitted
by this evaluator. Insufficient synchronization leaves the result unrestricted. -/
theorem evalWgmma_result_of_protocol {kernel : KernelLaunch} (e : ExecutionCandidate kernel)
    (s next : MachineState) (thread : ThreadCoord kernel.geometry) (oracle : Oracle)
    (spec : WgmmaInstruction) (g : ExecutionGraph SymbolicByte)
    (matching : WgmmaMatching) (controls : WgmmaControlMatching)
    (cause : PhysicalByte → Rel Nat)
    (rules : g.WgmmaProtocol e matching controls cause)
    (h : s.evalWgmma kernel.geometry thread kernel.memory oracle spec=.ok next) :
    ∃ d : WgmmaData spec,d.Valid s next kernel.geometry thread kernel.memory oracle ∧
      ∀ id,g.wgmmaIssue? id=some
          (⟨kernel.geometry.threadId thread,s.instruction,0,0⟩,⟨spec.n,d.record s⟩) →
        ∃ group,g.validWgmmaGroup matching id
            ⟨kernel.geometry.threadId thread,s.instruction,0,0⟩ (d.record s) group ∧
          (∀ lane,(group.point lane).thread ∈ kernel.geometry.threads) ∧
          (g.wgmmaGroupSynchronized e cause group →
            ∀ i,next.registers (spec.destination i)=some
              (.real .f32 (wgmma64Expected group.record
                (wgmmaThreadLane (kernel.geometry.threadId thread)) i))) := by
  obtain ⟨d,hd⟩:=evalWgmma_data_provenance s next kernel.geometry thread kernel.memory oracle spec h
  refine ⟨d,hd,?_⟩
  intro id he
  obtain ⟨group,hgroup,hlaunched⟩:=rules.groups.complete id
    ⟨kernel.geometry.threadId thread,s.instruction,0,0⟩ spec.n (d.record s) he
  refine ⟨group,hgroup,hlaunched,?_⟩
  intro safe i
  have result:=rules.result id ⟨kernel.geometry.threadId thread,s.instruction,0,0⟩
    spec.n (d.record s) group he hgroup safe i
  rw [hd.nextState]
  exact (d.result_register s kernel.geometry thread hd.distinct i).trans
    (congrArg (fun value=>some (Scalar.real .f32 value)) result)

#print axioms evalWgmma_result_of_protocol
#print axioms evalWgmma_data_provenance
#print axioms evalWgmma_of_data
#print axioms WgmmaData.result_register
#print axioms WgmmaData.emitted_events

end PTX.Model.MachineState
