import Kernels.HopperMatmulParam.WitnessWgmmaReadProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The actual shared-A operand reader, assembled from its eight lane inputs.
No synchronization or matrix-product equation is assumed to evaluate it. -/
theorem actual_wgmma_a_inputs
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (state : MachineState) (O : Oracle)
    (counter : BitVec 32) (values : Fin 8 → ℝ)
    (register : state.registers 23=some (.bits 64 (tileDescriptor (aBufferStart (stageIndex counter))).raw))
    (answers : ∀ i : Fin 8,O (state.query+i.val)=.scalar (.real .f16 (values i))) :
    ∃ input : MachineState.WgmmaAInputs,
      state.readWgmmaA (geometry p) thread (memory p initial) O multiplySpec=.ok input ∧
      input.storage=.shared (tileDescriptor (aBufferStart (stageIndex counter))) false ∧
      input.values=values ∧ input.query=state.query+8:=by
  classical
  have each : ∀ i : Fin 8,∃ access : MemoryAccess SymbolicByte,
      MachineState.wgmmaSharedRead (memory p initial) ((geometry p).threadId thread) O (state.query+i.val) .f16
        (tileDescriptor (aBufferStart (stageIndex counter))) false
        (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) i).row.val
        (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) i).column.val=.ok (access,values i):=by
    intro i
    exact a_wgmma_shared_read_exists p initial thread O (state.query+i.val) counter
      (wgmmaThreadLane ((geometry p).threadId thread)) i (values i) (answers i)
  let accesses : Fin 8 → MemoryAccess SymbolicByte:=fun i=>Classical.choose (each i)
  have reads : ∀ i : Fin 8,
      MachineState.wgmmaSharedRead (memory p initial) ((geometry p).threadId thread) O (state.query+i.val) .f16
        (tileDescriptor (aBufferStart (stageIndex counter))) false
        (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) i).row.val
        (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) i).column.val=.ok (accesses i,values i):=
    fun i=>Classical.choose_spec (each i)
  have finite:=traverseFin_of_success 8 _ (fun i=>(accesses i,values i)) reads
  let input : MachineState.WgmmaAInputs:=
    ⟨.shared (tileDescriptor (aBufferStart (stageIndex counter))) false,values,
      (List.finRange 8).map (fun i=>MachineState.wgmmaReadEvent ((geometry p).threadId thread)
        state.instruction i.val (accesses i)),state.query+8⟩
  refine ⟨input,?_,rfl,rfl,rfl⟩
  simp [MachineState.readWgmmaA,multiplySpec,MachineState.operand,register,MachineState.bits,
    finite,input,bind,pure,Except.bind,Except.pure]

/-- Construct one actual decoded WGMMA issue and all its real input events.
The chosen results are Oracle data for a witness; the full global protocol
must subsequently verify them. This theorem supplies no numerical axiom. -/
theorem actual_wgmma_issue_exists
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (state : MachineState) (O : Oracle)
    (counter : BitVec 32) (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ)
    (accumulator result : Fin 4 → ℝ)
    (aRegister : state.registers 23=some (.bits 64 (tileDescriptor (aBufferStart (stageIndex counter))).raw))
    (bRegister : state.registers 24=some (.bits 64 (tileDescriptor (bBufferStart (stageIndex counter))).raw))
    (accumulatorRegisters : ∀ i : Fin 4,state.registers (30+i.val)=some (.real .f32 (accumulator i)))
    (aAnswers : ∀ i : Fin 8,O (state.query+i.val)=.scalar (.real .f16 (aValues i)))
    (bAnswers : ∀ i : Fin 1,O (state.query+8+i.val)=.scalar (.real .f16 (bValues i)))
    (resultAnswers : ∀ i : Fin 4,O (state.query+9+i.val)=.scalar (.real .f32 (result i))) :
    ∃ (next : MachineState) (data : MachineState.WgmmaData multiplySpec),
      state.evalWgmma (geometry p) thread (memory p initial) O multiplySpec=.ok next ∧
      data.Valid state next (geometry p) thread (memory p initial) O ∧ next.query=state.query+13 ∧
      data.a.values=aValues ∧ (fun i=>(data.b i).2)=bValues ∧
      data.accumulator=accumulator ∧ data.result=result ∧ data.accumulate=true:=by
  classical
  obtain ⟨aInput,aRead,aStorage,aValue,aQuery⟩:=actual_wgmma_a_inputs p initial thread state O counter aValues aRegister aAnswers
  have eachB : ∀ i : Fin 1,∃ access : MemoryAccess SymbolicByte,
      MachineState.wgmmaSharedRead (memory p initial) ((geometry p).threadId thread) O (state.query+8+i.val) .f16
        (tileDescriptor (bBufferStart (stageIndex counter))) false
        (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) i).column.val
        (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) i).row.val=.ok (access,bValues i):=by
    intro i
    exact b_wgmma_shared_read_exists p initial thread O (state.query+8+i.val) counter
      (wgmmaThreadLane ((geometry p).threadId thread)) i (bValues i) (bAnswers i)
  let bAccess : Fin 1 → MemoryAccess SymbolicByte:=fun i=>Classical.choose (eachB i)
  have bReads : ∀ i : Fin 1,
      MachineState.wgmmaSharedRead (memory p initial) ((geometry p).threadId thread) O (aInput.query+i.val) .f16
        (tileDescriptor (bBufferStart (stageIndex counter))) false
        (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) i).column.val
        (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) i).row.val=.ok (bAccess i,bValues i):=by
    intro i
    rw [aQuery]
    exact Classical.choose_spec (eachB i)
  have cEach : ∀ i : Fin 4,
      (do let value←state.operand (geometry p) thread (.register (multiplySpec.destination i))
          MachineState.real .f32 value)=.ok (accumulator i):=by
    intro i
    rw [multiply_destination i]
    simp [MachineState.operand,accumulatorRegisters i,MachineState.real,bind,pure,Except.bind,Except.pure]
  have cReads:=traverseFin_of_success 4 _ accumulator cEach
  have dReads : ∀ i : Fin 4,
      ((MachineState.readOracle O (aInput.query+1+i.val) >>= MachineState.real .f32).mapError
        (fun _=>MachineFault.oracleType))=.ok (result i):=by
    intro i
    have answer : O (aInput.query+1+i.val)=.scalar (.real .f32 (result i)):=by
      rw [aQuery]
      exact resultAnswers i
    simp [MachineState.readOracle,MachineState.real,answer,bind,pure,Except.bind,Except.pure,Except.mapError]
  let data : MachineState.WgmmaData multiplySpec:=
    ⟨true,aInput,.bits 64 (tileDescriptor (bBufferStart (stageIndex counter))).raw,
      (tileDescriptor (bBufferStart (stageIndex counter))).raw,
      fun i=>(bAccess i,bValues i),accumulator,result⟩
  let next:=data.next state (geometry p) thread
  have valid : data.Valid state next (geometry p) thread (memory p initial) O:=by
    refine ⟨rfl,by decide,rfl,aRead,?_,rfl,bReads,?_,dReads,rfl⟩
    · simp [MachineState.operand,multiplySpec,bRegister,data,pure,Except.pure]
    · exact cReads
  have evaluated:=MachineState.evalWgmma_of_data state next (geometry p) thread (memory p initial) O multiplySpec data valid
  refine ⟨next,data,evaluated,valid,?_,aValue,rfl,rfl,rfl,rfl⟩
  change aInput.query+1+4=state.query+13
  rw [aQuery]

#print axioms actual_wgmma_a_inputs
#print axioms actual_wgmma_issue_exists
end HopperMatmulParam.Witness
