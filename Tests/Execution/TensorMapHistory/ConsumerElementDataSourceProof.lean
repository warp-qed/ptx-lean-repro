import Tests.Execution.TensorMapHistory.AcceptedTensorInputValueProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem consumerData_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (success : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases success
  | ok result=>exact ⟨result,rfl,success⟩

/-- Actual four data effects of this literal two-element TMA,with arbitrary
successful source payloads. No input/output word is selected here. -/
def consumerAccessEffects (read0 write0 read1 write1 : MemoryAccess SymbolicByte) : List (Event SymbolicByte) :=
  [⟨.asynchronous (thread 1) 6 0 1,.memory ⟨.gpuThread (thread 1),.load,⟨.weak,none,.async⟩,some read0,none⟩⟩,
   ⟨.asynchronous (thread 1) 6 0 2,.memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some write0⟩⟩,
   ⟨.asynchronous (thread 1) 6 0 3,.memory ⟨.gpuThread (thread 1),.load,⟨.weak,none,.async⟩,some read1,none⟩⟩,
   ⟨.asynchronous (thread 1) 6 0 4,.memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some write1⟩⟩]

/-- Invert the actual generic evaluator on the now-proved newMap. Both
ordinary byte reads and both constructor calls remain explicit;their values
are arbitrary and will be constrained by the same graph's memory laws. -/
theorem consumer_new_map_data_source (oracle : Oracle) (query : Nat)
    (effects : List (Event SymbolicByte))
    (success : consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1) oracle tmaSpec newMap 0 0 0 1=.ok (query,effects)) :
    ∃ payload0 payload1 read0 write0 read1 write1,
      payload0.size=8 ∧ payload1.size=8 ∧
      readMemoryBytes (memory 1) (thread 1) oracle 1 .global 1024 8 (by decide)=.ok (payload0,2) ∧
      readMemoryBytes (memory 1) (thread 1) oracle 2 .global 1032 8 (by decide)=.ok (payload1,3) ∧
      makeMemoryAccess (memory 1) (thread 1) .global 1024 payload0=.ok read0 ∧
      makeMemoryAccess (memory 1) (thread 1) .sharedCTA 0 payload0=.ok write0 ∧
      makeMemoryAccess (memory 1) (thread 1) .global 1032 payload1=.ok read1 ∧
      makeMemoryAccess (memory 1) (thread 1) .sharedCTA 8 payload1=.ok write1 ∧
      effects=consumerAccessEffects read0 write0 read1 write1 ∧ query=3 := by
  rw [tma2DElements_decomposition] at success
  obtain ⟨last,folded,finished⟩:=consumerData_bind_success _ _ _ success
  rw [show List.range newMap.elements=[0,1] from rfl,List.foldlM_cons] at folded
  obtain ⟨middle,firstStep,rest⟩:=consumerData_bind_success _ _ _ folded
  rw [List.foldlM_cons] at rest
  obtain ⟨lastStep,secondStep,remaining⟩:=consumerData_bind_success _ _ _ rest
  have same : lastStep=last := by
    simpa only [List.foldlM_nil,pure,Except.pure,Except.ok.injEq] using remaining
  subst lastStep
  obtain ⟨payload0,read0,write0,bytes0,madeRead0,madeWrite0,firstQuery,firstEvents⟩:=
    tmaElementStep_inbounds_provenance consumerArrived (geometry 1) (coord 1) (memory 1) oracle tmaSpec newMap
      0 0 0 1 middle.1 0 1024 [] middle.2 (by decide) firstStep
  obtain ⟨payload1,read1,write1,bytes1,madeRead1,madeWrite1,lastQuery,lastEvents⟩:=
    tmaElementStep_inbounds_provenance consumerArrived (geometry 1) (coord 1) (memory 1) oracle tmaSpec newMap
      0 0 0 middle.1 last.1 1 1032 middle.2 last.2 (by decide) secondStep
  have firstIndex : middle.1=2:=firstQuery
  have lastIndex : last.1=3 := by
    change last.1=middle.1+1 at lastQuery
    omega
  have size0:=readMemoryBytes_size (memory 1) (thread 1) oracle 1 .global 1024 8 (by decide) payload0 middle.1 bytes0
  have size1:=readMemoryBytes_size (memory 1) (thread 1) oracle middle.1 .global 1032 8 (by decide) payload1 last.1 bytes1
  rw [firstIndex] at bytes0 bytes1
  rw [lastIndex] at bytes1
  have result : (last.1,last.2.reverse.flatten)=(query,effects):=Except.ok.inj finished
  have querySame:=congrArg Prod.fst result
  have eventsSame:=congrArg Prod.snd result
  rw [lastEvents,firstEvents] at eventsSame
  refine ⟨payload0,payload1,read0,write0,read1,write1,size0,size1,bytes0,bytes1,
    madeRead0,madeWrite0,madeRead1,madeWrite1,?_,by omega⟩
  exact eventsSame.symm

#print axioms consumer_new_map_data_source
end PTX.Model.Tests.TensorMapHistory
