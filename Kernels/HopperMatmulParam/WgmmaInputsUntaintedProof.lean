import Kernels.HopperMatmulParam.WgmmaReadWrittenByteProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- All actual inputs of every real WGMMA group are untainted under the
original numerical Pre and the same full candidate. Both taint alternatives
are discharged by source-derived ordering; no data guard is assumed. -/
theorem graph_wgmma_group_inputs_untainted
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (group : WgmmaGroup n)
    (matched : (w.graph e).validWgmmaGroup w.wgmma operation point record group) :
    (w.graph e).wgmmaGroupInputsUntainted (w.cause e) group := by
  obtain ⟨producerSnapshot,_⟩:=complete_raw_execution p initial profile a b pre (coord p 0)
    (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)) (complete (coord p 0))
  obtain ⟨copies⟩:=graph_source_copy_inventory p profile initial a b pre e w constraints complete producerSnapshot
  intro lane read byte readOf readByte
  have found:=(matched lane).1
  obtain ⟨thread,emitter,inSource⟩:=graph_wgmma_point_in_source_thread p profile initial a b pre e w
    complete (group.id lane) (group.point lane) n (group.record lane) found
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  obtain ⟨source⟩:=graph_source_thread_inventory p profile initial a b pre e w admitted complete thread snapshot
  obtain ⟨counter,clock,member,counterBound,pointEq,clockEq⟩:=source_thread_issue_iteration
    p profile initial a b pre e w complete thread source (group.id lane) (group.point lane) n
      (group.record lane) found emitter
  have eventHere:=(w.graph e).event_of_wgmma_issue (group.id lane) (group.point lane) n (group.record lane) found
  have programPoint:=(w.graph e).program_point_of_event (group.id lane) _ (group.point lane) eventHere rfl
  rw [pointEq] at programPoint
  have operationPoint : (w.graph e).programPoint (group.id lane)=some
      ⟨(geometry p).threadId thread,clock-3,0,0⟩ := programPoint
  obtain ⟨readValue,reading⟩:=readByte
  rintro (⟨write,writeValue,writing,race,uniform⟩ | ⟨first,last,firstValue,lastValue,firstWrite,lastWrite,race,uniform⟩)
  · have allocation:=graph_wgmma_read_written_byte_is_shared p profile initial a b pre e w admitted
      complete (group.id lane) (group.point lane) n (group.record lane) found read readOf
        byte readValue reading write writeValue writing
    obtain ⟨memoryOp,memoryHere,access,selected,physical⟩:=reading
    change (w.graph e).memory? read=some memoryOp at memoryHere
    exact graph_shared_wgmma_read_write_not_racing p profile initial a b pre e w constraints
      admitted complete producerSnapshot copies thread snapshot source counter clock member
        (group.id lane) operationPoint read readOf memoryOp access memoryHere selected write byte
          readValue writeValue physical writing allocation race
  · have allocation:=graph_wgmma_read_written_byte_is_shared p profile initial a b pre e w admitted
      complete (group.id lane) (group.point lane) n (group.record lane) found read readOf
        byte readValue reading first firstValue firstWrite
    exact graph_shared_write_pair_not_racing p profile initial a b pre e w constraints admitted
      complete producerSnapshot copies first last byte firstValue lastValue firstWrite lastWrite allocation race

#print axioms graph_wgmma_group_inputs_untainted
end HopperMatmulParam
