import Common.PTX.MemoryModel.Protocols.TmaCompletion
import Common.Proof.Execution.Collectives.TmaExecutionRules
namespace PTX.Model.ExecutionGraph
/-- The actual TMA event builder supplies both identities and the descriptor
read required by the completion relation. Layout/rf/co are left arbitrary:
this proves provenance, not consistency or completion of the candidate. -/
theorem tma2DEvents_descriptor_pair_in_context
    (g : ExecutionGraph SymbolicByte) (issuer : ThreadId) (instruction : Nat)
    (before after : List (Event SymbolicByte))
    (barrier : ByteAddress) (map : TensorMap2D)
    (access : MemoryAccess SymbolicByte) (effects : List (Event SymbolicByte))
    (hevents : g.events = before ++ tma2DEvents issuer instruction barrier map
      ⟨.asynchronous issuer instruction 1 0,
        .memory ⟨.gpuThread issuer,.load,⟨.weak,none,.tensormap⟩,some access,none⟩⟩ effects ++ after) :
    g.tmaDescriptorReadOf before.length (before.length+2) := by
  let p : ProgramPoint := ⟨issuer,instruction,0,0⟩
  let d : AsyncIssueRecord := ⟨⟨issuer,instruction,0⟩,.mbarrier barrier map.transferBytes⟩
  let q : ProgramPoint := ⟨issuer,instruction,1,0⟩
  let t : AsyncIssueRecord := ⟨⟨issuer,instruction,1⟩,.group .bulkCopy⟩
  let m : MemoryOperation SymbolicByte :=
    ⟨.gpuThread issuer,.load,⟨.weak,none,.tensormap⟩,some access,none⟩
  have hi : g.asyncIssue? before.length = some (p,d) := by
    simp [asyncIssue?,event?,hevents,tma2DEvents,p,d,List.append_assoc]
  have ht : g.asyncIssue? (before.length+1) = some (q,t) := by
    simp [asyncIssue?,event?,hevents,tma2DEvents,q,t,List.append_assoc]
  have hr : g.event? (before.length+2) = some ⟨.asynchronous issuer instruction 1 0,.memory m⟩ := by
    simp [event?,hevents,tma2DEvents,m,List.append_assoc]
  refine ⟨p,d,barrier,map.transferBytes,before.length+1,q,t,m,hi,rfl,rfl,ht,rfl,rfl,?_,?_,
    rfl,rfl,rfl,rfl⟩
  · exact ⟨q,t,⟨.asynchronous issuer instruction 1 0,.memory m⟩,ht,hr,rfl⟩
  · simp [memory?,hr,Event.memory?]



/-- Bridge an actual successful TMA interpreter invocation into a surrounding
candidate graph. The surrounding inventory adds no program-order edges. -/
theorem evalTma2D_descriptor_pair_in_context
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (before after : List (Event SymbolicByte))
    (heval : s.evalTma2D geometry thread environment oracle spec = .ok next)
    (hevents : g.events = before ++ next.events ++ after) :
    ∃ map, (∃ descriptorAddress firstDataQuery,
      s.memoryPointer geometry thread spec.tensorMap=.ok descriptorAddress ∧
      MachineState.readTensorMapInput environment (geometry.threadId thread) oracle s.query .generic descriptorAddress=
        .ok (map,firstDataQuery)) ∧
      g.tmaDescriptorReadOf (before.length+s.events.length)
        (before.length+s.events.length+2) := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,hm,hd,_,he,_⟩ :=
    MachineState.evalTma2D_event_provenance s next geometry thread environment oracle spec heval
  obtain ⟨raw,access,_,_,hdescriptor⟩ :=
    MachineState.tensorMapRead_event_provenance s geometry thread environment spec map descriptor hd
  have hcontext : g.events = (before++s.events) ++
      tma2DEvents (geometry.threadId thread) s.instruction barrier map
        ⟨.asynchronous (geometry.threadId thread) s.instruction 1 0,
          .memory ⟨.gpuThread (geometry.threadId thread),.load,
            ⟨.weak,none,.tensormap⟩,some access,none⟩⟩ effects ++ after := by
    simpa only [he,hdescriptor,List.append_assoc] using hevents
  obtain ⟨descriptorAddress,pointer,input⟩:=hm
  refine ⟨map,⟨descriptorAddress,firstDataQuery,pointer,input⟩,?_⟩
  simpa only [List.length_append] using
    tma2DEvents_descriptor_pair_in_context g (geometry.threadId thread) s.instruction
      (before++s.events) after barrier map access effects hcontext

end PTX.Model.ExecutionGraph
