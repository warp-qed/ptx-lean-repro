import Common.Proof.Execution.Collectives.CpAsyncDataRules
import Common.PTX.MemoryModel.Relations.WgmmaOrdering

namespace PTX.Model.ExecutionGraph

/-- A full wait publishes the actual destination bytes emitted by an actual
successful copy. Membership is the existing computed requiredGroup relation;
the post-wait access and proxy are facts about the same graph, not a desired
read value or a callback supplying synchronization. -/
theorem evalCpAsync_full_wait_cause_in_context (g : ExecutionGraph SymbolicByte)
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : CpAsyncInstruction)
    (before after : List (Event SymbolicByte))
    (heval : s.evalCpAsync geometry thread environment oracle spec=.ok next)
    (hevents : g.events=before++next.events++after)
    (wait : Nat) (point : ProgramPoint) (pending : Nat)
    (hwait : g.asyncWait? wait=some (point,⟨.copy,pending,.full⟩))
    (hrequired : g.requiredGroup (before.length+s.events.length) wait)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (readId : Nat)
    (hafter : g.po wait readId) (hproxy : g.memoryProxy readId .generic) :
    ∃ source destination count read write query,
      s.CpAsyncDataEvidence geometry thread environment oracle spec source destination count read write query ∧
      s.memoryPointer geometry thread spec.source=.ok source ∧
      s.memoryPointer geometry thread spec.destination=.ok destination ∧
      s.cpAsyncSourceCount geometry thread spec=.ok count ∧
      next.events=s.events++cpAsyncEvents (geometry.threadId thread) s.instruction read write ∧
      next.query=query ∧
      (∀ (i : Fin write.footprint.size) (byte : PhysicalByte),
        g.layoutAt (before.length+s.events.length+1+read.toList.length) (write.footprint.byteAt i)=some byte →
        g.accessesAddress readId (write.footprint.byteAt i) byte →
        g.wgmmaAwareCause barriers matching byte
          (before.length+s.events.length+1+read.toList.length) readId) := by
  obtain ⟨source,destination,count,read,write,query,hsource,hdestination,hcount,_,hdata,he,hquery,_⟩ :=
    MachineState.evalCpAsync_inputs_and_data_provenance s next geometry thread environment oracle spec heval
  have hc : g.events=(before++s.events)++cpAsyncEvents (geometry.threadId thread) s.instruction read write++after := by
    simpa only [he,List.append_assoc] using hevents
  have hw := (cpAsyncEvents_write_in_context g (geometry.threadId thread) s.instruction read write
    (before++s.events) after hc).2
  have hcompletion := cpAsyncEvents_full_wait_in_context g (geometry.threadId thread) s.instruction read write
    (before++s.events) after hc wait point pending hwait (by simpa only [List.length_append] using hrequired)
  simp only [List.length_append] at hw hcompletion
  refine ⟨source,destination,count,read,write,query,hdata,hsource,hdestination,hcount,he,hquery,?_⟩
  intro i byte hlayout hread
  have hwrite : g.accessesAddress
      (before.length+s.events.length+1+read.toList.length) (write.footprint.byteAt i) byte :=
    ⟨hlayout,_,write,hw,Or.inr rfl,write.footprint.at_mem i⟩
  have hwriteProxy : g.memoryProxy (before.length+s.events.length+1+read.toList.length) .generic :=
    ⟨_,hw,rfl⟩
  have hcopy := g.copy_cause_after_group_wait barriers byte
    (before.length+s.events.length+1+read.toList.length) wait readId (write.footprint.byteAt i)
    hwrite hread hwriteProxy hproxy hcompletion hafter
  exact g.copy_aware_cause_subset_wgmma_cause barriers matching byte
    (g.copy_cause_subset_copy_aware_cause barriers matching byte hcopy)

#print axioms evalCpAsync_full_wait_cause_in_context
end PTX.Model.ExecutionGraph
