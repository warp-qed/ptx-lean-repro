import Frontend.NativeExecutionFrameRules
import Common.Proof.Execution.Collectives.CpAsyncDataRules

namespace PTX.Model.Source

/-- Successful original copies keep their ENTIRE MachineState under a
compatible allocation extension,including events,query cursor,and backing.
Needed by Ampere's full native allocation migration. This is one-way:
new allocations may make formerly invalid addresses accessible. -/
theorem NativeMemoryExtends.evalCpAsync {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (state next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (oracle : Oracle)
    (spec : CpAsyncInstruction)
    (success : state.evalCpAsync geometry thread before oracle spec=.ok next) :
    state.evalCpAsync geometry thread after oracle spec=.ok next := by
  have cache : (spec.cache == .global && spec.size != .b16)=false := by
    cases flag : (spec.cache == .global && spec.size != .b16) with
    | false => rfl
    | true =>
      have failure : state.evalCpAsync geometry thread before oracle spec=
          .error (.memory "cp.async.cg requires copy size 16") := by
        simp only [MachineState.evalCpAsync,flag]
        rfl
      rw [failure] at success
      cases success
  obtain ⟨source,destination,count,read,write,query,sourcePointer,destinationPointer,
    sourceCount,bounded,data,_⟩ :=
    MachineState.evalCpAsync_inputs_and_data_provenance state next geometry thread before oracle spec success
  rcases data with ⟨zero,_,_,made⟩ | ⟨positive,payload,access,inputRead,sourceMade,_,_,made⟩
  · have zeroCount : state.cpAsyncSourceCount geometry thread spec=.ok 0 := by
      simpa only [zero] using sourceCount
    have old := MachineState.evalCpAsync_zero_source state geometry thread before oracle spec
      source destination write cache sourcePointer destinationPointer zeroCount made
    have new := MachineState.evalCpAsync_zero_source state geometry thread after oracle spec
      source destination write cache sourcePointer destinationPointer zeroCount
      (extension.memoryAccess (geometry.threadId thread) .sharedCTA destination _ spec.size.bytes write made)
    exact (new.trans old.symm).trans success
  · have old := MachineState.evalCpAsync_nonempty_input state geometry thread before oracle spec
      source destination count positive payload access write query cache sourcePointer destinationPointer
      sourceCount bounded inputRead sourceMade made
    have newRead : MachineState.readMemoryBytes after (geometry.threadId thread) oracle state.query
        .global source count positive=.ok (payload,query) := by
      rw [extension.readMemoryBytes]
      exact inputRead
    have new := MachineState.evalCpAsync_nonempty_input state geometry thread after oracle spec
      source destination count positive payload access write query cache sourcePointer destinationPointer
      sourceCount bounded newRead
      (extension.memoryAccess (geometry.threadId thread) .global source payload spec.size.bytes access sourceMade)
      (extension.memoryAccess (geometry.threadId thread) .sharedCTA destination _ spec.size.bytes write made)
    exact (new.trans old.symm).trans success

#print axioms NativeMemoryExtends.evalCpAsync
end PTX.Model.Source
