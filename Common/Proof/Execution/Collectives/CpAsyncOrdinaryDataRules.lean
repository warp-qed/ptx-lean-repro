import Common.Proof.Execution.Collectives.CpAsyncDataRules
namespace PTX.Model.MachineState
/-- Specialize the shared fixed-input/ordinary reader only after proving the
actual source is ordinary memory. This recovers existing Oracle-based copy
proofs without imposing a new kernel Pre or weakening fixed-input reads. -/
theorem CpAsyncDataEvidence.positive_ordinary_source
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64) (count : Nat) (positive : 0<count)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) (query : Nat)
    (data : s.CpAsyncDataEvidence geometry thread environment oracle spec source destination count read write query)
    (ordinary : environment.addressing.entryParameterAddress (geometry.threadId thread) .global source=.ok none) :
    ∃ (payload : EncodedScalar) (access : MemoryAccess SymbolicByte),
      payload.size=count ∧ oracle s.query=.bytes payload.size payload.bytes ∧
      readOracleBytes oracle s.query count positive=.ok payload ∧
      makeMemoryAccess environment (geometry.threadId thread) .global source payload spec.size.bytes=.ok access ∧
      read=some access ∧ query=s.query+1 ∧
      makeMemoryAccess environment (geometry.threadId thread) .sharedCTA destination
        ⟨spec.size.bytes,spec.size.positive,paddedBytes payload.bytes spec.size.bytes⟩ spec.size.bytes=.ok write:=by
  obtain ⟨payload,access,size,input,made,readEq,_,written⟩:=
    CpAsyncDataEvidence.positive_source s geometry thread environment oracle spec
      source destination count positive read write query data
  rw [readMemoryBytes_ordinary environment (geometry.threadId thread) oracle s.query .global
    source count positive ordinary] at input
  have legacy : readOracleBytes oracle s.query count positive=.ok payload ∧ query=s.query+1:=by
    cases bytes : readOracleBytes oracle s.query count positive with
    | error reason=>simp [bytes,Except.map] at input
    | ok actual=>
      have same : actual=payload ∧ s.query+1=query:=by simpa [bytes,Except.map] using input
      exact ⟨congrArg Except.ok same.1,same.2.symm⟩
  have sound:=readOracleBytes_sound oracle s.query count positive payload legacy.1
  exact ⟨payload,access,size,sound.2,legacy.1,made,readEq,legacy.2,written⟩
#print axioms CpAsyncDataEvidence.positive_ordinary_source
end PTX.Model.MachineState
