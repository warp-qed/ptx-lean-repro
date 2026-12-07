import Common.PTX.Consistency
namespace PTX.Model
def legacyOpcodeReason (length : Nat) : Opcode → Option String
  | .registerMemory _ | .vectorLoad _ | .vectorStore _ => some "ordinary vectors were outside this historical capability boundary"
  | .realConversion _ => some "scalar float conversion was outside this historical capability boundary"
  | .addressConversion _ => some "general cvta is outside this historical capability boundary"
  | .cvtaParam _ => some "cvta.param is not part of this historical admission boundary"
  | .scalar opcode => foundationScalarReason length opcode
  | .load spec =>
      if foundationOrdinaryForm true spec.type spec.space spec.attributes
      then none else some "ordinary load form is outside foundational admission"
  | .store spec =>
      if foundationOrdinaryForm false spec.type spec.space spec.attributes &&
          (match spec.value with | .register _ => true | _ => false)
      then none else some "ordinary store requires a supported form and register source"
  | .atomic spec =>
      if foundationAtomicForm spec then none else some "scalar atomic form is outside foundational admission"
  | .shuffle spec =>
      if spec.predicateDst.all (fun dst=>dst != spec.dst) then none
      else some "shuffle output and predicate destinations must differ"
  | .mbarrier spec =>
      if decide spec.formValid then none else some "unsupported explicit mbarrier instruction form"
  | .cpAsync spec =>
      if foundationOrdinaryCopyForm spec then none
      else some "unsupported ordinary cp.async cache/size combination"
  | .copyWaitAll => none
  | .bulkCopy .. | .copyMBarrier .. =>
      some "bulk/copy-mbarrier protocol admission has not been connected"
  | .tma2D spec =>
      if foundationTma2DForm spec then none else some "unsupported incoming tiled 2D TMA state space"
  | .wgmma spec =>
      if foundationWgmmaForm spec then none else some "unsupported dense half-to-f32 WGMMA form"
  | .wgmmaFence => none
  | .mma16816 spec =>
      if foundationMmaForm spec then none else some "unsupported synchronous m16n8k16 form"
  | .ldMatrix spec =>
      if foundationLdMatrixForm spec then none else some "unsupported m8n8.b16 ldmatrix form"
  | .asyncCommit .wgmma | .asyncCommit .copy => none
  | .asyncCommit _ => some "bulk async group admission has not been connected"
  | .asyncWait wait =>
      if foundationWgmmaWaitForm wait || foundationOrdinaryCopyWaitForm wait then none
      else some "unsupported async-wait family, completion mode or pending count"
  | .fence semantics _ =>
      if semantics==.acqRel || semantics==.sc then none
      else some "restricted or single-direction fence admission has not been connected"
  | .proxyFence (.async _) | .aliasFence => none
  | .proxyFence _ => some "directional proxy fence admission has not been connected"
  | .barrier spec =>
      if foundationFullCTABarrierForm spec then none
      else some "only supported full-CTA sync barrier forms are admitted"


/-- Every formerly admitted source instruction remains admitted. The only
capability changes are explicit bulk/copy-mbarrier/group and represented tensor-map fence forms. -/
theorem legacy_supported_still_supported (length : Nat) (opcode : Opcode)
    (old : legacyOpcodeReason length opcode=none) :
    foundationOpcodeReason length opcode=none := by
  cases opcode with
  | registerMemory spec=>simp_all [legacyOpcodeReason]
  | vectorLoad spec | vectorStore spec=>simp_all [legacyOpcodeReason]
  | realConversion spec=>simp [legacyOpcodeReason] at old
  | addressConversion spec=>simp [legacyOpcodeReason] at old
  | cvtaParam spec=>simp [legacyOpcodeReason] at old
  | bulkCopy spec=>simp [legacyOpcodeReason] at old
  | copyMBarrier spec=>simp [legacyOpcodeReason] at old
  | asyncCommit family=>
    cases family <;> simp [legacyOpcodeReason,foundationOpcodeReason] at *
  | asyncWait wait=>
    by_cases admitted : foundationWgmmaWaitForm wait || foundationOrdinaryCopyWaitForm wait
    · simp only [foundationOpcodeReason,admitted,Bool.true_or,reduceIte]
    · simp [legacyOpcodeReason,admitted] at old
  | proxyFence spec=>cases spec <;> simp_all [legacyOpcodeReason,foundationOpcodeReason]
  | _=>exact old

theorem legacy_program_still_admitted (program : List Instruction)
    (old : ∀ instruction∈program,legacyOpcodeReason program.length instruction.opcode=none) :
    checkFoundationProgram program=.ok () :=
  (checkFoundationProgram_ok_iff program).mpr (fun instruction member=>
    legacy_supported_still_supported program.length instruction.opcode (old instruction member))

/-- Preserve the old component certificate and all launch obligations; no
new Observer, relations or completion witness is chosen by this bridge. -/
theorem legacy_component_certificate_preserved {kernel : KernelLaunch}
    (e : ObservedExecution kernel)
    (geometry : kernel.geometry.structuralValidity)
    (windows : kernel.memory.addressing.compatibleWindows)
    (old : ∀ instruction∈kernel.program,legacyOpcodeReason kernel.program.length instruction.opcode=none)
    (components : ComponentConsistent e) : Consistent e :=
  components.to_consistent ⟨geometry,legacy_program_still_admitted kernel.program old,windows⟩

#print axioms legacy_supported_still_supported
#print axioms legacy_program_still_admitted
#print axioms legacy_component_certificate_preserved
/-- Historical protocol-extension boundary before directional tensor-map
fences were connected. Shared scalar and ordinary-memory form validators
follow the current profile; this is not a frozen copy of every old gate. -/
def bulkIntegratedOpcodeReason (length : Nat) : Opcode → Option String
  | .registerMemory _ | .vectorLoad _ | .vectorStore _ => some "ordinary vectors were outside this historical capability boundary"
  | .realConversion _ => some "scalar float conversion was outside this historical capability boundary"
  | .addressConversion _ => some "general cvta is outside this historical capability boundary"
  | .cvtaParam _ => some "cvta.param is not part of this historical admission boundary"
  | .scalar opcode => foundationScalarReason length opcode
  | .load spec =>
      if foundationOrdinaryForm true spec.type spec.space spec.attributes
      then none else some "ordinary load form is outside foundational admission"
  | .store spec =>
      if foundationOrdinaryForm false spec.type spec.space spec.attributes &&
          (match spec.value with | .register _ => true | _ => false)
      then none else some "ordinary store requires a supported form and register source"
  | .atomic spec =>
      if foundationAtomicForm spec then none else some "scalar atomic form is outside foundational admission"
  | .shuffle spec =>
      if spec.predicateDst.all (fun dst=>dst != spec.dst) then none
      else some "shuffle output and predicate destinations must differ"
  | .mbarrier spec =>
      if decide spec.formValid then none else some "unsupported explicit mbarrier instruction form"
  | .cpAsync spec =>
      if foundationOrdinaryCopyForm spec then none
      else some "unsupported ordinary cp.async cache/size combination"
  | .copyWaitAll => none
  | .bulkCopy spec =>
      if foundationBulkCopyForm spec then none else some "unsupported bulk-copy route, completion or scope form"
  | .copyMBarrier spec =>
      if foundationCopyMBarrierForm spec then none else some "unsupported copy-mbarrier state space"
  | .tma2D spec =>
      if foundationTma2DForm spec then none else some "unsupported incoming tiled 2D TMA state space"
  | .wgmma spec =>
      if foundationWgmmaForm spec then none else some "unsupported dense half-to-f32 WGMMA form"
  | .wgmmaFence => none
  | .mma16816 spec =>
      if foundationMmaForm spec then none else some "unsupported synchronous m16n8k16 form"
  | .ldMatrix spec =>
      if foundationLdMatrixForm spec then none else some "unsupported m8n8.b16 ldmatrix form"
  | .asyncCommit _ => none
  | .asyncWait wait =>
      if foundationWgmmaWaitForm wait || foundationOrdinaryCopyWaitForm wait || foundationBulkWaitForm wait then none
      else some "unsupported async-wait family, completion mode or pending count"
  | .fence semantics _ =>
      if semantics==.acqRel || semantics==.sc then none
      else some "restricted or single-direction fence admission has not been connected"
  | .proxyFence (.async _) | .aliasFence => none
  | .proxyFence _ => some "directional proxy fence admission has not been connected"
  | .barrier spec =>
      if foundationFullCTABarrierForm spec then none
      else some "only supported full-CTA sync barrier forms are admitted"


theorem bulk_integrated_supported_still_supported (length : Nat) (opcode : Opcode)
    (old : bulkIntegratedOpcodeReason length opcode=none) :
    foundationOpcodeReason length opcode=none := by
  cases opcode with
  | registerMemory spec=>simp_all [bulkIntegratedOpcodeReason]
  | vectorLoad spec | vectorStore spec=>simp_all [bulkIntegratedOpcodeReason]
  | realConversion spec=>simp [bulkIntegratedOpcodeReason] at old
  | addressConversion spec=>simp [bulkIntegratedOpcodeReason] at old
  | cvtaParam spec=>simp [bulkIntegratedOpcodeReason] at old
  | proxyFence spec=>cases spec <;> simp_all [bulkIntegratedOpcodeReason,foundationOpcodeReason]
  | _=>exact old

theorem bulk_integrated_program_still_admitted (program : List Instruction)
    (old : ∀ instruction∈program,bulkIntegratedOpcodeReason program.length instruction.opcode=none) :
    checkFoundationProgram program=.ok () :=
  (checkFoundationProgram_ok_iff program).mpr (fun instruction member=>
    bulk_integrated_supported_still_supported program.length instruction.opcode (old instruction member))

/-- Reuse the SAME component graph, relations and construct matching from the
published bulk-integrated boundary. No value or observation witness is added. -/
theorem bulk_integrated_component_certificate_preserved {kernel : KernelLaunch}
    (e : ObservedExecution kernel)
    (geometry : kernel.geometry.structuralValidity)
    (windows : kernel.memory.addressing.compatibleWindows)
    (old : ∀ instruction∈kernel.program,
      bulkIntegratedOpcodeReason kernel.program.length instruction.opcode=none)
    (components : ComponentConsistent e) : Consistent e :=
  components.to_consistent ⟨geometry,bulk_integrated_program_still_admitted kernel.program old,windows⟩

#print axioms bulk_integrated_supported_still_supported
#print axioms bulk_integrated_program_still_admitted
#print axioms bulk_integrated_component_certificate_preserved

end PTX.Model
