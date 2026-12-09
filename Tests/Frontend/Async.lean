import Frontend.Async
import Common.PTX.Semantics.AsyncCopy

namespace PTX.Model.Tests.AsyncSource
open Source

def env : OperandEnvironment :=
  ⟨[⟨"%r".toList,2,32⟩,⟨"%rd".toList,2,64⟩,⟨"%p".toList,2,1⟩],[]⟩
def dst : PTX.Syntax.Operand := .address [.register "%r0"]
def src : PTX.Syntax.Operand := .address [.register "%rd0"]
def bytes16 : PTX.Syntax.Operand := .literal "16"
def instruction : PTX.Syntax.Statement :=
  .instruction none "cp.async.cg.shared.global" [dst,src,bytes16]
def spec : CpAsyncInstruction :=
  ⟨.b16,.global,⟨.register 2,0⟩,⟨.register 0,0⟩,.full⟩

theorem source_to_common_copy :
    decodeAsyncInstruction env instruction = .ok ⟨none,.cpAsync spec⟩ := rfl

theorem source_shared_cta_spelling :
    decodeAsyncOpcode env "cp.async.cg.shared::cta.global" [dst,src,bytes16] =
      .ok (.cpAsync spec) := rfl

theorem source_ca_four_bytes :
    decodeAsyncOpcode env "cp.async.ca.shared.global" [dst,src,.literal "4"] =
      .ok (.cpAsync ⟨.b4,.all,⟨.register 2,0⟩,⟨.register 0,0⟩,.full⟩) := rfl

theorem source_zero_fill_extent :
    decodeAsyncOpcode env "cp.async.cg.shared.global" [dst,src,bytes16,.literal "0"] =
      .ok (.cpAsync {spec with extent := .bytes (.immediate (.bits 32 0))}) := rfl

theorem source_dynamic_extent :
    decodeAsyncOpcode env "cp.async.cg.shared.global" [dst,src,bytes16,.register "%r1"] =
      .ok (.cpAsync {spec with extent := .bytes (.register 1)}) := rfl

theorem source_ignore_predicate :
    decodeAsyncOpcode env "cp.async.cg.shared.global" [dst,src,bytes16,.register "%p0"] =
      .ok (.cpAsync {spec with extent := .ignore ⟨4,false⟩}) := rfl

theorem source_negated_ignore_predicate :
    decodeAsyncOpcode env "cp.async.cg.shared.global"
      [dst,src,bytes16,.negate (.register "%p0")] =
      .ok (.cpAsync {spec with extent := .ignore ⟨4,true⟩}) := rfl

theorem source_predication_retained :
    decodeAsyncInstruction env
      (.instruction (some ("%p1",true)) "cp.async.cg.shared.global" [dst,src,bytes16]) =
      .ok ⟨some ⟨5,true⟩,.cpAsync spec⟩ := rfl

theorem copy_and_bulk_commits_distinct :
    decodeAsyncOpcode env "cp.async.commit_group" [] = .ok (.asyncCommit .copy) ∧
    decodeAsyncOpcode env "cp.async.bulk.commit_group" [] = .ok (.asyncCommit .bulkCopy) :=
  ⟨rfl,rfl⟩

theorem bulk_read_wait_retained :
    decodeAsyncOpcode env "cp.async.bulk.wait_group.read" [.literal "2"] =
      .ok (.asyncWait ⟨.bulkCopy,2,.read⟩) := rfl

theorem copy_wait_retained :
    decodeAsyncOpcode env "cp.async.wait_group" [.literal "0"] =
      .ok (.asyncWait ⟨.copy,0,.full⟩) := rfl

theorem wait_all_retained :
    decodeAsyncOpcode env "cp.async.wait_all" [] = .ok .copyWaitAll := rfl

theorem copy_mbarrier_reservation_retained :
    decodeAsyncOpcode env "cp.async.mbarrier.arrive.shared.b64" [dst] =
      .ok (.copyMBarrier ⟨.sharedCTA,⟨.register 0,0⟩,false⟩) := rfl

theorem copy_mbarrier_noinc_retained :
    decodeAsyncOpcode env "cp.async.mbarrier.arrive.noinc.shared::cta.b64" [dst] =
      .ok (.copyMBarrier ⟨.sharedCTA,⟨.register 0,0⟩,true⟩) := rfl

theorem address_signed_offset_preserved :
    memoryOperand env (.address [.offset "-" (.register "%rd0") (.literal "16")]) =
      .ok ⟨.register 2,BitVec.ofInt 32 (-16)⟩ := rfl

theorem relocation_address_preserved :
    memoryOperand {env with symbols := [⟨"buffer",32,128⟩]} (.address [.symbol "buffer"]) =
      .ok ⟨.immediate (.bits 32 128),0⟩ := rfl

theorem cg_small_size_rejected :
    (decodeAsyncOpcode env "cp.async.cg.shared.global" [dst,src,.literal "4"]).toOption = none := rfl

theorem non_constant_copy_size_rejected :
    (decodeAsyncOpcode env "cp.async.ca.shared.global" [dst,src,.register "%r1"]).toOption = none := rfl

theorem oversized_source_extent_rejected :
    (decodeAsyncOpcode env "cp.async.cg.shared.global" [dst,src,bytes16,.literal "17"]).toOption = none := rfl

theorem wrong_extent_width_rejected :
    (decodeAsyncOpcode env "cp.async.cg.shared.global" [dst,src,bytes16,.register "%rd1"]).toOption = none := rfl

theorem unknown_register_rejected :
    (decodeAsyncOpcode env "cp.async.cg.shared.global"
      [dst,.address [.register "%rd9"],bytes16]).toOption = none := rfl

theorem unresolved_symbol_rejected :
    (memoryOperand env (.address [.symbol "buffer"])).toOption = none := rfl

theorem predicate_address_rejected :
    (memoryOperand env (.address [.register "%p0"])).toOption = none := rfl

theorem wide_offset_rejected :
    (memoryOperand env (.address [.offset "+" (.register "%rd0") (.literal "2147483648")])).toOption =
      none := rfl

theorem negative_group_count_rejected :
    (decodeAsyncOpcode env "cp.async.wait_group" [.literal "-1"]).toOption = none := rfl

theorem dynamic_group_count_rejected :
    (decodeAsyncOpcode env "cp.async.wait_group" [.register "%r0"]).toOption = none := rfl

theorem copy_read_completion_rejected :
    (decodeAsyncOpcode env "cp.async.wait_group.read" [.literal "0"]).toOption = none := rfl

theorem extra_commit_operand_rejected :
    (decodeAsyncOpcode env "cp.async.commit_group" [.literal "0"]).toOption = none := rfl

theorem unsupported_copy_modifier_rejected :
    (decodeAsyncOpcode env "cp.async.cg.shared.global.L2::128B" [dst,src,bytes16]).toOption =
      none := rfl

theorem malformed_brackets_rejected :
    (memoryOperand env (.address [.register "%r0",.register "%r1"])).toOption = none := rfl

theorem malformed_guard_rejected :
    (decodeAsyncInstruction env
      (.instruction (some ("%r1",false)) "cp.async.cg.shared.global" [dst,src,bytes16])).toOption =
      none := rfl

/-- The decoded source constructor uses the actual common data-event backend.
Only operand/address validation and the oracle's transferred bytes are supplied,
never an output heap, desired postcondition, or synthetic completion result. -/
theorem decoded_copy_actual_data_events (s : MachineState) (g : LaunchGeometry)
    (t : ThreadCoord g) (memory : MemoryEnvironment) (oracle : Oracle)
    (source destination : BitVec 64) (payload : EncodedScalar)
    (read write : MemoryAccess SymbolicByte)
    (hsource : s.memoryPointer g t spec.source = .ok source)
    (hdestination : s.memoryPointer g t spec.destination = .ok destination)
    (ordinary : memory.addressing.entryParameterAddress (g.threadId t) .global source=.ok none)
    (horacle : MachineState.readOracleBytes oracle s.query 16 (by decide) = .ok payload)
    (hread : MachineState.makeMemoryAccess memory (g.threadId t)
      .global source payload 16 = .ok read)
    (hwrite : MachineState.makeMemoryAccess memory (g.threadId t)
      .sharedCTA destination ⟨16,by decide,paddedBytes payload.bytes 16⟩ 16 = .ok write) :
    decodeAsyncInstruction env instruction = .ok ⟨none,.cpAsync spec⟩ ∧
    s.evalCpAsync g t memory oracle spec =
      .ok ({s with query := s.query+1,events := s.events ++
        cpAsyncEvents (g.threadId t) s.instruction (some read) write}.advance) := by
  refine ⟨source_to_common_copy,?_⟩
  exact MachineState.evalCpAsync_nonempty s g t memory oracle spec source destination
    16 (by decide) payload read write rfl hsource hdestination rfl (by decide)
    ordinary horacle hread hwrite

def plain : OperandEnvironment :=
  ⟨[⟨"dst".toList,0,32⟩,⟨"src".toList,0,64⟩,⟨"p".toList,0,1⟩],[]⟩

theorem unprefixed_register_address :
    memoryOperand plain (.address [.symbol "dst"]) = .ok ⟨.register 0,0⟩ := rfl

theorem unprefixed_register_extent :
    decodeCopyExtent plain .b16 [.symbol "dst"] = .ok (.bytes (.register 0)) := rfl

theorem unprefixed_predicate_extent :
    decodeCopyExtent plain .b16 [.symbol "p"] = .ok (.ignore ⟨2,false⟩) := rfl

theorem unprefixed_negated_predicate :
    predicateOperand plain (.negate (.symbol "p")) = .ok ⟨2,true⟩ := rfl

theorem relocation_value_must_fit_width :
    (memoryOperand {env with symbols := [⟨"buffer",32,4294967296⟩]}
      (.address [.symbol "buffer"])).toOption = none := rfl

end PTX.Model.Tests.AsyncSource
