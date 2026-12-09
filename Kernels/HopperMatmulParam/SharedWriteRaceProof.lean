import Kernels.HopperMatmulParam.SharedWriteComparableProof
import Common.Proof.Relations.WriteonlyRaceRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem graph_write_shared_space_of_byte
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (id : Nat)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (written : operation.write=some access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value)
    (allocation : byte.allocation=6) : ∃ owner,access.footprint.space=.shared owner := by
  rcases graph_operation_regime p profile initial a b pre e complete w id operation found with
    ⟨well,regime⟩ | ⟨site,inDomain,rfl,here⟩
  · rcases regime with prefixAccess | ⟨readonly,store,write,space,size,aligned⟩
    · rcases prefixAccess access (Or.inr written) with ⟨owner,shape⟩ | input
      · exact owner
      · exact False.elim ((input byte value physical).2 allocation)
    · have equal:=Option.some.inj (written.symm.trans write)
      subst store
      obtain ⟨address,readValue,layout⟩:=physical
      have contains : access.footprint.contains address := by
        by_contra missing
        simp [MemoryAccess.atAddress,missing] at readValue
      have global : address.space=.global p.launch.device:=contains.1.trans space
      exact False.elim (global_layout_not_shared p initial address p.launch.device global byte layout allocation)
  · cases written

/-- Reject the write/write branch of shared-byte taint on every actual
candidate. Every byte chosen by a hypothetical race is covered. -/
theorem graph_shared_write_pair_not_racing
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (first last : Nat) (target : PhysicalByte) (firstValue lastValue : SymbolicByte)
    (firstWrite : (w.graph e).toByteGraph.writes first target firstValue)
    (lastWrite : (w.graph e).toByteGraph.writes last target lastValue)
    (allocation : target.allocation=6) :
    ¬(w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) first last := by
  obtain ⟨firstOp,firstFound,firstAccess,firstWritten,firstPhysical⟩:=firstWrite
  obtain ⟨lastOp,lastFound,lastAccess,lastWritten,lastPhysical⟩:=lastWrite
  obtain ⟨firstOwner,firstSpace⟩:=graph_write_shared_space_of_byte p profile initial a b pre
    e w complete first firstOp firstAccess firstFound firstWritten target firstValue firstPhysical allocation
  obtain ⟨lastOwner,lastSpace⟩:=graph_write_shared_space_of_byte p profile initial a b pre
    e w complete last lastOp lastAccess lastFound lastWritten target lastValue lastPhysical allocation
  have firstShared : SharedWriteSpace firstAccess.footprint.space := by rw [firstSpace];trivial
  have lastShared : SharedWriteSpace lastAccess.footprint.space := by rw [lastSpace];trivial
  obtain ⟨firstSite,firstIssue,firstElement,firstPayload,firstMember,firstIssueHere,firstEffect,
    firstInside,firstTwo,firstSize,firstMade,firstHere⟩:=graph_shared_write_actual_constructor
      p profile initial a b pre e w constraints admitted complete snapshot inventory first
        firstOp firstAccess firstFound firstWritten firstShared target firstValue firstPhysical allocation
  obtain ⟨lastSite,lastIssue,lastElement,lastPayload,lastMember,lastIssueHere,lastEffect,
    lastInside,lastTwo,lastSize,lastMade,lastHere⟩:=graph_shared_write_actual_constructor
      p profile initial a b pre e w constraints admitted complete snapshot inventory last
        lastOp lastAccess lastFound lastWritten lastShared target lastValue lastPhysical allocation
  have firstMemory : (w.graph e).memory? first=some
      ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some firstAccess⟩ := by
    simp [ExecutionGraph.memory?,firstHere,Event.memory?]
  have lastMemory : (w.graph e).memory? last=some
      ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some lastAccess⟩ := by
    simp [ExecutionGraph.memory?,lastHere,Event.memory?]
  have firstEq:=Option.some.inj (firstFound.symm.trans firstMemory)
  have lastEq:=Option.some.inj (lastFound.symm.trans lastMemory)
  apply ByteGraph.writeonly_no_race_of_comparable (w.graph e).toByteGraph
    (w.graph e).po (w.cause e) first last firstOp lastOp firstFound lastFound
      (by rw [firstEq]) (by rw [lastEq])
  intro byte firstValue lastValue firstWrite lastWrite
  obtain ⟨fo,ff,fa,fw,fp⟩:=firstWrite
  obtain ⟨lo,lf,la,lw,lp⟩:=lastWrite
  have foEq:=Option.some.inj (ff.symm.trans firstFound)
  have loEq:=Option.some.inj (lf.symm.trans lastFound)
  subst fo
  subst lo
  have faEq:=Option.some.inj (fw.symm.trans firstWritten)
  have laEq:=Option.some.inj (lw.symm.trans lastWritten)
  subst fa
  subst la
  have byteAllocation:=shared_write_allocation p initial firstAccess firstOwner firstSpace byte firstValue fp
  exact graph_shared_writes_comparable p profile initial a b pre e w constraints admitted complete
    snapshot inventory first last firstOp lastOp firstAccess lastAccess firstFound lastFound
      firstWritten lastWritten firstShared lastShared byte firstValue lastValue fp lp byteAllocation

#print axioms graph_write_shared_space_of_byte
#print axioms graph_shared_write_pair_not_racing
end HopperMatmulParam
