import Kernels.AmpereTiledMatmul.NativeGlobalRaceUniformityFrameProof
import Kernels.AmpereTiledMatmul.NativeSharedRaceUniformityFrameProof
import Kernels.AmpereTiledMatmul.NoMixedProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The original Pre and SAME actual full-graph witness prove the original
whole-execution mixed-size applicability guard. No extra Pre condition,
constraint, expected Oracle or removed Observer is used. -/
theorem race_uniform_of_actual_write (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (write other : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph e).toByteGraph.writes write byte value)
    (race : (w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) write other) :
    (w.graph e).toByteGraph.uniformSize write other := by
  obtain ⟨operation,actual,access,selected,_⟩:=written
  rcases graph_memory_cases p profile initial larger e w write operation actual with
    ⟨event,member,here,memory⟩ | ⟨site,_,observer,_⟩
  · obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp member
    have oldMember : event∈(originalCandidate e.execution).threadEvents thread:=by
      rw [thread_events_eq p profile initial a b pre larger extension e complete w constraints thread]
      exact inThread
    have spaces:=run_write_spaces p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      event operation access oldMember memory selected
    rcases spaces with global | shared
    · exact global_write_race_uniform p profile initial a b pre larger extension e complete w constraints
        write other operation access actual selected global race
    · exact shared_write_race_uniform p profile initial a b pre larger extension e complete w constraints
        write other operation access ((geometry p).threadId thread).cta actual selected shared race
  · rw [observer] at selected;cases selected

/-- The original Pre and actual complete consistent execution entail the
global mixed-size-race guard on the same relation witness. No noMixed
premise, race-freedom Pre field or expected-value Oracle is added. -/
theorem original_pre_no_mixed (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) :
    (w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e) := by
  intro first second race
  have actualRace:=race
  obtain ⟨byte,conflict,_,_,_⟩:=race
  rcases conflict.2.2 with ⟨⟨value,written⟩,_⟩ | ⟨_,⟨value,written⟩⟩
  · exact race_uniform_of_actual_write p profile initial a b pre larger extension e complete w constraints
      first second byte value written actualRace
  · have reverseRace:=data_race_reversed (w.graph e) (w.cause e) first second actualRace
    have uniform:=race_uniform_of_actual_write p profile initial a b pre larger extension e complete w constraints
      second first byte value written reverseRace
    exact uniform_size_reversed (w.graph e) second first uniform

/-- Ordinary memory laws are enabled by a proved whole-execution guard on
the very same graph and relation witness, without changing their applicability. -/
theorem original_pre_memory_laws (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) :
    (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e) :=
  constraints.enabled_memory_laws
    (original_pre_no_mixed p profile initial a b pre larger extension e complete w constraints)

#print axioms original_pre_no_mixed
#print axioms original_pre_memory_laws
end AmpereTiledMatmul.NativeFrame
