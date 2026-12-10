import Kernels.MoEPipeline.HistoryResourceAdmissionProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}

/-- The unified stream exports the real final image at each allocated arena
byte. This proves representation/handoff preservation,not memory consistency
or arithmetic correctness of arbitrary candidates. -/
theorem actual_history_observe_buffer (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (aligned : trace.TerminalAligned) (buffer : Buffer) (delta : Nat)
    (bounded : delta<cfg.arena.byteLength buffer) :
    (ExecutionContext.stream trace historyMemoryPlan).observe ⟨allocation buffer,delta⟩=
      final ⟨allocation buffer,delta⟩ := by
  have length : trace.snapshots.length=3 := by
    have same:=congrArg List.length trace.snapshots_launches
    simpa [stages] using same
  have lastBound : 2<trace.snapshots.length := by omega
  let last:=trace.snapshots[2]
  have found : trace.snapshots[2]?=some last := List.getElem?_eq_getElem lastBound
  have member : last∈trace.snapshots := List.mem_iff_getElem?.mpr ⟨2,found⟩
  let offset:=BitVec.ofNat 64 ((cfg.arena.pointer buffer).toNat+delta)
  have allocated : last.kernel.memory.layout ⟨.global cfg.arena.device,offset⟩=
      some ⟨allocation buffer,delta⟩ := by
    rw [actual_snapshot_global_layout cfg profile trace last member]
    exact cfg.arena.layout_buffer_byte valid.arenaValid buffer delta bounded
  change historyMemoryPlan.imageBefore trace trace.snapshots.length _=_
  rw [length,show 3=2+1 from rfl,historyMemoryPlan.imageBefore_succ trace 2 last found]
  rw [historyMemoryPlan.exportImage_allocated history_plan_noncollapsing trace 2 last
    (historyMemoryPlan.imageBefore trace 2) cfg.arena.device offset _ _ allocated
    (history_buffer_resolves trace 2 buffer delta)]
  exact congrFun (trace.last_observe_of_terminalAligned 2 last found (by omega) aligned) _

/-- Transfer the original mathematical FinalSpec through the actual exported
image. The premise is deliberately explicit:shared-history correctness still
requires deriving FinalSpec from the SAME global memory witness. -/
theorem actual_history_final_spec_iff (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (aligned : trace.TerminalAligned)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ) :
    FinalSpec cfg scores0 scores1 inputs weights (ExecutionContext.stream trace historyMemoryPlan).observe ↔
      FinalSpec cfg scores0 scores1 inputs weights final := by
  have equality (i : Fin cfg.arena.n.toNat) (j : Fin cfg.arena.h.toNat) (byte : Fin 4) :
      (ExecutionContext.stream trace historyMemoryPlan).observe
        ⟨9,4*(i.val*cfg.arena.h.toNat+j.val)+byte.val⟩=
      final ⟨9,4*(i.val*cfg.arena.h.toNat+j.val)+byte.val⟩ := by
    apply actual_history_observe_buffer cfg profile valid trace aligned output
    change 4*(i.val*cfg.arena.h.toNat+j.val)+byte.val<4*cfg.arena.n.toNat*cfg.arena.h.toNat
    have ib:=i.isLt
    have jb:=j.isLt
    have bb:=byte.isLt
    nlinarith
  unfold FinalSpec
  constructor <;> intro post i j byte
  · rw [←equality i j byte];exact post i j byte
  · rw [equality i j byte];exact post i j byte

#print axioms actual_history_observe_buffer
#print axioms actual_history_final_spec_iff
end MoEPipeline
