import Kernels.MoEExperts.ConstructiveRunRules
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem run_dot_loop_and_exit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (entry : MachineState)
    (a0 b0 stride : BitVec 64) (r c : BitVec 32) (outputBase : BitVec 64)
    (history : List IterationData) (write : MemoryAccess SymbolicByte)
    (reached : runState p profile thread O 38=entry)
    (base : LoopInvariant entry p.arena.d 0 0 a0 b0 stride)
    (hr : entry.registers 15=some (.bits 32 r))
    (hc : entry.registers 11=some (.bits 32 c))
    (hh : entry.registers 7=some (.bits 32 p.arena.h))
    (hp : entry.registers 46=some (.bits 64 outputBase))
    (length : history.length=p.arena.d.toNat)
    (valid : HistoryValid p thread O entry p.arena.d a0 b0 stride history)
    (actual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (outputAddress r c p.arena.h outputBase)
      ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩ 4=.ok write) :
    runState p profile thread O (47+9*p.arena.d.toNat)=
      exitResult p thread (outputResult p thread
        (outputPrefix (loopGuarded (historyState p thread entry p.arena.d a0 b0 stride history)
          p.arena.d history.length) r c p.arena.h outputBase 5) write):=by
  have historyRun:=run_history_of_data p profile thread O entry p.arena.d a0 b0 stride history reached base valid
  rw [length] at historyRun
  have inv:=history_invariant p thread O entry p.arena.d a0 b0 stride base history valid
  have stop:=loop_guard_of_prefix p profile thread O
    (historyState p thread entry p.arena.d a0 b0 stride history)
    p.arena.d history.length (38+9*p.arena.d.toNat)
    inv.pc inv.running inv.counter inv.inner historyRun
  have inactive : loopInactive p.arena.d history.length=true:=by
    rw [length];exact loop_guard_at_limit p.arena.d
  have pcStop : (loopGuarded (historyState p thread entry p.arena.d a0 b0 stride history)
      p.arena.d history.length).pc=47:=by simp [loopGuarded,inactive]
  have runningStop : (loopGuarded (historyState p thread entry p.arena.d a0 b0 stride history)
      p.arena.d history.length).status=.running:=by
    simpa [loopGuarded,loopCompared,inactive,MachineState.write,MachineState.advance] using inv.running
  have kept (reg : Register) (h3 : reg≠3) (h98 : reg≠98) (h99 : reg≠99)
      (h100 : reg≠100) (h50 : reg≠50) (h52 : reg≠52) (h18 : reg≠18) :
      (loopGuarded (historyState p thread entry p.arena.d a0 b0 stride history)
        p.arena.d history.length).registers reg=entry.registers reg:=by
    have frame:=history_register_frame p thread O entry p.arena.d a0 b0 stride history valid
      reg h3 h98 h99 h100 h50 h52 h18
    simpa [loopGuarded,loopCompared,inactive,MachineState.write,MachineState.advance,PTX.put,h3] using frame
  have accStop : (loopGuarded (historyState p thread entry p.arena.d a0 b0 stride history)
      p.arena.d history.length).registers 100=some (.real .f32 (historyAccumulator history)):=by
    simpa [loopGuarded,loopCompared,inactive,MachineState.write,MachineState.advance,PTX.put] using inv.accumulator
  have final:=run_output_and_exit p profile thread O (38+9*p.arena.d.toNat+2)
    _ r c p.arena.h outputBase (historyAccumulator history) write
    stop pcStop runningStop
    ((kept 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr)
    ((kept 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc)
    ((kept 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hh)
    ((kept 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp)
    accStop actual
  have time : (38+9*p.arena.d.toNat+2)+7=47+9*p.arena.d.toNat:=by omega
  rw [time] at final
  exact final

#print axioms run_dot_loop_and_exit
end MoEExperts
