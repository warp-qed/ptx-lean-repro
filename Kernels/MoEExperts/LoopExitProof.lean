import Kernels.MoEExperts.DotHistoryProof
import Kernels.MoEExperts.FinalWriteProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem complete_dot_loop_and_exit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (entry : MachineState) (a0 b0 stride : BitVec 64)
    (r c : BitVec 32) (outputBase : BitVec 64)
    (complete : (runState p profile thread O steps).status=.exited)
    (reached : runState p profile thread O 38=entry)
    (base : LoopInvariant entry p.arena.d 0 0 a0 b0 stride)
    (hr : entry.registers 15=some (.bits 32 r))
    (hc : entry.registers 11=some (.bits 32 c))
    (hh : entry.registers 7=some (.bits 32 p.arena.h))
    (hp : entry.registers 46=some (.bits 64 outputBase)) :
    ∃ (history : List IterationData) (write : MemoryAccess SymbolicByte),
      history.length=p.arena.d.toNat ∧
      HistoryValid p thread O entry p.arena.d a0 b0 stride history ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputAddress r c p.arena.h outputBase)
        ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩ 4=.ok write ∧
      47+9*p.arena.d.toNat≤steps ∧
      runState p profile thread O steps=
        exitResult p thread (outputResult p thread
          (outputPrefix (loopGuarded (historyState p thread entry p.arena.d a0 b0 stride history)
            p.arena.d history.length) r c p.arena.h outputBase 5) write) := by
  obtain ⟨history,length,valid,historyRun⟩:=complete_loop_prefix p profile thread O steps
    entry p.arena.d a0 b0 stride complete reached base p.arena.d.toNat (by omega)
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
  obtain ⟨write,actual,bound,final⟩:=complete_output_and_exit p profile thread O steps
    (38+9*p.arena.d.toNat+2) _ r c p.arena.h outputBase (historyAccumulator history)
    complete stop pcStop runningStop
    ((kept 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr)
    ((kept 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc)
    ((kept 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hh)
    ((kept 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp)
    accStop
  exact ⟨history,write,length,valid,actual,by omega,final⟩

#print axioms complete_dot_loop_and_exit
end MoEExperts
