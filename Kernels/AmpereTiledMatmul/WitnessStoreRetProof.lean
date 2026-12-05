import Kernels.AmpereTiledMatmul.WitnessOutputStoreProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

noncomputable def stores (p : Params) (c : ActiveInput p) (last : Fin 4 → ℝ)
    (start : MachineState) : Nat → MachineState
  | 0=>start
  | count+1=>
    let previous:=stores p c last start count
    if within : count<4 then storeNext p c.thread previous (outputAccess p c last ⟨count,within⟩)
    else previous

theorem store_next_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (access : MemoryAccess SymbolicByte) :
    (storeNext p thread s access).pc=s.pc+1 ∧
    (storeNext p thread s access).status=s.status ∧
    (storeNext p thread s access).registers=s.registers ∧
    (storeNext p thread s access).query=s.query ∧
    (storeNext p thread s access).instruction=s.instruction+1 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem stores_frame (p : Params) (c : ActiveInput p) (last : Fin 4 → ℝ) (s : MachineState) :
    ∀ count,count≤4 →
      (stores p c last s count).pc=s.pc+count ∧
      (stores p c last s count).status=s.status ∧
      (stores p c last s count).registers=s.registers ∧
      (stores p c last s count).query=s.query ∧
      (stores p c last s count).instruction=s.instruction+count := by
  intro count
  induction count with
  | zero=>intro _;exact ⟨by simp [stores],rfl,rfl,rfl,by simp [stores]⟩
  | succ count ih=>
    intro bound
    have within : count<4:=by omega
    obtain ⟨pc,status,registers,query,clock⟩:=ih (by omega)
    have frame:=store_next_frame p c.thread (stores p c last s count)
      (outputAccess p c last ⟨count,within⟩)
    simp only [stores,within,↓reduceDIte]
    exact ⟨by rw [frame.1,pc];omega,frame.2.1.trans status,
      frame.2.2.1.trans registers,frame.2.2.2.1.trans query,
      by rw [frame.2.2.2.2,clock];omega⟩

theorem actual_stores (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (O : Oracle) (index : Nat) (s : MachineState) (last : Fin 4 → ℝ)
    (runStart : runState p profile c.thread O index=s)
    (pc : s.pc=104) (status : s.status=.running)
    (first : s.registers 37=some (.bits 64 (outputFirstAddress p c.thread p.n p.c)))
    (second : s.registers 38=some (.bits 64 (outputSecondAddress p c.thread p.n p.c)))
    (accumulators : ∀ j : Fin 4,s.registers (49+j.val)=some (.real .f32 (last j))) :
    ∀ count,count≤4 → runState p profile c.thread O (index+count)=stores p c last s count := by
  intro count
  induction count with
  | zero=>intro _;exact runStart
  | succ count ih=>
    intro bound
    have within : count<4:=by omega
    let i : Fin 4:=⟨count,within⟩
    have frame:=stores_frame p c last s count (by omega)
    have eval:=eval_output_store p c (stores p c last s count) last i
      (by rw [frame.2.2.1];exact first) (by rw [frame.2.2.1];exact second)
      (by intro j;rw [frame.2.2.1];exact accumulators j)
    have step:=MachineState.run_step_of_eval program (geometry p) c.thread profile (memory p) O
      (index+count) (stores p c last s count)
      (storeNext p c.thread (stores p c last s count) (outputAccess p c last i))
      (.store (outputStoreInstruction i)) (ih (by omega)) (frame.2.1.trans status)
      (by rw [frame.1,pc];exact output_store_instruction_fetch i) eval
    simpa only [stores,within,↓reduceDIte,Nat.add_assoc] using step

/-- Four original successful stores followed by the original ret. This is a
positive finite run construction, with no prior Complete/Consistent premise. -/
theorem actual_stores_ret (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (O : Oracle) (index : Nat) (s : MachineState) (last : Fin 4 → ℝ)
    (runStart : runState p profile c.thread O index=s)
    (pc : s.pc=104) (status : s.status=.running)
    (first : s.registers 37=some (.bits 64 (outputFirstAddress p c.thread p.n p.c)))
    (second : s.registers 38=some (.bits 64 (outputSecondAddress p c.thread p.n p.c)))
    (accumulators : ∀ j : Fin 4,s.registers (49+j.val)=some (.real .f32 (last j))) :
    runState p profile c.thread O (index+5)=exitResult p c.thread (stores p c last s 4) ∧
    (exitResult p c.thread (stores p c last s 4)).status=.exited := by
  have runStores:=actual_stores p profile c O index s last runStart pc status first second accumulators 4 (by decide)
  have frame:=stores_frame p c last s 4 (by decide)
  have storePC : (stores p c last s 4).pc=108:=by rw [frame.1,pc]
  have evalExit : (stores p c last s 4).evalOpcode (geometry p) c.thread profile (memory p) O
      (.scalar .exit)=.ok (exitResult p c.thread (stores p c last s 4)):=by
    simp [exitResult,MachineState.evalOpcode,MachineState.evalScalar,MachineState.advance,
      geometry,LaunchGeometry.threadId,pure,Except.pure]
  refine ⟨?_,rfl⟩
  simpa only [Nat.add_assoc] using MachineState.run_step_of_eval program (geometry p) c.thread profile
    (memory p) O (index+4) (stores p c last s 4) (exitResult p c.thread (stores p c last s 4))
    (.scalar .exit) runStores (frame.2.1.trans status) (by rw [storePC];rfl) evalExit

#print axioms stores_frame
#print axioms actual_stores
#print axioms actual_stores_ret
end AmpereTiledMatmul.Witness
