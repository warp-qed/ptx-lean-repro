import Kernels.MoECombine.ActiveBodyProof
import Kernels.MoECombine.DispatchProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def activeEntry (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  addressPrefix (afterColGuard p thread s p.arena.n p.arena.h)
    (rowWord p thread) (colWord p thread) p.arena.h
    (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8) 7
def activeFinal (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte) : MachineState :=
  exitResult p thread (RealMemory.writeResult (geometry p) thread
    (sumState (RealMemory.readResult (geometry p) thread
      (RealMemory.readResult (geometry p) thread (activeEntry p thread s) 70 left readA)
        71 right readB) left right) write)

theorem consistent_active_entry (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    runState p profile thread (e.execution.oracle thread) 24=
      activeEntry p thread (runState p profile thread (e.execution.oracle thread) 5) := by
  let s:=runState p profile thread (e.execution.oracle thread) 5
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 5 (by omega)
  have frame:=active_guard_frame p thread s p.arena.n p.arena.h activeRow activeCol
  have indices:=guard_indices p thread s p.arena.n p.arena.h
  have parameters : ∀ slot : ParameterSlot,(afterColGuard p thread s p.arena.n p.arena.h).registers
      (slotDst slot)=some (parameterArguments p slot).value := by
    intro slot
    rw [guard_keeps_parameter_registers]
    exact consistent_parameter_registers p profile initial first second pre e consistent complete thread slot
  exact run_address_of_prefix p profile thread (e.execution.oracle thread)
    (afterColGuard p thread s p.arena.n p.arena.h) 17
    (rowWord p thread) (colWord p thread) p.arena.h
    (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8)
    (frame.2.1.trans base.2.1) (by rw [frame.1,base.1]) indices.2 indices.1
    (parameters 4) (parameters 0) (parameters 1) (parameters 2)
    (consistent_col_guard p profile initial first second pre e consistent complete thread activeRow) 7 (by omega)

theorem active_entry_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    (activeEntry p thread s).pc=s.pc+19 ∧ (activeEntry p thread s).status=s.status ∧
    (activeEntry p thread s).query=s.query ∧
    (activeEntry p thread s).instruction=s.instruction+19 ∧
    (activeEntry p thread s).events=s.events := by
  have guard:=active_guard_frame p thread s p.arena.n p.arena.h activeRow activeCol
  have address:=address_prefix_frame (afterColGuard p thread s p.arena.n p.arena.h)
    (rowWord p thread) (colWord p thread) p.arena.h
    (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8) 7 (by omega)
  exact ⟨by change (activeEntry p thread s).pc=s.pc+19;dsimp only [activeEntry];omega,
    address.2.1.trans guard.2.1,address.2.2.1.trans guard.2.2.1,
    by dsimp only [activeEntry];omega,address.2.2.2.2.trans guard.2.2.2.2⟩

theorem consistent_active_run (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    ∃ (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte),
      e.execution.oracle thread 0=.scalar (.real .f32 left) ∧
      e.execution.oracle thread 1=.scalar (.real .f32 right) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (p.arena.pointer 6+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
        ⟨4,by decide,realBytes .f32 left⟩ 4=.ok readA ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (p.arena.pointer 7+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
        ⟨4,by decide,realBytes .f32 right⟩ 4=.ok readB ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (p.arena.pointer 8+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
        ⟨4,by decide,realBytes .f32 (left+right)⟩ 4=.ok write ∧
      29≤e.execution.steps thread ∧
      runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)=
        activeFinal p thread (runState p profile thread (e.execution.oracle thread) 5)
          left right readA readB write := by
  let s:=runState p profile thread (e.execution.oracle thread) 5
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 5 (by omega)
  have frame:=active_entry_frame p thread s activeRow activeCol
  have registers:=address_registers (afterColGuard p thread s p.arena.n p.arena.h)
    (rowWord p thread) (colWord p thread) p.arena.h
    (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8)
  obtain ⟨left,right,readA,readB,write,oA,oB,aA,aB,aW,bound,final⟩:=
    complete_active_body p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      (activeEntry p thread s)
      (p.arena.pointer 6+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      (p.arena.pointer 7+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      (p.arena.pointer 8+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      (complete thread) (consistent_active_entry p profile initial first second pre e consistent complete
        thread activeRow activeCol)
      (frame.2.1.trans base.2.1) (by rw [frame.1,base.1])
      registers.1 registers.2.1 registers.2.2
  rw [frame.2.2.1,base.2.2.1] at oA oB
  exact ⟨left,right,readA,readB,write,oA,oB,aA,aB,aW,bound,final⟩

#print axioms consistent_active_entry
#print axioms active_entry_frame
#print axioms consistent_active_run
end MoECombine
