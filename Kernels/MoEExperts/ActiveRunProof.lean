import Kernels.MoEExperts.ActivePathProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def selectedFinal (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (route : MemoryAccess SymbolicByte)
    (history : List IterationData) (write : MemoryAccess SymbolicByte) : MachineState :=
  exitResult p thread (outputResult p thread
    (outputPrefix (loopGuarded
      (historyState p thread (selectedEntry p thread s value route) p.arena.d
        (p.arena.pointer 3+xRowBytes p thread)
        (selectedWeight p thread+columnBytes p thread) (strideBytes p) history)
      p.arena.d history.length)
      (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread) 5) write)

def unselectedFinal (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (route write : MemoryAccess SymbolicByte) : MachineState :=
  exitResult p thread (outputResult p thread
    (outputPrefix (routeStageState p thread s value route)
      (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread) 5) write)

theorem complete_selected_route (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte)
    (pc : s.pc=9) (running : s.status=.running)
    (params : ∀ slot : ParameterSlot,s.registers (slotDst slot)=some (parameterArguments p slot).value)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false)
    (selected : routeDifferent p thread value=false)
    (complete : (runState p profile thread O steps).status=.exited)
    (reached : runState p profile thread O 31=routeStageState p thread s value access) :
    ∃ (history : List IterationData) (write : MemoryAccess SymbolicByte),
      history.length=p.arena.d.toNat ∧
      HistoryValid p thread O (selectedEntry p thread s value access) p.arena.d
        (p.arena.pointer 3+xRowBytes p thread)
        (selectedWeight p thread+columnBytes p thread) (strideBytes p) history ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputAddress (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread))
        ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩ 4=.ok write ∧
      47+9*p.arena.d.toNat≤steps ∧
      runState p profile thread O steps=selectedFinal p thread s value access history write:=by
  obtain ⟨run38,inv,hr,hc,hh,hp⟩:=selected_entry_of_route p profile thread O s value access
    pc running params activeRow activeCol selected reached
  exact complete_dot_loop_and_exit p profile thread O steps
    (selectedEntry p thread s value access)
    (p.arena.pointer 3+xRowBytes p thread)
    (selectedWeight p thread+columnBytes p thread) (strideBytes p)
    (rowWord p thread) (colWord p thread) (selectedOutput p thread)
    complete run38 inv hr hc hh hp

#print axioms complete_selected_route
end MoEExperts
