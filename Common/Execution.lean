import Common.Step
import Common.MemoryModel

namespace PTX

/-- Finite prefixes, normalized to at most the program length. Extra steps after
exit do not change this straight-line fragment's state or event history. -/
structure Execution (program : List Instr) where
  oracle : Tid → Oracle
  steps : Tid → Fin (program.length + 1)
  observed : Mem

def history (program : List Instr) (p : Params) (e : Execution program) (t : Tid) : State :=
  run program p t (e.oracle t) (e.steps t).val

def allEvents (program : List Instr) (p : Params) (e : Execution program) : List Event :=
  (history program p e 0).events ++ (history program p e 1).events

def Complete (program : List Instr) (p : Params) (e : Execution program) : Prop :=
  ∀ t, (history program p e t).exited = true

def Consistent (program : List Instr) (p : Params) (initial : Mem)
    (e : Execution program) : Prop :=
  (∀ a v, Event.read a v ∈ allEvents program p e →
      ReadSource initial (allEvents program p e) a v) ∧
  ObserverOK initial e.observed (allEvents program p e)

end PTX
