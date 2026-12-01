import Common.Types

namespace PTX

/-- Straight-line fragment only; exit prevents later instructions from executing. -/
def step (p : Params) (t : Tid) (o : Oracle) (s : State) (i : Instr) : State :=
  if s.exited then s else
  let s' := { s with pc := s.pc + 1 }
  match i with
  | .param d b => { s' with ptrs := put s.ptrs d (p.base b) }
  | .tid d => { s' with words := put s.words d (BitVec.ofNat 32 t.val) }
  | .mulWide d r k => { s' with ptrs := put s.ptrs d ((s.words r).toNat * k) }
  | .addPtr d a b => { s' with ptrs := put s.ptrs d ((s.ptrs a + s.ptrs b) % 2^64) }
  | .load d a => { s' with
      words := put s.words d (o s.query)
      query := s.query + 1
      events := s.events ++ [.read (s.ptrs a) (o s.query)] }
  | .addWord d a b => { s' with words := put s.words d (s.words a + s.words b) }
  | .store a r => { s' with events := s.events ++ [.write (s.ptrs a) (s.words r)] }
  | .ret => { s' with exited := true }

def run (program : List Instr) (p : Params) (t : Tid) (o : Oracle) (n : Nat) : State :=
  (program.take n).foldl (step p t o) {}

end PTX
