import Kernels.MoERouting.ParameterGraphProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def outputThread (p : Params) (hpositive : 0<p.block)
    (hcoverage : p.n.toNat≤p.grid*p.block) (i : Fin p.n.toNat) :
    ThreadCoord (geometry p) :=
  ⟨⟨⟨i.val/p.block,by
        apply (Nat.div_lt_iff_lt_mul hpositive).mpr
        exact lt_of_lt_of_le i.isLt hcoverage⟩,⟨0,by change 0<1;decide⟩,⟨0,by change 0<1;decide⟩⟩,
    ⟨⟨i.val%p.block,Nat.mod_lt _ hpositive⟩,⟨0,by change 0<1;decide⟩,⟨0,by change 0<1;decide⟩⟩⟩

def afterBlock (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  s.advance.write 2 (.bits 32 (BitVec.ofNat 32 thread.block.x.val))

def afterBlockSize (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (afterBlock p thread s).advance.write 3 (.bits 32 (BitVec.ofNat 32 p.block))

def afterLocal (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (afterBlockSize p thread s).advance.write 4 (.bits 32 (BitVec.ofNat 32 thread.localThread.x.val))

def afterIndex (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (afterLocal p thread s).advance.write 5 (.bits 32
    (BitVec.ofNat 32 thread.block.x.val * BitVec.ofNat 32 p.block+
      BitVec.ofNat 32 thread.localThread.x.val))

def indexWord (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 32 :=
  BitVec.ofNat 32 thread.block.x.val * BitVec.ofNat 32 p.block+
    BitVec.ofNat 32 thread.localThread.x.val

def inactive (p : Params) (thread : ThreadCoord (geometry p)) (n : BitVec 32) : Bool :=
  integerCompare .ge false (indexWord p thread) n

def afterCompare (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) : MachineState :=
  (afterIndex p thread s).advance.write 0 (.predicate (inactive p thread n))

def afterGuard (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) : MachineState :=
  if inactive p thread n then { (afterCompare p thread s n).advance with pc:=19 }
  else (afterCompare p thread s n).advance

def exitResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  { s.advance with
    status:=.exited
    events:=s.events++[⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,.threadExit⟩] }


theorem index_lt_launch (p : Params) (thread : ThreadCoord (geometry p)) :
    index p thread<p.grid*p.block := by
  have ht : thread.localThread.x.val<p.block:=thread.localThread.x.isLt
  have hb : thread.block.x.val<p.grid:=thread.block.x.isLt
  calc
    index p thread=thread.block.x.val*p.block+thread.localThread.x.val:=rfl
    _<thread.block.x.val*p.block+p.block:=Nat.add_lt_add_left ht _
    _=(thread.block.x.val+1)*p.block:=(Nat.succ_mul _ _).symm
    _≤p.grid*p.block:=Nat.mul_le_mul_right p.block hb

theorem index_word_no_wrap (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.grid*p.block≤2^32) :
    ((BitVec.ofNat 32 thread.block.x.val * BitVec.ofNat 32 p.block)+
      BitVec.ofNat 32 thread.localThread.x.val).toNat=index p thread := by
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le (index_lt_launch p thread) hbound

theorem index_injective (p : Params) :
    Function.Injective (index p) := by
  intro a b h
  have ha : a.localThread.x.val<p.block:=a.localThread.x.isLt
  have hb : b.localThread.x.val<p.block:=b.localThread.x.isLt
  have hlocal : a.localThread.x.val=b.localThread.x.val := by
    have hm:=congrArg (fun n=>n%p.block) h
    simpa [index,Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hm
  have hproduct : a.block.x.val*p.block=b.block.x.val*p.block := by
    unfold index at h
    omega
  have hblock : a.block.x.val=b.block.x.val :=
    Nat.mul_right_cancel (Nat.zero_lt_of_lt ha) hproduct
  have coord_eq {d : Nat} (a b : Coord3 ⟨d,1,1⟩) (hx : a.x=b.x) : a=b := by
    cases a with
    | mk ax ay az =>
      cases b with
      | mk bx byCoord bz =>
        cases hx
        have hy : ay=byCoord:=Subsingleton.elim _ _
        have hz : az=bz:=Subsingleton.elim _ _
        cases hy;cases hz;rfl
  have hbloc : a.block=b.block := coord_eq _ _ (Fin.ext hblock)
  have hloc : a.localThread=b.localThread := coord_eq _ _ (Fin.ext hlocal)
  cases a;cases b;cases hbloc;cases hloc;rfl

theorem output_thread_index (p : Params) (hpositive : 0<p.block)
    (hcoverage : p.n.toNat≤p.grid*p.block) (i : Fin p.n.toNat) :
    index p (outputThread p hpositive hcoverage i)=i.val := by
  change (i.val/p.block)*p.block+i.val%p.block=i.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div i.val p.block

theorem actual_move_block (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (s : MachineState) :
    s.evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.move (.unsigned .w32) 2 (.special .ctaidX)))=.ok (afterBlock p thread s) := rfl

theorem actual_move_block_size (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (s : MachineState) :
    (afterBlock p thread s).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.move (.unsigned .w32) 3 (.special .ntidX)))=.ok (afterBlockSize p thread s) := rfl

theorem actual_move_local (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (s : MachineState) :
    (afterBlockSize p thread s).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.move (.unsigned .w32) 4 (.special .tidX)))=.ok (afterLocal p thread s) := rfl

theorem actual_index_mad (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (s : MachineState) :
    (afterLocal p thread s).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.integerMad .low false .w32 5 (.register 2) (.register 3) (.register 4)))=
      .ok (afterIndex p thread s) := by
  simp [afterLocal,afterBlockSize,afterBlock,afterIndex,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.operand,MachineState.bits,MachineState.write,MachineState.advance,PTX.put,
    MachineState.productBits,MachineState.productWidth,IntegerWidth.bits,pure,bind,Except.bind,Except.pure]
  rfl

theorem complete_index_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    runState p profile thread O 8=afterIndex p thread (runState p profile thread O 4) := by
  obtain ⟨hpc,hs,hq,hi,_⟩ := complete_parameter_prefix p profile thread O steps hexit 4 (by omega)
  have h6 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 4
    (runState p profile thread O 4) (afterBlock p thread (runState p profile thread O 4))
    (.scalar (.move (.unsigned .w32) 2 (.special .ctaidX))) rfl hs
    (by rw [hpc];rfl) (actual_move_block p profile thread O _)
  change runState p profile thread O 5=_ at h6
  have h7 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 5
    (afterBlock p thread (runState p profile thread O 4))
    (afterBlockSize p thread (runState p profile thread O 4))
    (.scalar (.move (.unsigned .w32) 3 (.special .ntidX))) h6
    (by simpa only [afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_move_block_size p profile thread O _)
  change runState p profile thread O 6=_ at h7
  have h8 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 6
    (afterBlockSize p thread (runState p profile thread O 4))
    (afterLocal p thread (runState p profile thread O 4))
    (.scalar (.move (.unsigned .w32) 4 (.special .tidX))) h7
    (by simpa only [afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_move_local p profile thread O _)
  change runState p profile thread O 7=_ at h8
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 7
    (afterLocal p thread (runState p profile thread O 4))
    (afterIndex p thread (runState p profile thread O 4))
    (.scalar (.integerMad .low false .w32 5 (.register 2) (.register 3) (.register 4))) h8
    (by simpa only [afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_index_mad p profile thread O _)

theorem actual_index_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (hn : s.registers 1=some (.bits 32 n)) :
    (afterIndex p thread s).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 5) (.register 1) none))=
      .ok (afterCompare p thread s n) := by
  simp [afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
    MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
    MachineState.write,MachineState.advance,PTX.put,hn,IntegerWidth.bits,
    combinePredicates,indexWord,inactive,pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_index_branch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (hs : s.status=.running) :
    (afterCompare p thread s n).step (geometry p) thread profile (memory p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 19)⟩=afterGuard p thread s n := by
  cases h : inactive p thread n <;>
    simp [afterCompare,afterGuard,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.step,MachineState.predicate,MachineState.evalOpcode,MachineState.evalScalar,
      MachineState.write,MachineState.advance,PTX.put,hs,h,pure,Except.pure]

theorem complete_guard_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ n : BitVec 32,(parameterArguments p 3).value=.bits 32 n ∧
      runState p profile thread O 10=afterGuard p thread (runState p profile thread O 4) n := by
  obtain ⟨left,right,output,n,hl,hr,hout,hn,hrl,hrr,hro,hrn⟩ :=
    complete_parameter_registers p profile thread O steps hexit
  obtain ⟨hpc,hs,hq,hi,_⟩ := complete_parameter_prefix p profile thread O steps hexit 4 (by omega)
  have h9:=complete_index_prefix p profile thread O steps hexit
  have h10 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 8
    (afterIndex p thread (runState p profile thread O 4))
    (afterCompare p thread (runState p profile thread O 4) n)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 5) (.register 1) none)) h9
    (by simpa only [afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_index_compare p profile thread O _ n hrn)
  change runState p profile thread O 9=_ at h10
  refine ⟨n,hn,?_⟩
  change MachineState.tick program (geometry p) thread profile (memory p) O (runState p profile thread O 9)=_
  rw [h10]
  have hcs : (afterCompare p thread (runState p profile thread O 4) n).status=.running := by
    simpa only [afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance] using hs
  have hcpc : (afterCompare p thread (runState p profile thread O 4) n).pc=9 := by
    simp only [afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hpc]
  simp only [MachineState.tick,hcs,hcpc]
  change (afterCompare p thread (runState p profile thread O 4) n).step (geometry p) thread
    profile (memory p) O ⟨some ⟨0,false⟩,.scalar (.branch 19)⟩=_
  exact actual_index_branch p profile thread O _ n hs

theorem inactive_run_exits (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (hs : s.status=.running) (hinactive : inactive p thread n=true)
    (h11 : runState p profile thread O 10=afterGuard p thread s n) :
    runState p profile thread O 11=exitResult p thread (afterGuard p thread s n) := by
  apply MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 10
    (afterGuard p thread s n) (exitResult p thread (afterGuard p thread s n)) (.scalar .exit) h11
  · simp [afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hs]
  · simp [afterGuard,hinactive,program]
  · rfl

theorem complete_inactive_run_normal_form (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (n : BitVec 32)
    (hexit : (runState p profile thread O steps).status=.exited)
    (h11 : runState p profile thread O 10=afterGuard p thread (runState p profile thread O 4) n)
    (hinactive : inactive p thread n=true) :
    11≤steps ∧ runState p profile thread O steps=
      exitResult p thread (afterGuard p thread (runState p profile thread O 4) n) := by
  obtain ⟨_,hs,_,_,_⟩ := complete_parameter_prefix p profile thread O steps hexit 4 (by omega)
  have h11running : (runState p profile thread O 10).status=.running := by
    rw [h11]
    simp [afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hs]
  have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps 10 hexit h11running
  have h12 := inactive_run_exits p profile thread O _ n hs hinactive h11
  have h12exit : (runState p profile thread O 11).status=.exited := by rw [h12];rfl
  have hfreeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O
    11 (steps-11) h12exit
  have hsum : 11+(steps-11)=steps := by omega
  rw [hsum] at hfreeze
  exact ⟨by omega,hfreeze.trans h12⟩

#print axioms index_lt_launch
#print axioms index_word_no_wrap
#print axioms index_injective
#print axioms output_thread_index
#print axioms actual_move_block
#print axioms actual_move_block_size
#print axioms actual_move_local
#print axioms actual_index_mad
#print axioms complete_index_prefix
#print axioms actual_index_compare
#print axioms actual_index_branch
#print axioms complete_guard_prefix
#print axioms inactive_run_exits
#print axioms complete_inactive_run_normal_form
end MoERouting
