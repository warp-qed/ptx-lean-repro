import Kernels.MoEExperts.DotIterationProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
def pointerAfter (pointer increment : BitVec 64) : Nat → BitVec 64
  | 0=>pointer
  | n+1=>pointerAfter pointer increment n+increment

/-- History is newest first. These are state normal forms, admitted only when
the following actual-query/access facts and the common-run equality are proved. -/

def historyAccumulator : List IterationData → ℝ
  | []=>0
  | data::earlier=>data.a*data.b+historyAccumulator earlier

def historyState (p : Params) (thread : ThreadCoord (geometry p))
    (entry : MachineState) (k : BitVec 32) (a0 b0 stride : BitVec 64) :
    List IterationData → MachineState
  | []=>entry
  | data::earlier=>
      iterationResult p thread (historyState p thread entry k a0 b0 stride earlier)
        k earlier.length data (historyAccumulator earlier)
        (pointerAfter a0 4 earlier.length) (pointerAfter b0 stride earlier.length) stride

def HistoryValid (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 stride : BitVec 64) :
    List IterationData → Prop
  | []=>True
  | data::earlier=>
      HistoryValid p thread O entry k a0 b0 stride earlier ∧ earlier.length<k.toNat ∧
      O (historyState p thread entry k a0 b0 stride earlier).query=.scalar (.real .f32 data.a) ∧
      O ((historyState p thread entry k a0 b0 stride earlier).query+1)=.scalar (.real .f32 data.b) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (pointerAfter a0 4 earlier.length) ⟨4,by decide,realBytes .f32 data.a⟩ 4=.ok data.readA ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (pointerAfter b0 stride earlier.length) ⟨4,by decide,realBytes .f32 data.b⟩ 4=.ok data.readB

def inputEvent (p : Params) (thread : ThreadCoord (geometry p))
    (instruction : Nat) (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,
    .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩⟩

def historyEvents (p : Params) (thread : ThreadCoord (geometry p)) (instruction : Nat) :
    List IterationData → List (Event SymbolicByte)
  | []=>[]
  | data::earlier=>historyEvents p thread instruction earlier++
      [inputEvent p thread (instruction+9*earlier.length+2) data.readA,
       inputEvent p thread (instruction+9*earlier.length+3) data.readB]


theorem history_invariant (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 stride : BitVec 64)
    (base : LoopInvariant entry k 0 0 a0 b0 stride)
    (history : List IterationData) (valid : HistoryValid p thread O entry k a0 b0 stride history) :
    LoopInvariant (historyState p thread entry k a0 b0 stride history)
      k history.length (historyAccumulator history)
      (pointerAfter a0 4 history.length) (pointerAfter b0 stride history.length) stride := by
  induction history with
  | nil=>exact base
  | cons data earlier ih=>
    have previous := ih valid.1
    have next := iteration_invariant p thread _ k earlier.length data _ _ _ stride previous valid.2.1
    simpa only [historyState,historyAccumulator,List.length_cons,pointerAfter] using next

theorem complete_loop_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (entry : MachineState) (k : BitVec 32) (a0 b0 stride : BitVec 64)
    (hexit : (runState p profile thread O steps).status=.exited)
    (hentry : runState p profile thread O 38=entry)
    (base : LoopInvariant entry k 0 0 a0 b0 stride) :
    ∀ count,count≤k.toNat →
      ∃ history : List IterationData,
        history.length=count ∧ HistoryValid p thread O entry k a0 b0 stride history ∧
        runState p profile thread O (38+9*count)=historyState p thread entry k a0 b0 stride history := by
  intro count hc
  induction count with
  | zero=>exact ⟨[],rfl,True.intro,hentry⟩
  | succ count ih=>
    obtain ⟨history,hlen,hvalid,hrun⟩ := ih (by omega)
    have inv := history_invariant p thread O entry k a0 b0 stride base history hvalid
    have hnext : history.length<k.toNat := by omega
    obtain ⟨data,ha,hb,accessA,accessB,hrunNext⟩ :=
      complete_iteration_data p profile thread O steps (38+9*count) _ k history.length
        _ _ _ stride hexit hrun inv hnext
    have hindex : 38+9*count+9=38+9*(count+1) := by omega
    rw [hindex] at hrunNext
    refine ⟨data::history,?_,?_,hrunNext⟩
    · simp only [List.length_cons,hlen]
    · exact ⟨hvalid,hnext,ha,hb,accessA,accessB⟩

theorem history_register_frame (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 stride : BitVec 64)
    (history : List IterationData) (valid : HistoryValid p thread O entry k a0 b0 stride history)
    (r : Register) (h0 : r≠3) (h19 : r≠98) (h20 : r≠99)
    (h18 : r≠100) (h14 : r≠50) (h15 : r≠52) (h9 : r≠18) :
    (historyState p thread entry k a0 b0 stride history).registers r=entry.registers r := by
  induction history with
  | nil=>rfl
  | cons data earlier ih=>
    have active:=loop_guard_active k earlier.length valid.2.1
    have frame:=iteration_register_frame p thread
      (historyState p thread entry k a0 b0 stride earlier) k earlier.length data
      (historyAccumulator earlier) (pointerAfter a0 4 earlier.length)
      (pointerAfter b0 stride earlier.length) stride r active h0 h19 h20 h18 h14 h15 h9
    simpa only [historyState] using frame.trans (ih valid.1)

theorem history_metadata (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 stride : BitVec 64)
    (history : List IterationData) (valid : HistoryValid p thread O entry k a0 b0 stride history) :
    (historyState p thread entry k a0 b0 stride history).query=entry.query+2*history.length ∧
    (historyState p thread entry k a0 b0 stride history).instruction=entry.instruction+9*history.length := by
  induction history with
  | nil=>simp [historyState]
  | cons data earlier ih=>
    have previous:=ih valid.1
    have active:=loop_guard_active k earlier.length valid.2.1
    have frame:=iteration_frame p thread (historyState p thread entry k a0 b0 stride earlier)
      k earlier.length data (historyAccumulator earlier)
      (pointerAfter a0 4 earlier.length) (pointerAfter b0 stride earlier.length) stride active
    simp only [historyState,List.length_cons]
    constructor
    · rw [frame.2.2.1,previous.1];omega
    · rw [frame.2.2.2,previous.2];omega

theorem iteration_events (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64) (hactive : loopInactive k j=false) :
    (iterationResult p thread s k j data acc aPtr bPtr stride).events=
      s.events++[inputEvent p thread (s.instruction+2) data.readA,
        inputEvent p thread (s.instruction+3) data.readB] := by
  simp [iterationResult,tailPrefix,loopGuarded,hactive,loopCompared,inputReadResult,inputEvent,
    MachineState.write,MachineState.advance,MachineState.emitMemory,List.append_assoc,Nat.add_assoc]

theorem history_events (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 stride : BitVec 64)
    (history : List IterationData) (valid : HistoryValid p thread O entry k a0 b0 stride history) :
    (historyState p thread entry k a0 b0 stride history).events=
      entry.events++historyEvents p thread entry.instruction history := by
  induction history with
  | nil=>simp [historyState,historyEvents]
  | cons data earlier ih=>
    have active:=loop_guard_active k earlier.length valid.2.1
    have metadata:=history_metadata p thread O entry k a0 b0 stride earlier valid.1
    change (iterationResult p thread (historyState p thread entry k a0 b0 stride earlier)
      k earlier.length data (historyAccumulator earlier)
      (pointerAfter a0 4 earlier.length) (pointerAfter b0 stride earlier.length) stride).events=_
    rw [iteration_events p thread _ k earlier.length data _ _ _ stride active,
      ih valid.1,metadata.2]
    simp only [historyEvents,List.append_assoc]


#print axioms history_invariant
#print axioms complete_loop_prefix
#print axioms history_register_frame
#print axioms history_metadata
#print axioms iteration_events
#print axioms history_events
end MoEExperts
