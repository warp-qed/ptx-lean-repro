import Common.PTX.MemoryModel.Consistency

namespace PTX.Model.ShuffleSpecification

/-- Direct fields from PTX9.4 §9.7.10.6 pseudocode. Unlike shufflePartner,
these formulas use an unrestricted integer source index and the ISA's
predicate, with no added finite-lane acceptance condition. -/
def maxLane (lane : Fin 32) (c : ShuffleControl) : BitVec 5 :=
  let segment:=c.clamp.extractLsb' 8 5
  (BitVec.ofNat 5 lane.val &&& segment) |||
    (c.clamp.extractLsb' 0 5 &&& ~~~segment)

def candidate (mode : ShuffleMode) (lane : Fin 32) (c : ShuffleControl) : Int :=
  let offset:=c.offset.extractLsb' 0 5
  let segment:=c.clamp.extractLsb' 8 5
  match mode with
  | .up=>(lane.val : Int)-offset.toNat
  | .down=>(lane.val : Int)+offset.toNat
  | .butterfly=>(BitVec.ofNat 5 lane.val ^^^ offset).toNat
  | .index=>((BitVec.ofNat 5 lane.val &&& segment) ||| (offset &&& ~~~segment)).toNat

def predicate (mode : ShuffleMode) (lane : Fin 32) (c : ShuffleControl) : Bool :=
  match mode with
  | .up=>decide ((maxLane lane c).toNat≤candidate mode lane c)
  | _=>decide (candidate mode lane c≤(maxLane lane c).toNat)

/-- The explicit finite index guard in the implementation removes no
source allowed by the ISA predicate, including signed up-mode subtraction. -/
theorem predicate_implies_lane_bounds (mode : ShuffleMode) (lane : Fin 32)
    (c : ShuffleControl) (accepted : predicate mode lane c=true) :
    0≤candidate mode lane c ∧ candidate mode lane c<32 := by
  have laneBound:=lane.isLt
  have maximumBound:=(maxLane lane c).isLt
  have offsetBound:=(c.offset.extractLsb' 0 5).isLt
  cases mode with
  | up=>
    have comparison : ((maxLane lane c).toNat : Int)≤candidate .up lane c:=of_decide_eq_true accepted
    simp only [candidate] at comparison ⊢
    omega
  | down=>
    have comparison : candidate .down lane c≤((maxLane lane c).toNat : Int):=of_decide_eq_true accepted
    simp only [candidate] at comparison ⊢
    omega
  | butterfly=>
    have bound:=(BitVec.ofNat 5 lane.val ^^^ c.offset.extractLsb' 0 5).isLt
    simp only [candidate]
    omega
  | index=>
    have bound:=((BitVec.ofNat 5 lane.val &&& c.clamp.extractLsb' 8 5) |||
      (c.offset.extractLsb' 0 5 &&& ~~~c.clamp.extractLsb' 8 5)).isLt
    simp only [candidate]
    omega

/-- Both the selected source and optional predicate match the literal ISA
selection algorithm for every32-bit control,not just common clamp constants.
The invalid case selects the executing lane and keeps predicate false. -/
theorem partner_correspondence (mode : ShuffleMode) (lane : Fin 32) (c : ShuffleControl) :
    (shufflePartner mode lane c).2=predicate mode lane c ∧
      ((shufflePartner mode lane c).1.val : Int)=
        if predicate mode lane c=true then candidate mode lane c else (lane.val : Int) := by
  have definition : shufflePartner mode lane c=
      if h : 0≤candidate mode lane c ∧ candidate mode lane c<32 ∧ predicate mode lane c=true then
        (⟨(candidate mode lane c).toNat,by omega⟩,true)
      else (lane,false) := by
    cases mode <;> rfl
  rw [definition]
  by_cases accepted : predicate mode lane c=true
  · have bounds:=predicate_implies_lane_bounds mode lane c accepted
    have guard : 0≤candidate mode lane c ∧ candidate mode lane c<32 ∧ predicate mode lane c=true :=
      ⟨bounds.1,bounds.2,accepted⟩
    rw [dite_eq_left guard]
    simp only [Prod.fst,Prod.snd,accepted,ite_true]
    constructor
    · trivial
    · omega
  · have rejected : predicate mode lane c=false:=Bool.eq_false_iff.mpr accepted
    have guard : ¬(0≤candidate mode lane c ∧ candidate mode lane c<32 ∧ predicate mode lane c=true) :=
      fun h=>accepted h.2.2
    rw [dite_eq_right guard]
    simp only [Prod.fst,Prod.snd,rejected,Bool.false_eq_true,ite_false,and_self]

/-- The actual shared protocol's value rule can be stated using the ISA
selected integer source. Membership and same generation/warp are retained;
no correct output is asserted for an inactive or nonmember source. -/
theorem protocol_selected_value (g : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : ShuffleMatching) (rules : g.ShuffleRules geometry matching)
    (a b : Nat) (p q : ProgramPoint) (ra rb : ShuffleRecord)
    (left : g.shuffle? a=some (p,ra)) (right : g.shuffle? b=some (q,rb))
    (warp : ExecutionGraph.sameWarpThreads p.thread q.thread)
    (generation : matching.generation a=matching.generation b)
    (source : (q.thread.lane.val : Int)=
      if predicate ra.mode p.thread.lane ra.control=true then candidate ra.mode p.thread.lane ra.control
      else (p.thread.lane.val : Int))
    (member : ra.control.includes q.thread.lane) : ra.output=rb.input := by
  have actual:=(partner_correspondence ra.mode p.thread.lane ra.control).2
  have sourceIndex : q.thread.lane=(shufflePartner ra.mode p.thread.lane ra.control).1 := by
    apply Fin.ext
    omega
  exact rules.value a b p q ra rb left right warp generation sourceIndex member


/-- A successful real evalShuffle writes the ISA predicate to its optional
predicate destination. The data Oracle answer is arbitrary and only checked
as a shuffle word; this result assumes no communication/output equality. -/
theorem eval_shuffle_predicate (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (spec : ShuffleInstruction)
    (input output : Scalar) (offset clamp members : BitVec 32) (dst : Register)
    (inputRead : s.operand geometry thread spec.input=.ok input) (inputWord : shuffleWord input)
    (offsetRead : s.operand geometry thread spec.offset=.ok (.bits 32 offset))
    (clampRead : s.operand geometry thread spec.clamp=.ok (.bits 32 clamp))
    (membersRead : s.operand geometry thread spec.members=.ok (.bits 32 members))
    (oracleRead : MachineState.readOracle oracle s.query=.ok output) (outputWord : shuffleWord output)
    (destination : spec.predicateDst=some dst)
    (success : s.evalShuffle geometry thread oracle spec=.ok next) :
    next.registers dst=some (.predicate
      (predicate spec.mode (geometry.threadId thread).lane ⟨offset,clamp,members⟩)) ∧
      next.query=s.query+1 := by
  have bitsRead (word : BitVec 32) : MachineState.bits 32 (.bits 32 word)=.ok word:=by rfl
  have selected:=(partner_correspondence spec.mode (geometry.threadId thread).lane
    ⟨offset,clamp,members⟩).1
  have register:=congrArg (fun value : Except MachineFault MachineState=>
    value.toOption.map (fun state=>state.registers dst)) success
  have query:=congrArg (fun value : Except MachineFault MachineState=>
    value.toOption.map (fun state=>state.query)) success
  constructor
  · simpa [MachineState.evalShuffle,inputRead,inputWord,offsetRead,clampRead,membersRead,
      oracleRead,outputWord,bitsRead,destination,MachineState.write,put,selected,
      bind,Except.bind,pure,Except.pure,Except.toOption] using register.symm
  · simpa [MachineState.evalShuffle,inputRead,inputWord,offsetRead,clampRead,membersRead,
      oracleRead,outputWord,bitsRead,destination,MachineState.write,
      bind,Except.bind,pure,Except.pure,Except.toOption] using query.symm

#print axioms eval_shuffle_predicate

#print axioms predicate_implies_lane_bounds
#print axioms partner_correspondence
#print axioms protocol_selected_value
end PTX.Model.ShuffleSpecification

namespace PTX.Model
/-- The same witness of unified CandidateConstraints supplies the actual
shuffle protocol used by the source-selection comparison. -/
theorem CandidateConstraints.shuffle_source_value {kernel : KernelLaunch}
    {e : ObservedExecution kernel} {w : ConsistencyWitness}
    (accepted : CandidateConstraints e w) (a b : Nat) (p q : ProgramPoint) (ra rb : ShuffleRecord)
    (left : (w.graph e).shuffle? a=some (p,ra)) (right : (w.graph e).shuffle? b=some (q,rb))
    (warp : ExecutionGraph.sameWarpThreads p.thread q.thread)
    (generation : w.shuffles.generation a=w.shuffles.generation b)
    (source : (q.thread.lane.val : Int)=
      if ShuffleSpecification.predicate ra.mode p.thread.lane ra.control=true then
        ShuffleSpecification.candidate ra.mode p.thread.lane ra.control else (p.thread.lane.val : Int))
    (member : ra.control.includes q.thread.lane) : ra.output=rb.input := by
  exact ShuffleSpecification.protocol_selected_value (w.graph e) kernel.geometry w.shuffles
    accepted.shuffles a b p q ra rb left right warp generation source member

#print axioms CandidateConstraints.shuffle_source_value
end PTX.Model
