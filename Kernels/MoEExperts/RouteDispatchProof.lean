import Kernels.MoEExperts.RouteHeaderProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def afterRouteAccumulator (s : MachineState) : MachineState :=
  s.advance.write 100 (.real .f32 0)
def routeDifferent (p : Params) (thread : ThreadCoord (geometry p)) (value : BitVec 32) : Bool :=
  integerCompare .ne false value (expertWord p thread)
def afterRouteCompare (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) : MachineState :=
  (afterRouteAccumulator s).advance.write 2 (.predicate (routeDifferent p thread value))
def afterRouteDispatch (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) : MachineState :=
  if routeDifferent p thread value then {(afterRouteCompare p thread s value).advance with pc:=47}
  else (afterRouteCompare p thread s value).advance

theorem accumulator_source_fetch :
    program[28]?=some ⟨none,.scalar (.move (.float .f32) 100 (.immediate (.real .f32 0)))⟩:=by
  let value : ℚ:=(Source.hexadecimalRealLiteral .f32 "0f00000000").toOption.get (by decide)
  have decoded : Source.hexadecimalRealLiteral .f32 "0f00000000"=
      .ok (((0 : Nat) : ℚ)/(2 : ℚ)^149):=rfl
  have zero : value=0:=by simp [value,decoded];rfl
  let z : ℝ:=(value : ℝ)
  change (some ⟨none,.scalar (.move (.float .f32) 100 (.immediate (.real .f32 z)))⟩ : Option Instruction)=_
  norm_num [z,zero]
theorem route_compare_source_fetch :
    program[29]?=some ⟨none,.scalar (.compare .ne (.unsigned .w32) 2 none (.register 17) (.register 16) none)⟩:=rfl
theorem route_branch_source_fetch : program[30]?=some ⟨some ⟨2,false⟩,.scalar (.branch 47)⟩:=rfl

theorem actual_accumulator (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    s.evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.move (.float .f32) 100 (.immediate (.real .f32 0))))=.ok (afterRouteAccumulator s):=rfl

theorem actual_route_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (value : BitVec 32)
    (he : s.registers 16=some (.bits 32 (expertWord p thread)))
    (hr : s.registers 17=some (.bits 32 value)) :
    (afterRouteAccumulator s).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .ne (.unsigned .w32) 2 none (.register 17) (.register 16) none))=
      .ok (afterRouteCompare p thread s value) := by
  simp [afterRouteCompare,afterRouteAccumulator,routeDifferent,
    MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
    MachineState.write,MachineState.advance,PTX.put,he,hr,IntegerWidth.bits,combinePredicates,
    pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_route_branch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (value : BitVec 32)
    (running : s.status=.running) :
    (afterRouteCompare p thread s value).step (geometry p) thread profile (memory p) O
      ⟨some ⟨2,false⟩,.scalar (.branch 47)⟩=afterRouteDispatch p thread s value := by
  cases different : routeDifferent p thread value <;>
    simp [afterRouteDispatch,afterRouteCompare,afterRouteAccumulator,different,
      MachineState.step,MachineState.predicate,MachineState.evalOpcode,MachineState.evalScalar,
      MachineState.write,MachineState.advance,PTX.put,running,pure,Except.pure]

theorem route_dispatch_of_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (value : BitVec 32)
    (pc : s.pc=28) (running : s.status=.running)
    (he : s.registers 16=some (.bits 32 (expertWord p thread)))
    (hr : s.registers 17=some (.bits 32 value))
    (reached : runState p profile thread O 28=s) :
    runState p profile thread O 31=afterRouteDispatch p thread s value := by
  have moved:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 28
    s (afterRouteAccumulator s)
    (.scalar (.move (.float .f32) 100 (.immediate (.real .f32 0)))) reached running
    (by rw [pc];exact accumulator_source_fetch) (actual_accumulator p profile thread O s)
  have compared:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 29
    (afterRouteAccumulator s) (afterRouteCompare p thread s value)
    (.scalar (.compare .ne (.unsigned .w32) 2 none (.register 17) (.register 16) none))
    moved running (by change program[s.pc+1]?=_;rw [pc];exact route_compare_source_fetch)
    (actual_route_compare p profile thread O s value he hr)
  change runState p profile thread O 30=_ at compared
  change MachineState.tick program (geometry p) thread profile (memory p) O
    (runState p profile thread O 30)=_
  rw [compared]
  have status : (afterRouteCompare p thread s value).status=.running:=running
  have pcAt : (afterRouteCompare p thread s value).pc=30:=by change s.pc+1+1=30;omega
  simp only [MachineState.tick,status,pcAt,route_branch_source_fetch]
  exact actual_route_branch p profile thread O s value running

theorem complete_route_read (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (s : MachineState)
    (complete : (runState p profile thread O steps).status=.exited)
    (reached : runState p profile thread O 27=s) (pc : s.pc=27) (running : s.status=.running) :
    ∃ (raw : BitVec 64) (value : BitVec 32) (access : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread routeLoad.address=.ok raw ∧
      O s.query=.scalar (.bits 32 value) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
        (encodeInteger .w32 value) 4=.ok access ∧
      runState p profile thread O 28=routeResult p thread s value access := by
  have active : (runState p profile thread O 27).status=.running:=by rw [reached];exact running
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p) O steps 27 complete active
  have fetch : program[(runState p profile thread O 27).pc]?=some ⟨none,.load routeLoad⟩:=by
    rw [reached,pc]
    exact route_source_fetch
  obtain ⟨next,success,runNext⟩:=MachineState.run_unconditional_load_success_of_exit program (geometry p) thread
    profile (memory p) O steps 27 routeLoad complete before active fetch
  change (runState p profile thread O 27).evalLoad (geometry p) thread (memory p) O routeLoad=.ok next at success
  rw [reached] at success
  obtain ⟨raw,value,access,pointer,answer,actual,normal⟩:=successful_route_load p thread s next O success
  exact ⟨raw,value,access,pointer,answer,actual,runNext.trans normal⟩

#print axioms accumulator_source_fetch
#print axioms route_compare_source_fetch
#print axioms route_branch_source_fetch
#print axioms actual_accumulator
#print axioms actual_route_compare
#print axioms actual_route_branch
#print axioms route_dispatch_of_prefix
#print axioms complete_route_read
end MoEExperts
