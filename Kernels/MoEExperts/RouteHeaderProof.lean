import Common.Proof.Execution.Memory.OrdinaryLoadCursorRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Kernels.MoEExperts.DotLoopControlProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def expertZero (p : Params) (thread : ThreadCoord (geometry p)) : Bool :=
  integerCompare .eq false (expertWord p thread) 0
def selectedWeight (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  if expertZero p thread then p.arena.pointer 4 else p.arena.pointer 5
def selectedOutput (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  if expertZero p thread then p.arena.pointer 6 else p.arena.pointer 7
def routeOffset (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  integerWideProduct false (rowWord p thread) 4
def headerDst (i : Fin 5) : Register :=
  match i.val with | 0=>1 | 1=>45 | 2=>46 | 3=>47 | _=>48
def headerValue (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 5) : Scalar :=
  match i.val with
  | 0=>.predicate (expertZero p thread)
  | 1=>.bits 64 (selectedWeight p thread)
  | 2=>.bits 64 (selectedOutput p thread)
  | 3=>.bits 64 (routeOffset p thread)
  | _=>.bits 64 (p.arena.pointer 2+routeOffset p thread)
def headerOpcode (i : Fin 5) : ScalarOpcode :=
  match i.val with
  | 0=>.compare .eq (.unsigned .w32) 1 none (.register 16) (.immediate (.bits 32 0)) none
  | 1=>.select (.unsigned .w64) 45 (.register 41) (.register 42) ⟨1,false⟩
  | 2=>.select (.unsigned .w64) 46 (.register 43) (.register 44) ⟨1,false⟩
  | 3=>.product .wide false .w32 47 (.register 15) (.immediate (.bits 32 4))
  | _=>.integerBinary .add false .w64 48 (.register 39) (.register 47)
def headerPrefix (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=headerPrefix p thread s count
    if bound : count<5 then previous.advance.write (headerDst ⟨count,bound⟩) (headerValue p thread ⟨count,bound⟩)
    else previous

theorem header_source_fetch (i : Fin 5) :
    program[22+i.val]?=some ⟨none,.scalar (headerOpcode i)⟩:=by
  fin_cases i <;> rfl

theorem actual_header_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (i : Fin 5)
    (he : s.registers 16=some (.bits 32 (expertWord p thread)))
    (hr : s.registers 15=some (.bits 32 (rowWord p thread)))
    (hroute : s.registers 39=some (.bits 64 (p.arena.pointer 2)))
    (hw0 : s.registers 41=some (.bits 64 (p.arena.pointer 4)))
    (hw1 : s.registers 42=some (.bits 64 (p.arena.pointer 5)))
    (he0 : s.registers 43=some (.bits 64 (p.arena.pointer 6)))
    (he1 : s.registers 44=some (.bits 64 (p.arena.pointer 7))) :
    (headerPrefix p thread s i.val).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (headerOpcode i))=.ok (headerPrefix p thread s (i.val+1)) := by
  fin_cases i <;> cases zero : expertZero p thread <;>
    simp [headerPrefix,headerOpcode,headerValue,headerDst,selectedWeight,selectedOutput,routeOffset,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
      MachineState.predicate,MachineState.requireLoadType,MachineState.requireType,MachineState.requireMoveType,
      MachineState.moveTypeAccepts,ScalarType.acceptsRegister,ScalarType.accepts,
      MachineState.write,MachineState.advance,PTX.put,MachineState.productWidth,MachineState.productBits,
      IntegerWidth.bits,combinePredicates,he,hr,hroute,hw0,hw1,he0,he1,zero,
      pure,Except.pure,bind,Except.bind]
  all_goals try rfl
  all_goals change PTX.put s.registers 1 (some (Scalar.predicate (expertZero p thread)))=_
  all_goals rw [zero]

theorem header_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (count : Nat) (bound : count≤5) :
    (headerPrefix p thread s count).pc=s.pc+count ∧
    (headerPrefix p thread s count).status=s.status ∧
    (headerPrefix p thread s count).query=s.query ∧
    (headerPrefix p thread s count).instruction=s.instruction+count ∧
    (headerPrefix p thread s count).events=s.events := by
  induction count with
  | zero=>simp [headerPrefix]
  | succ count ih=>
    obtain ⟨hpc,hs,hq,hi,he⟩:=ih (by omega)
    have lt : count<5:=by omega
    simp only [headerPrefix,lt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

def routeLoad : ScalarLoad :=
  ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,17,⟨.register 48,0⟩⟩
def routeResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte) : MachineState :=
  ({(s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩).advance
      with query:=s.query+1}).write 17 (.bits 32 value)

theorem route_source_fetch : program[27]?=some ⟨none,.load routeLoad⟩:=rfl

theorem successful_route_load (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (O : Oracle)
    (success : s.evalLoad (geometry p) thread (memory p) O routeLoad=.ok next) :
    ∃ (raw : BitVec 64) (value : BitVec 32) (access : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread routeLoad.address=.ok raw ∧
      O s.query=.scalar (.bits 32 value) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
        (encodeInteger .w32 value) 4=.ok access ∧ next=routeResult p thread s value access := by
  obtain ⟨raw,value,encoded,access,hr,ho,ht,he,hwide,hproxy,haccess,hsem,hwf,hn⟩:=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory p) O routeLoad success
  have oracleRead:=MachineState.readLoadValue_oracle_of_nonparam
    (memory p) ((geometry p).threadId thread) O s.query (routeLoad).space raw
    (routeLoad).type value (by decide) (by first | rfl | cases input <;> rfl) ho
  obtain ⟨value,rfl⟩:=unsigned32_shape value ht
  change some (encodeInteger .w32 value)=some encoded at he
  cases he
  have cursor:=MachineState.loadNextQuery_of_ordinary s (geometry p) thread (memory p)
    routeLoad raw (by decide) hr (by rfl)
  rw [cursor] at hn
  exact ⟨raw,value,access,hr,oracleRead,haccess,hn⟩

#print axioms header_source_fetch
#print axioms actual_header_step
#print axioms header_frame
#print axioms route_source_fetch
#print axioms successful_route_load
end MoEExperts
