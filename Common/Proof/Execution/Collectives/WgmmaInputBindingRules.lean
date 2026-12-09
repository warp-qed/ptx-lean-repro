import Common.Proof.Execution.Collectives.WgmmaSharedReadRules
import Common.PTX.MemoryModel.Protocols.WgmmaProtocolCore
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

namespace MachineState
/-- Actual shared operand payload and address, derived from the retained
memory constructor. Address resolution is an explicit actual fact, not an
assumed input value, global consistency law or fixed address-width choice. -/
theorem wgmmaSharedRead_fixed_address_sound
    (environment : MemoryEnvironment) (issuer : ThreadId) (oracle : Oracle) (query : Nat)
    (format : FloatFormat) (descriptor : WgmmaDescriptor) (transpose : Bool) (mn k : Nat)
    (access : MemoryAccess SymbolicByte) (value : ℝ)
    (success : wgmmaSharedRead environment issuer oracle query format descriptor transpose mn k=.ok (access,value))
    (resolved : environment.addressing.resolve issuer .sharedCTA
      (wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose) mn k)=
      some ⟨.shared issuer.cta,wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose) mn k⟩) :
    access.footprint.space=.shared issuer.cta ∧
    access.footprint.base=wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose) mn k ∧
    ∃ size : access.footprint.size=format.bytes,
      ∀ i : Fin format.bytes,access.payload (i.cast size.symm)=realBytes format value i:=by
  have made:=wgmmaSharedRead_actual_access environment issuer oracle query format descriptor transpose mn k access value success
  obtain ⟨address,resolve,space,base,size,payload,rest⟩:=
    makeMemoryAccess_sound environment issuer .sharedCTA _ ⟨format.bytes,format.bytes_positive,realBytes format value⟩
      format.bytes access made
  have addressEq:=Option.some.inj (resolve.symm.trans resolved)
  refine ⟨by simpa only [addressEq] using space,by simpa only [addressEq] using base,size,?_⟩
  intro i
  have actual:=access.payload_apply_of_heq (realBytes format value) size payload (i.cast size.symm)
  have castEq : (i.cast size.symm).cast size=i:=by apply Fin.ext;rfl
  rw [castEq] at actual
  exact actual
end MachineState

namespace ExecutionGraph
/-- A concrete memory event with the actual operand footprint and payload
satisfies the ORIGINAL input binding predicate. No expected matrix value is
introduced; the value is the scalar recorded by that successful load. -/
theorem wgmmaInputRead_of_event (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (slot : Nat) (address : BitVec 64) (format : FloatFormat) (value : ℝ)
    (access : MemoryAccess SymbolicByte)
    (found : graph.event? id=some (MachineState.wgmmaReadEvent point.thread point.instruction slot access))
    (space : access.footprint.space=.shared point.thread.cta) (base : access.footprint.base=address)
    (size : access.footprint.size=format.bytes)
    (payload : ∀ i : Fin format.bytes,access.payload (i.cast size.symm)=realBytes format value i) :
    graph.wgmmaInputRead point slot address format value id:=by
  let operation : MemoryOperation SymbolicByte:=
    ⟨.gpuThread point.thread,.load,⟨.weak,none,.async⟩,some access,none⟩
  refine ⟨_,operation,access,found,rfl,?_,rfl,rfl,rfl,rfl,rfl,space,base,size,payload⟩
  simp [ExecutionGraph.memory?,found,Event.memory?,MachineState.wgmmaReadEvent,operation]
end ExecutionGraph

#print axioms MachineState.wgmmaSharedRead_fixed_address_sound
#print axioms ExecutionGraph.wgmmaInputRead_of_event
end PTX.Model
