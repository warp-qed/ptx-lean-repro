import Kernels.AmpereTiledMatmul.WitnessOutputUniqueProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem ranked_C_observer_source (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (i : Fin 4) (current read : Nat) (event : Event SymbolicByte)
    (launch : LaunchId) (address : ByteAddress) (byte : PhysicalByte) (value : SymbolicByte)
    (currentHere : (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).event? current=some
      ⟨.program ⟨(geometry p).threadId c.thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
        .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,
          none,some (outputAccess p c (finalAccumulator p c) i)⟩⟩)
    (written : (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).toByteGraph.writes current byte value)
    (output : byte.allocation=2)
    (found : (rankedGraph p (observed p profile c.initial c.a c.b c.pre)).event? read=some event)
    (origin : event.origin=.observer launch address) :
    rankedSelectedSource p (observed p profile c.initial c.a c.b c.pre) byte read=.event current := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=rankedGraph p e
  let w:=rankedWitness p e
  have point:=program_point_of_origin g current _ _ currentHere rfl
  have currentKey:=witness_key_program p e (rankedRf p e) (rankedCo p e) (fun _ _=>False) current _ point
  have observerKey:=witness_key_observer p e (rankedRf p e) (rankedCo p e) (fun _ _=>False)
    read event launch address found origin
  have before : witnessEventKey p e current<witnessEventKey p e read:=by
    rw [currentKey,observerKey]
    apply key_block_strict e.events.length current read _ _ (event_id_bound g current _ currentHere)
    have within:=i.isLt
    change 16*(92+15*(p.k.toNat/16)+i.val+1)+0<16*(99+15*(p.k.toNat/16))
    omega
  have eligible:=ranked_write_eligible p e byte read current ⟨value,written⟩ before
  cases chosen : rankedSelectedSource p e byte read with
  | initial=>exact False.elim (ranked_initial_no_eligible p e byte read chosen current eligible)
  | event other=>
    have actual:=ranked_selected_event_eligible p e byte read other chosen
    obtain ⟨_,⟨otherValue,otherWrite⟩,_⟩:=(eligible_writes_spec p e byte read other).mp actual
    have same:=actual_C_write_unique p profile c i w current other byte value otherValue
      currentHere written otherWrite output
    exact congrArg WriteSource.event same

#print axioms ranked_C_observer_source
end AmpereTiledMatmul.Witness
