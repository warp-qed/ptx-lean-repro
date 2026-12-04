import Kernels.HopperMatmul.InputReadonlyProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def tensorMapBuffer (role : Fin 2) : Buffer:=if role.val=0 then .mapA else .mapB
def originalTensorMap (p : Params) (role : Fin 2) : TensorMap2D:=if role.val=0 then aMap p else bMap p

/-- Recover the map of a real descriptor-read event from the original
initialized map storage. Both the memory-law boundary and the actual event
lookup remain explicit; the map is a conclusion, not an Oracle policy. -/
theorem tensor_map_of_actual_read_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (state : MachineState) (spec : Tma2DInstruction)
    (map : TensorMap2D) (event : Event SymbolicByte)
    (actual : state.tensorMapRead (geometry p) thread (memory p) spec map=.ok event)
    (role : Fin 2)
    (pointer : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.pointer (tensorMapBuffer role)))
    (id : Nat) (found : (w.graph e).event? id=some event) :
    map=originalTensorMap p role := by
  obtain ⟨raw,access,rawRead,made,eventEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p) spec map event actual
  have rawEq:=Except.ok.inj (rawRead.symm.trans pointer)
  subst raw
  obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,payloadEq,positive,rawAligned,aligned,matching,allocated⟩:=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId thread) .generic _ _ 64 access made
  change access.footprint.size=128 at sizeEq
  let i : Fin access.footprint.size:=⟨0,by rw [sizeEq];decide⟩
  have byteAddress:=matching i
  simp only [memory,AddressModel.resolve,AddressModel.matchingWindows,List.filter_nil,
    AddressWidths.forSpace,truncate64,AddressModel.directTarget,geometry,LaunchGeometry.threadId,
    ] at byteAddress
  change some (⟨.global p.launch.device,p.pointer (tensorMapBuffer role)+0⟩ : ByteAddress)=some (access.footprint.byteAt i) at byteAddress
  have actualAddress : access.footprint.byteAt i=
      ⟨.global p.launch.device,p.pointer (tensorMapBuffer role)⟩:=by
    simpa using (Option.some.inj byteAddress).symm
  have bound : 0<p.byteLength (tensorMapBuffer role):=by fin_cases role <;> norm_num [Params.byteLength,tensorMapBuffer]
  have layout : (memory p).layout (access.footprint.byteAt i)=
      some ⟨(tensorMapBuffer role).allocation,0⟩:=by
    rw [actualAddress]
    have expected:=pre_buffer_byte_layout p initial a b pre (tensorMapBuffer role) 0 bound
    change (memory p).layout ⟨.global p.launch.device,p.pointer (tensorMapBuffer role)+0⟩=_ at expected
    simpa using expected
  have payload : access.payload i=.tensorMapFragment map ⟨0,by decide⟩:=by
    have equal:=access.payload_apply_of_heq (fun j : Fin 128=>.tensorMapFragment map j) sizeEq payloadEq i
    exact equal
  have read : (w.graph e).toByteGraph.reads id ⟨(tensorMapBuffer role).allocation,0⟩
      (.tensorMapFragment map ⟨0,by decide⟩):=by
    refine ⟨⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.tensormap⟩,some access,none⟩,
      ?_,access,rfl,access.footprint.byteAt i,?_,layout⟩
    · change ((w.graph e).event? id).bind Event.memory?=_
      rw [found,eventEq]
      rfl
    · rw [access.atAddress_byteAt,payload]
  have notOutput : (tensorMapBuffer role).allocation≠2:=by fin_cases role <;> decide
  have notShared : (tensorMapBuffer role).allocation≠6:=by fin_cases role <;> decide
  have bytes:=ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨(tensorMapBuffer role).allocation,0⟩ (.tensorMapFragment map ⟨0,by decide⟩)
    read (input_untainted_of_enabled_laws p profile initial a b pre e admission complete w laws
      _ notOutput notShared id)
    (fun write written=>input_unwritten_of_enabled_laws p profile initial a b pre e admission complete w laws
      _ notOutput notShared write written)
  have initialized : initial ⟨(tensorMapBuffer role).allocation,0⟩=
      .tensorMapFragment (originalTensorMap p role) ⟨0,by decide⟩:=by
    fin_cases role
    · exact pre.tensorMapA 0
    · exact pre.tensorMapB 0
  change .tensorMapFragment map ⟨0,by decide⟩=initial ⟨(tensorMapBuffer role).allocation,0⟩ at bytes
  rw [initialized] at bytes
  exact (SymbolicByte.tensorMapFragment.inj bytes).1

#print axioms tensor_map_of_actual_read_of_enabled_laws
end HopperMatmul
