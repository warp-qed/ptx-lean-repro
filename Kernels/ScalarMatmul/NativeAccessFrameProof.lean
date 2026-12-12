import Kernels.ScalarMatmul.NativeGraphSourceFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem complete_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (data : ThreadData)
      (history : List IterationData) (write : MemoryAccess SymbolicByte),
      data.Valid p thread (e.execution.oracle thread) ∧ data.LaunchArguments p ∧
      data.outcome=.active history write ∧ e.execution.finalState thread=data.finalState p thread ∧
      (e.toGraph rf co sc).event? id=some (outputEvent p thread (34+9*data.parameters.k.toNat) write) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (data.parameters.finalAddress p thread) ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩
        4=.ok write ∧ write.atPhysical larger.layout byte value := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical larger.layout byte value at hphysical
  rcases complete_event_memory_cases p profile initial a b pre larger extension e complete rf co sc id op hm with
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,data,hd,ho,hfinal,history,write,hout,hkind⟩ | ⟨site,hs,rfl,he⟩
  · cases hw
  · rcases hkind with hread | ⟨rfl,he⟩
    · obtain ⟨point,raw,x,read,haccess,rfl,he⟩:=hread
      cases hw
    · have heq : access=write := (Option.some.inj hw).symm
      subst access
      have valid:=hd
      simp only [ThreadData.Valid,hout] at valid
      obtain ⟨hrow,hcol,hlen,hhistory,hwrite⟩:=valid
      exact ⟨thread,data,history,write,hd,ho,hout,hfinal,he,hwrite,hphysical⟩
  · cases hw

theorem complete_parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨3,offset⟩ value := by
  intro hw
  obtain ⟨thread,data,history,write,hd,ho,hout,hfinal,he,hwrite,hphysical⟩:=
    complete_write_global_access p profile initial a b pre larger extension e complete rf co sc id ⟨3,offset⟩ value hw
  have hshape:=actual_global4_shape p thread _ (historyAccumulator history) write hwrite
  have original := (extension.memoryAccess_physical_iff ((geometry p).threadId thread) .global
    (data.parameters.finalAddress p thread) ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩
    4 write hwrite ⟨3,offset⟩ value).mpr hphysical
  obtain ⟨address,hvalue,hlayout⟩:=original
  have hc : write.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have hs : address.space=.global p.launch.device := hc.1.trans hshape.1
  exact global_byte_not_parameter p address ⟨3,offset⟩ hs hlayout rfl

theorem complete_parameter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨3,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact complete_parameter_unwritten p profile initial a b pre larger extension e complete rf co sc offset w v hw
  · exact complete_parameter_unwritten p profile initial a b pre larger extension e complete rf co sc offset w v hw

#print axioms complete_write_global_access
#print axioms complete_parameter_unwritten
#print axioms complete_parameter_untainted


end
end ScalarMatmul.NativeFrame
