import Common.PTX
namespace ParameterGuardComponentAudit
open PTX.Model
def t0 : ThreadId := ⟨⟨⟨0,0,0⟩,0⟩,0,⟨0,by decide⟩⟩
def t1 : ThreadId := ⟨⟨⟨0,0,1⟩,1⟩,0,⟨0,by decide⟩⟩
def parameter : MemoryAccess Nat := ⟨⟨.kernelParam 0 0,0,8,by decide,by decide⟩,fun _=>0⟩
def input : MemoryAccess Nat := ⟨⟨.global 0,0,8,by decide,by decide⟩,fun _=>0⟩
def output : MemoryAccess Nat := ⟨⟨.global 0,0,4,by decide,by decide⟩,fun _=>1⟩
def readParameter : MemoryOperation Nat := ⟨.gpuThread t0,.load,⟨.weak,none,.generic⟩,some parameter,none⟩
def readGlobal : MemoryOperation Nat := ⟨.gpuThread t0,.load,⟨.weak,none,.generic⟩,some input,none⟩
def writeGlobal : MemoryOperation Nat := ⟨.gpuThread t1,.store,⟨.weak,none,.generic⟩,none,some output⟩
def layout (address : ByteAddress) : Option PhysicalByte :=
  match address.space with
  | .kernelParam 0 0=>some ⟨0,address.offset.toNat⟩
  | .global 0=>some ⟨1,address.offset.toNat⟩
  | _=>none
def graph : ByteGraph Nat :=
  ⟨layout,fun byte=>if byte.allocation=0 then 16 else 0,
   fun id=>match id with | 0=>some readParameter | 1=>some readGlobal | 2=>some writeGlobal | _=>none,
   fun _ _ _=>False,fun _ _ _=>False⟩
def po : Rel Nat := fun a b=>a=0 ∧ b=1
def cause : PhysicalByte → Rel Nat := fun _ _ _=>False

theorem global_read : graph.reads 1 ⟨1,0⟩ 0 := by
  refine ⟨readGlobal,rfl,input,rfl,input.footprint.byteAt ⟨0,by decide⟩,
    MemoryAccess.atAddress_byteAt input ⟨0,by decide⟩,rfl⟩
theorem global_write : graph.writes 2 ⟨1,0⟩ 1 := by
  refine ⟨writeGlobal,rfl,output,rfl,output.footprint.byteAt ⟨0,by decide⟩,
    MemoryAccess.atAddress_byteAt output ⟨0,by decide⟩,rfl⟩
theorem overlap : graph.virtualOverlap 1 2 := by
  refine ⟨readGlobal,writeGlobal,input,output,rfl,rfl,Or.inl rfl,Or.inr rfl,
    ⟨⟨.global 0,0⟩,?_,?_⟩⟩ <;> decide
theorem not_strong : ¬graph.strong po 1 2 := by
  rintro ⟨a,b,ha,hb,hstrong⟩
  have hea : a=readGlobal:=Option.some.inj ha.symm
  have heb : b=writeGlobal:=Option.some.inj hb.symm
  subst a;subst b
  have h:=hstrong.2.2 input output (Or.inl rfl) (Or.inr rfl)
  have bad : (8:Nat)=4:=h.2.2
  cases bad
theorem mixed_race : graph.dataRace po cause 1 2 :=
  ⟨⟨1,0⟩,⟨by decide,overlap,Or.inr ⟨⟨0,global_read⟩,⟨1,global_write⟩⟩⟩,
    id,id,not_strong⟩
theorem nonuniform : ¬graph.uniformSize 1 2 := by
  intro h
  have bad : (8:Nat)=4:=(h readGlobal writeGlobal input output rfl rfl
    (Or.inl rfl) (Or.inr rfl)).2.2
  cases bad
theorem no_mixed_fails : ¬graph.noMixedSizeRace po cause :=
  fun h=>nonuniform (h 1 2 mixed_race)
theorem guarded_memory_laws_hold : graph.MemoryAxioms po cause := by
  intro h
  exact False.elim (no_mixed_fails h)
theorem incorrect_parameter_read : graph.reads 0 ⟨0,0⟩ 0 := by
  refine ⟨readParameter,rfl,parameter,rfl,parameter.footprint.byteAt ⟨0,by decide⟩,
    MemoryAccess.atAddress_byteAt parameter ⟨0,by decide⟩,rfl⟩
theorem parameter_initial_differs : graph.initial ⟨0,0⟩≠(0:Nat) := by decide

/-- Component diagnostic only. This graph is not asserted to be an actual
interpreter-generated complete Consistent kernel execution. -/
theorem guarded_axioms_do_not_force_parameter_value :
    graph.MemoryAxioms po cause ∧ graph.reads 0 ⟨0,0⟩ 0 ∧ graph.initial ⟨0,0⟩≠0 :=
  ⟨guarded_memory_laws_hold,incorrect_parameter_read,parameter_initial_differs⟩
#print axioms guarded_axioms_do_not_force_parameter_value

theorem parameter_byte_has_no_write : ∀ write written,¬graph.writes write ⟨0,0⟩ written := by
  intro write written h
  obtain ⟨operation,hop,access,hw,address,haddr,hlayout⟩:=h
  have hoperation : operation=writeGlobal := by
    cases write with
    | zero=>
      have he : operation=readParameter:=Option.some.inj hop.symm
      subst operation
      cases hw
    | succ write=>
      cases write with
      | zero=>
        have he : operation=readGlobal:=Option.some.inj hop.symm
        subst operation
        cases hw
      | succ write=>
        cases write with
        | zero=>exact Option.some.inj hop.symm
        | succ write=>cases hop
  subst operation
  have haccess : access=output:=Option.some.inj hw.symm
  subst access
  have hc : output.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at haddr
  have hs : address.space=.global 0:=hc.1
  have bad : (some (⟨1,address.offset.toNat⟩ : PhysicalByte))=some ⟨0,0⟩ := by
    simpa only [graph,layout,hs] using hlayout
  cases bad
#print axioms parameter_byte_has_no_write

end ParameterGuardComponentAudit
