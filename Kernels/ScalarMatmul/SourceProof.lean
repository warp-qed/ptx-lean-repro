import Kernels.ScalarMatmul.Kernel
import Kernels.ScalarMatmul.Ptx

namespace ScalarMatmul
open PTX.Model

theorem initialFor_parameter (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (other : InitialMemory) (i : Fin 36) :
    initialFor p a b other ⟨3,i.val⟩=parameterByte p i := by
  simp [initialFor,i.isLt]

theorem initialFor_inputA (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (other : InitialMemory)
    (i : Fin (4*(p.m.toNat*p.k.toNat))) :
    initialFor p a b other ⟨0,i.val⟩=matrixByte p.m.toNat p.k.toNat a i := by
  simp [initialFor,i.isLt]

theorem initialFor_inputB (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (other : InitialMemory)
    (i : Fin (4*(p.k.toNat*p.n.toNat))) :
    initialFor p a b other ⟨1,i.val⟩=matrixByte p.k.toNat p.n.toNat b i := by
  simp [initialFor,i.isLt]

#print axioms initialFor_parameter
#print axioms initialFor_inputA
#print axioms initialFor_inputB

theorem initialFor_pre (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (other : InitialMemory)
    (hg : (geometry p).structuralValidity)
    (hr : p.m.toNat≤p.gridRows*p.blockRows)
    (hc : p.n.toNat≤p.gridCols*p.blockCols)
    (hrw : p.gridRows*p.blockRows≤2^32)
    (hcw : p.gridCols*p.blockCols≤2^32)
    (haligned : ∀ buffer,0<p.elements buffer → (p.pointer buffer).toNat%4=0)
    (hwrap : ∀ buffer,(p.pointer buffer).toNat+4*p.elements buffer≤2^64)
    (hdisjoint : ∀ first second,first≠second →
      p.elements first=0 ∨ p.elements second=0 ∨
      (p.pointer first).toNat+4*p.elements first≤(p.pointer second).toNat ∨
      (p.pointer second).toNat+4*p.elements second≤(p.pointer first).toNat) :
    Pre p (initialFor p a b other) a b :=
  ⟨hg,hr,hc,hrw,hcw,haligned,hwrap,hdisjoint,
    initialFor_parameter p a b other,initialFor_inputA p a b other,initialFor_inputB p a b other⟩

theorem pre_satisfiable (a : Matrix 2 2) (b : Matrix 2 3) :
    ∃ initial,Pre demoParams initial a b := by
  refine ⟨initialFor demoParams a b (fun _ => .bits 0),?_⟩
  apply initialFor_pre
  · simp [geometry,demoParams,LaunchGeometry.structuralValidity]
  · decide
  · decide
  · decide
  · decide
  · intro buffer;cases buffer <;> decide
  · intro buffer;cases buffer <;> decide
  · intro first second different
    cases first <;> cases second <;> first | contradiction | decide

theorem zero_inner_pre_satisfiable (a : Matrix 2 0) (b : Matrix 0 3) :
    ∃ initial,Pre zeroInnerParams initial a b := by
  refine ⟨initialFor zeroInnerParams a b (fun _ => .bits 0),?_⟩
  apply initialFor_pre
  · simp [geometry,zeroInnerParams,demoParams,LaunchGeometry.structuralValidity]
  · decide
  · decide
  · decide
  · decide
  · intro buffer;cases buffer <;> decide
  · intro buffer;cases buffer <;> decide
  · intro first second different
    cases first <;> cases second <;> first | contradiction | decide

theorem row_lt_launch (p : Params) (thread : ThreadCoord (geometry p)) :
    row p thread<p.gridRows*p.blockRows := by
  have ht : thread.localThread.y.val<p.blockRows := thread.localThread.y.isLt
  have hb : thread.block.y.val<p.gridRows := thread.block.y.isLt
  calc
    row p thread=thread.block.y.val*p.blockRows+thread.localThread.y.val := rfl
    _<thread.block.y.val*p.blockRows+p.blockRows := Nat.add_lt_add_left ht _
    _=(thread.block.y.val+1)*p.blockRows := (Nat.succ_mul _ _).symm
    _≤p.gridRows*p.blockRows := Nat.mul_le_mul_right p.blockRows hb

theorem col_lt_launch (p : Params) (thread : ThreadCoord (geometry p)) :
    col p thread<p.gridCols*p.blockCols := by
  have ht : thread.localThread.x.val<p.blockCols := thread.localThread.x.isLt
  have hb : thread.block.x.val<p.gridCols := thread.block.x.isLt
  calc
    col p thread=thread.block.x.val*p.blockCols+thread.localThread.x.val := rfl
    _<thread.block.x.val*p.blockCols+p.blockCols := Nat.add_lt_add_left ht _
    _=(thread.block.x.val+1)*p.blockCols := (Nat.succ_mul _ _).symm
    _≤p.gridCols*p.blockCols := Nat.mul_le_mul_right p.blockCols hb

theorem row_word_no_wrap (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.gridRows*p.blockRows≤2^32) :
    ((BitVec.ofNat 32 thread.block.y.val*BitVec.ofNat 32 p.blockRows)+
      BitVec.ofNat 32 thread.localThread.y.val).toNat=row p thread := by
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (row_lt_launch p thread) hbound)

theorem col_word_no_wrap (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.gridCols*p.blockCols≤2^32) :
    ((BitVec.ofNat 32 thread.block.x.val*BitVec.ofNat 32 p.blockCols)+
      BitVec.ofNat 32 thread.localThread.x.val).toNat=col p thread := by
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (col_lt_launch p thread) hbound)

theorem output_thread_row (p : Params) (hrp : 0<p.blockRows) (hcp : 0<p.blockCols)
    (hr : p.m.toNat≤p.gridRows*p.blockRows) (hc : p.n.toNat≤p.gridCols*p.blockCols)
    (r : Fin p.m.toNat) (c : Fin p.n.toNat) :
    row p (outputThread p hrp hcp hr hc r c)=r.val := by
  change (r.val/p.blockRows)*p.blockRows+r.val%p.blockRows=r.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div r.val p.blockRows

theorem output_thread_col (p : Params) (hrp : 0<p.blockRows) (hcp : 0<p.blockCols)
    (hr : p.m.toNat≤p.gridRows*p.blockRows) (hc : p.n.toNat≤p.gridCols*p.blockCols)
    (r : Fin p.m.toNat) (c : Fin p.n.toNat) :
    col p (outputThread p hrp hcp hr hc r c)=c.val := by
  change (c.val/p.blockCols)*p.blockCols+c.val%p.blockCols=c.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div c.val p.blockCols

#print axioms initialFor_pre
#print axioms pre_satisfiable
#print axioms zero_inner_pre_satisfiable
#print axioms row_lt_launch
#print axioms col_lt_launch
#print axioms row_word_no_wrap
#print axioms col_word_no_wrap
#print axioms output_thread_row
#print axioms output_thread_col


theorem coordinates_injective (p : Params) :
    Function.Injective (fun thread : ThreadCoord (geometry p) => (row p thread,col p thread)) := by
  intro first second h
  have hfx : first.localThread.x.val<p.blockCols := first.localThread.x.isLt
  have hsx : second.localThread.x.val<p.blockCols := second.localThread.x.isLt
  have hfy : first.localThread.y.val<p.blockRows := first.localThread.y.isLt
  have hsy : second.localThread.y.val<p.blockRows := second.localThread.y.isLt
  have hr := congrArg Prod.fst h
  have hc := congrArg Prod.snd h
  have hx : first.localThread.x.val=second.localThread.x.val := by
    have hm := congrArg (fun n => n%p.blockCols) hc
    simpa [col,Nat.add_mod,Nat.mod_eq_of_lt hfx,
      Nat.mod_eq_of_lt hsx] using hm
  have hy : first.localThread.y.val=second.localThread.y.val := by
    have hm := congrArg (fun n => n%p.blockRows) hr
    simpa [row,Nat.add_mod,Nat.mod_eq_of_lt hfy,
      Nat.mod_eq_of_lt hsy] using hm
  have hbx : first.block.x.val=second.block.x.val := by
    apply Nat.mul_right_cancel (Nat.zero_lt_of_lt first.localThread.x.isLt)
    change first.block.x.val*p.blockCols=second.block.x.val*p.blockCols
    change col p first=col p second at hc
    unfold col at hc
    omega
  have hby : first.block.y.val=second.block.y.val := by
    apply Nat.mul_right_cancel (Nat.zero_lt_of_lt first.localThread.y.isLt)
    change first.block.y.val*p.blockRows=second.block.y.val*p.blockRows
    change row p first=row p second at hr
    unfold row at hr
    omega
  have coord_eq {x y : Nat} (a b : Coord3 ⟨x,y,1⟩) (hx : a.x=b.x) (hy : a.y=b.y) :
      a=b := by
    cases a with
    | mk ax ay az =>
      cases b with
      | mk bx byCoord bz =>
        cases hx;cases hy
        have hz : az=bz := Subsingleton.elim _ _
        cases hz;rfl
  have hb : first.block=second.block := coord_eq _ _ (Fin.ext hbx) (Fin.ext hby)
  have hl : first.localThread=second.localThread := coord_eq _ _ (Fin.ext hx) (Fin.ext hy)
  cases first;cases second;cases hb;cases hl;rfl

theorem matrix_byte_at_cell (rows cols : Nat) (matrix : Matrix rows cols)
    (r : Fin rows) (c : Fin cols) (j : Fin 4)
    (h : 4*(r.val*cols+c.val)+j.val<4*(rows*cols)) :
    matrixByte rows cols matrix ⟨4*(r.val*cols+c.val)+j.val,h⟩ =
      realBytes .f32 (matrix r c) j := by
  have hcell : (4*(r.val*cols+c.val)+j.val)/4=r.val*cols+c.val := by omega
  have hj : (4*(r.val*cols+c.val)+j.val)%4=j.val := by omega
  have hcols : 0<cols := Nat.zero_lt_of_lt c.isLt
  have hrow : (r.val*cols+c.val)/cols=r.val := by
    simpa only [Nat.mul_comm cols r.val,Nat.div_eq_of_lt c.isLt,Nat.add_zero]
      using Nat.mul_add_div hcols r.val c.val
  have hcol : (r.val*cols+c.val)%cols=c.val := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt c.isLt]
  simp only [matrixByte,hcell,hrow,hcol,hj]
  rfl

#print axioms coordinates_injective
#print axioms matrix_byte_at_cell


theorem partial_product_zero (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (r : Fin p.m.toNat) (c : Fin p.n.toNat) :
    partialProduct p a b r c 0=0 := by simp [partialProduct]

theorem partial_product_step (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (r : Fin p.m.toNat) (c : Fin p.n.toNat)
    (j : Nat) (hj : j<p.k.toNat) :
    partialProduct p a b r c (j+1)=
      a r ⟨j,hj⟩*b ⟨j,hj⟩ c+partialProduct p a b r c j := by
  simp only [partialProduct,Finset.sum_range_succ,dite_eq_left hj]
  ring

theorem partial_product_final (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (r : Fin p.m.toNat) (c : Fin p.n.toNat) :
    partialProduct p a b r c p.k.toNat=product p a b r c := by
  classical
  simpa [partialProduct,product] using
    (Finset.sum_fin_eq_sum_range (fun i : Fin p.k.toNat => a r i*b i c)).symm

theorem zero_inner_product (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (r : Fin p.m.toNat) (c : Fin p.n.toNat)
    (hk : p.k.toNat=0) :
    product p a b r c=0 := by
  rw [←partial_product_final,hk]
  exact partial_product_zero p a b r c

#print axioms partial_product_zero
#print axioms partial_product_step
#print axioms partial_product_final
#print axioms zero_inner_product


theorem source_program :
    PTX.Model.Source.decodeFlatEntryBody Kernels.ScalarMatmul.Source.sourceFunction0 parameterSymbols =
      .ok program := by
  let env : PTX.Model.Source.OperandEnvironment :=
    ⟨[⟨"%p".toList,0,1⟩,⟨"%r".toList,9,32⟩,
      ⟨"%rd".toList,8,64⟩,⟨"%f".toList,3,32⟩],parameterSymbols⟩
  have zero : PTX.Model.Source.hexadecimalRealLiteral .f32 "0f00000000"=.ok (0:ℚ) := by
    change PTX.Model.Source.finiteBinaryLiteral 8 23 127 0=.ok (0:ℚ)
    norm_num [PTX.Model.Source.finiteBinaryLiteral,pure,Except.pure,bind,Except.bind]
  have operand : PTX.Model.Source.realSourceOperand env .f32 (.literal "0f00000000")=
      .ok (.immediate (.real .f32 0)) := by
    simp [PTX.Model.Source.realSourceOperand,zero,pure,Except.pure,bind,Except.bind]
  change ((match PTX.Model.Source.realSourceOperand env .f32 (.literal "0f00000000") with
    | .error reason => Except.error reason
    | .ok value => Except.ok (program.set 18
        ⟨none,.scalar (.move (.float .f32) 18 value)⟩)) :
      PTX.Model.Source.M (List Instruction)) = Except.ok program
  rw [operand]
  rfl

theorem parameter_symbols_from_source_layout :
    (do
      let declarations ← PTX.Model.Source.parameterDeclarations
        Kernels.ScalarMatmul.Source.sourceFunction0.header
      let layout ← PTX.Model.Source.canonicalParameterLayout declarations .b64
      pure (layout.explicitParamSymbols .b64) :
        PTX.Model.Source.M (List PTX.Model.Source.AddressSymbol)) = .ok parameterSymbols := rfl

theorem parameter_allocation_has_padding :
    (do
      let declarations ← PTX.Model.Source.parameterDeclarations
        Kernels.ScalarMatmul.Source.sourceFunction0.header
      let layout ← PTX.Model.Source.canonicalParameterLayout declarations .b64
      pure layout.bytes : PTX.Model.Source.M Nat) = .ok 40 := rfl

theorem instruction_count : program.length=42 := rfl

theorem program_admitted : checkFoundationProgram program=.ok () := by decide

theorem kernel_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) :
    KernelAdmitted (kernel p profile initial) := by
  refine ⟨pre.geometry,program_admitted,?_⟩
  intro thread space address first second ha hb
  simp [kernel,memory,AddressModel.matchingWindows] at ha

#print axioms source_program
#print axioms parameter_symbols_from_source_layout
#print axioms parameter_allocation_has_padding
#print axioms instruction_count
#print axioms program_admitted
#print axioms kernel_admitted



theorem parameter_byte_resolves (p : Params) (slot : ParameterSlot)
    (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot)
    (i : Fin encoded.size) :
    (memory p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)=
      some ⟨3,slotOffset slot+i.val⟩ := by
  have hi : i.val<slotSize slot := by simpa only [←hsize] using i.isLt
  have ho : slotOffset slot+i.val<40 := by fin_cases slot <;> simp [slotSize,slotOffset] at * <;> omega
  have hm : (slotOffset slot+i.val)%18446744073709551616=slotOffset slot+i.val :=
    Nat.mod_eq_of_lt (by omega)
  have hoff : (BitVec.ofNat 64 (slotOffset slot)).toNat=slotOffset slot := by fin_cases slot <;> decide
  simp [memory,parameterAccess,Footprint.byteAt,BitVec.add_def,hoff,BitVec.toNat_ofNat,hm,ho]

theorem truncate64 (value : BitVec 64) : AddressWidth.b64.truncate value=value := by
  simp [AddressWidth.truncate,AddressWidth.bits,Nat.mod_eq_of_lt value.isLt,BitVec.ofNat_toNat]

theorem parameter_access_valid (p : Params) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 (slotOffset slot)) encoded encoded.size=
      .ok (parameterAccess p slot encoded hsize) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p) ((geometry p).threadId thread) .param
    (BitVec.ofNat 64 (slotOffset slot)) encoded encoded.size
    ⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 (slotOffset slot)⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      truncate64,geometry,LaunchGeometry.threadId]
  · exact encoded.positive
  · rw [hsize];fin_cases slot <;> decide
  · change (BitVec.ofNat 64 (slotOffset slot)).toNat%encoded.size=0
    rw [hsize];fin_cases slot <;> decide
  · intro i
    have hm : ((slotOffset slot)+i.val)%18446744073709551616=(slotOffset slot)+i.val := by
      apply Nat.mod_eq_of_lt
      have hi : i.val<slotSize slot := by simpa only [←hsize] using i.isLt
      fin_cases slot <;> simp [slotOffset,slotSize] at * <;> omega
    have hi64 : i.val%18446744073709551616=i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,
      BitVec.add_def,hm,hi64]
  · intro i
    change ((memory p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)).isSome=true
    rw [parameter_byte_resolves p slot encoded hsize i];rfl


end ScalarMatmul
