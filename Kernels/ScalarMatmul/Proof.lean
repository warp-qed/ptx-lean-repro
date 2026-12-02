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
  apply MachineState.makeMemoryAccess_of_valid (memory p) ((geometry p).threadId thread) .param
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

theorem actual_parameter_load (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (hsize : encoded.size=slotSize slot) (htype : (slotType slot).accepts value)
    (he : encodeMemoryValue (slotType slot) value=some encoded)
    (O : Oracle) (ho : O s.query=.scalar value) :
    s.evalLoad (geometry p) thread (memory p) O (parameterLoad slot)=
      .ok (parameterResult p thread s slot value encoded hsize) := by
  have ha := parameter_access_valid p thread slot encoded hsize
  have hwide : encoded.size≤8 := by rw [hsize];fin_cases slot <;> decide
  have hpointer : s.memoryPointer (geometry p) thread (parameterLoad slot).address=
      .ok (BitVec.ofNat 64 (slotOffset slot)) := by
    change Except.ok ((BitVec.ofNat 64 (slotOffset slot)).setWidth 64+0)=_
    simp
  simp only [MachineState.evalLoad]
  rw [hpointer]
  simp [parameterLoad,MachineState.readOracle,MachineState.requireType,
    he,hwide,ha,htype,ho,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,parameterResult,pure,bind,Except.bind,Except.pure,Except.mapError]

theorem parameter_encoding_size (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (ht : (slotType slot).accepts value) (he : encodeMemoryValue (slotType slot) value=some encoded) :
    encoded.size=slotSize slot := by
  fin_cases slot <;> cases value <;>
    simp_all [slotType,slotSize,ScalarType.accepts,encodeMemoryValue,encodeBitScalar,encodeInteger]
  all_goals rw [←he];simp_all [IntegerWidth.bytes,IntegerWidth.bits,FloatFormat.bytes]
  all_goals cases ht;rfl

theorem successful_parameter_load (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (slot : ParameterSlot) (O : Oracle)
    (h : s.evalLoad (geometry p) thread (memory p) O (parameterLoad slot)=.ok next) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      O s.query=.scalar value ∧ (slotType slot).accepts value ∧
      encodeMemoryValue (slotType slot) value=some encoded ∧
      next=parameterResult p thread s slot value encoded hsize := by
  obtain ⟨raw,value,encoded,access,hraw,ho,ht,he,rest⟩ :=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory p) O (parameterLoad slot) h
  have hs := parameter_encoding_size slot value encoded ht he
  exact ⟨value,encoded,hs,ho,ht,he,
    Except.ok.inj (h.symm.trans (actual_parameter_load p thread s slot value encoded hs ht he O ho))⟩

theorem source_parameter_fetch (slot : ParameterSlot) :
    program[slot.val]?=some ⟨none,.load (parameterLoad slot)⟩ := by
  fin_cases slot <;> rfl

theorem complete_parameter_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (count : Nat) (hc : count≤6) :
    (runState p profile thread O count).pc=count ∧
    (runState p profile thread O count).status=.running ∧
    (runState p profile thread O count).query=count ∧
    (runState p profile thread O count).instruction=count+1 ∧
    ∀ slot : ParameterSlot,slot.val<count →
      ∃ next,
        (runState p profile thread O slot.val).evalLoad (geometry p) thread (memory p)
          O (parameterLoad slot)=.ok next ∧
        runState p profile thread O (slot.val+1)=next := by
  induction count with
  | zero =>
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro slot h;omega
  | succ count ih =>
    obtain ⟨hpc,hrunning,hquery,hinstruction,hprefix⟩ := ih (by omega)
    let slot : ParameterSlot:=⟨count,by omega⟩
    have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
      (memory p) O steps count hexit hrunning
    obtain ⟨next,heval,hnext⟩ :=
      MachineState.run_unconditional_load_success_of_exit program (geometry p) thread profile
        (memory p) O steps count (parameterLoad slot) hexit hbefore hrunning
        (by rw [hpc];exact source_parameter_fetch slot)
    change runState p profile thread O (count+1)=next at hnext
    obtain ⟨value,ho,hpcnext,hinext,hqnext,hsnext,hreg,hframe⟩ :=
      MachineState.evalLoad_state_frame (runState p profile thread O count) next
        (geometry p) thread (memory p) O (parameterLoad slot) heval
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [hnext,hpcnext,hpc]
    · rw [hnext,hsnext,hrunning]
    · rw [hnext,hqnext,hquery]
    · rw [hnext,hinext,hinstruction]
    · intro earlier hlt
      by_cases hearlier : earlier.val<count
      · exact hprefix earlier hearlier
      · have heq : earlier=slot := Fin.ext (by dsimp [slot];omega)
        subst earlier
        exact ⟨next,heval,hnext⟩

theorem complete_actual_parameter (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      O slot.val=.scalar value ∧ (slotType slot).accepts value ∧
      encodeMemoryValue (slotType slot) value=some encoded ∧
      runState p profile thread O (slot.val+1)=
        parameterResult p thread (runState p profile thread O slot.val) slot value encoded hsize := by
  obtain ⟨hpc,hrunning,hquery,hinstruction,hprefix⟩ :=
    complete_parameter_prefix p profile thread O steps hexit 6 (by omega)
  obtain ⟨next,heval,hnext⟩ := hprefix slot slot.isLt
  obtain ⟨value,encoded,hsize,ho,ht,he,hn⟩ :=
    successful_parameter_load p thread (runState p profile thread O slot.val) next slot O heval
  obtain ⟨_,_,hq,_⟩ :=
    complete_parameter_prefix p profile thread O steps hexit slot.val (by omega)
  exact ⟨value,encoded,hsize,by simpa only [hq] using ho,ht,he,hnext.trans hn⟩

theorem complete_parameter_read_in_graph (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot) (id : Nat),
      e.execution.oracle thread slot.val=.scalar value ∧
      (slotType slot).accepts value ∧ encodeMemoryValue (slotType slot) value=some encoded ∧
      (e.toGraph rf co sc).event? id=some (parameterEvent p thread slot encoded hsize) ∧
      ∀ i : Fin encoded.size,
        (e.toGraph rf co sc).toByteGraph.reads id ⟨3,slotOffset slot+i.val⟩ (encoded.bytes i) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hn⟩ :=
    complete_actual_parameter p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread) slot
  obtain ⟨_,_,_,hi,_⟩ := complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) slot.val (by omega)
  have hprefixEvent : parameterEvent p thread slot encoded hsize ∈
      (runState p profile thread (e.execution.oracle thread) (slot.val+1)).events := by
    rw [hn]
    simp [parameterResult,MachineState.write,MachineState.advance,MachineState.emitMemory,
      parameterEvent,hi]
  obtain ⟨_,hrunning,_,_,_⟩ := complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 6 (by omega)
  have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) (e.execution.oracle thread) (e.execution.steps thread) 6 (complete thread) hrunning
  have hthread := MachineState.run_event_mem_of_le program (geometry p) thread profile (memory p)
    (e.execution.oracle thread) admission.instructions (slot.val+1) (e.execution.steps thread)
    (by omega) (parameterEvent p thread slot encoded hsize) hprefixEvent
  have hraw : parameterEvent p thread slot encoded hsize ∈ e.execution.events :=
    (e.execution.event_mem _).mpr ⟨thread,hthread⟩
  have hglobal : parameterEvent p thread slot encoded hsize ∈ e.events := by
    simp only [ObservedExecution.events]
    exact List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hraw))
  obtain ⟨id,hid⟩ := List.mem_iff_getElem?.mp hglobal
  refine ⟨value,encoded,hsize,id,ho,ht,he,hid,?_⟩
  intro i
  refine ⟨⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
      some (parameterAccess p slot encoded hsize),none⟩,?_,
    parameterAccess p slot encoded hsize,rfl,
    (parameterAccess p slot encoded hsize).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (parameterAccess p slot encoded hsize) i,
    parameter_byte_resolves p slot encoded hsize i⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid]
  rfl

theorem complete_parameter_normal_form (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ answers : ∀ slot,ParameterAnswer slot,
      (∀ slot,O slot.val=.scalar (answers slot).value) ∧
      ∀ count,count≤6 → runState p profile thread O count=parameterPrefix p thread answers count := by
  classical
  have existence : ∀ slot : ParameterSlot,
      ∃ answer : ParameterAnswer slot,
        O slot.val=.scalar answer.value ∧
        runState p profile thread O (slot.val+1)=
          parameterResult p thread (runState p profile thread O slot.val) slot
            answer.value answer.encoded answer.size := by
    intro slot
    obtain ⟨value,encoded,hsize,ho,ht,he,hn⟩ :=
      complete_actual_parameter p profile thread O steps hexit slot
    exact ⟨⟨value,encoded,hsize,ht,he⟩,ho,hn⟩
  let answers : ∀ slot,ParameterAnswer slot:=fun slot=>Classical.choose (existence slot)
  have selected (slot : ParameterSlot) := Classical.choose_spec (existence slot)
  refine ⟨answers,fun slot=>(selected slot).1,?_⟩
  intro count hc
  induction count with
  | zero => rfl
  | succ count ih =>
    have hlt : count<6 := by omega
    let slot : ParameterSlot:=⟨count,hlt⟩
    have hnext := (selected slot).2
    change runState p profile thread O (count+1)=
      parameterResult p thread (runState p profile thread O count) slot
        (answers slot).value (answers slot).encoded (answers slot).size at hnext
    rw [hnext,ih (by omega)]
    simp [parameterPrefix,hlt,slot]

theorem parameter_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) (count : Nat) (hc : count≤6) :
    (parameterPrefix p thread answers count).pc=count ∧
    (parameterPrefix p thread answers count).status=.running ∧
    (parameterPrefix p thread answers count).query=count ∧
    (parameterPrefix p thread answers count).instruction=count+1 := by
  induction count with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ count ih =>
    obtain ⟨hpc,hs,hq,hi⟩:=ih (by omega)
    have hlt : count<6 := by omega
    simp only [parameterPrefix,hlt,↓reduceDIte,parameterResult,MachineState.write,
      MachineState.advance,MachineState.emitMemory]
    exact ⟨congrArg (·+1) hpc,hs,congrArg (·+1) hq,congrArg (·+1) hi⟩

theorem parameter_prefix_register (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) (slot : ParameterSlot) :
    (parameterPrefix p thread answers 6).registers (slotDst slot)=some (answers slot).value := by
  fin_cases slot <;> simp [parameterPrefix,parameterResult,MachineState.write,
    MachineState.advance,MachineState.emitMemory,MachineState.initial,slotDst,PTX.put]

theorem unsigned64_shape (value : Scalar) (ht : (ScalarType.unsigned .w64).accepts value) :
    ∃ bits : BitVec 64,value=.bits 64 bits := by
  cases value with
  | predicate _=>cases ht
  | real _ _=>cases ht
  | packedReal _ _ _=>cases ht
  | bits width bits=>
    change width=64 at ht
    cases ht
    exact ⟨bits,rfl⟩

theorem unsigned32_shape (value : Scalar) (ht : (ScalarType.unsigned .w32).accepts value) :
    ∃ bits : BitVec 32,value=.bits 32 bits := by
  cases value with
  | predicate _=>cases ht
  | real _ _=>cases ht
  | packedReal _ _ _=>cases ht
  | bits width bits=>
    change width=32 at ht
    cases ht
    exact ⟨bits,rfl⟩

theorem coordinate_source_fetch (i : Fin 8) :
    program[6+i.val]? = some ⟨none,.scalar (coordinateOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_coordinate_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (i : Fin 8) :
    (coordinatePrefix p thread s i.val).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (coordinateOpcode i)) =
      .ok (coordinatePrefix p thread s (i.val+1)) := by
  fin_cases i <;>
    simp [coordinatePrefix,coordinateOpcode,coordinateValue,coordinateDst,colWord,rowWord,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.readMoveOperand,
      MachineState.operand,MachineState.bits,MachineState.requireType,ScalarType.accepts,
      specialRegisterValue,geometry,MachineState.write,MachineState.advance,PTX.put,
      MachineState.productBits,MachineState.productWidth,IntegerWidth.bits,
      pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem coordinate_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (count : Nat) (hc : count≤8) :
    (coordinatePrefix p thread s count).pc=s.pc+count ∧
    (coordinatePrefix p thread s count).status=s.status ∧
    (coordinatePrefix p thread s count).query=s.query ∧
    (coordinatePrefix p thread s count).instruction=s.instruction+count ∧
    (coordinatePrefix p thread s count).events=s.events := by
  induction count with
  | zero => simp [coordinatePrefix]
  | succ count ih =>
    obtain ⟨hpc,hs,hq,hi,he⟩ := ih (by omega)
    have hlt : count<8 := by omega
    simp only [coordinatePrefix,hlt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem complete_coordinates (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤8 →
      runState p profile thread O (6+count)=
        coordinatePrefix p thread (runState p profile thread O 6) count := by
  obtain ⟨hpc,hs,hq,hi,_⟩ :=
    complete_parameter_prefix p profile thread O steps hexit 6 (by omega)
  intro count hc
  induction count with
  | zero => rfl
  | succ count ih =>
    let i : Fin 8 := ⟨count,by omega⟩
    have hframe := coordinate_prefix_frame p thread (runState p profile thread O 6) count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (6+count)
      (coordinatePrefix p thread (runState p profile thread O 6) count)
      (coordinatePrefix p thread (runState p profile thread O 6) (count+1))
      (.scalar (coordinateOpcode i)) (ih (by omega))
      (hframe.2.1.trans hs)
      (by rw [hframe.1,hpc];exact coordinate_source_fetch i)
      (actual_coordinate_step p profile thread O _ i)

theorem coordinates_keep_parameter_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) :
    (coordinatePrefix p thread s 8).registers (slotDst slot)=s.registers (slotDst slot) := by
  fin_cases slot <;> simp [coordinatePrefix,coordinateDst,slotDst,
    MachineState.write,MachineState.advance,PTX.put]

theorem coordinates_actual_indices (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) :
    (coordinatePrefix p thread s 8).registers 7=some (.bits 32 (colWord p thread)) ∧
    (coordinatePrefix p thread s 8).registers 8=some (.bits 32 (rowWord p thread)) := by
  simp [coordinatePrefix,coordinateDst,coordinateValue,
    MachineState.write,MachineState.advance,PTX.put]

theorem complete_parameter_registers (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ (aPtr bPtr cPtr : BitVec 64) (m n k : BitVec 32),
      O 0=.scalar (.bits 64 aPtr) ∧ O 1=.scalar (.bits 64 bPtr) ∧
      O 2=.scalar (.bits 64 cPtr) ∧ O 3=.scalar (.bits 32 m) ∧
      O 4=.scalar (.bits 32 n) ∧ O 5=.scalar (.bits 32 k) ∧
      (runState p profile thread O 6).registers 10=some (.bits 64 aPtr) ∧
      (runState p profile thread O 6).registers 11=some (.bits 64 bPtr) ∧
      (runState p profile thread O 6).registers 12=some (.bits 64 cPtr) ∧
      (runState p profile thread O 6).registers 1=some (.bits 32 m) ∧
      (runState p profile thread O 6).registers 2=some (.bits 32 n) ∧
      (runState p profile thread O 6).registers 3=some (.bits 32 k) := by
  obtain ⟨answers,ho,hstates⟩ := complete_parameter_normal_form p profile thread O steps hexit
  obtain ⟨aPtr,ha⟩ := unsigned64_shape (answers 0).value (answers 0).typed
  obtain ⟨bPtr,hb⟩ := unsigned64_shape (answers 1).value (answers 1).typed
  obtain ⟨cPtr,hc⟩ := unsigned64_shape (answers 2).value (answers 2).typed
  obtain ⟨m,hm⟩ := unsigned32_shape (answers 3).value (answers 3).typed
  obtain ⟨n,hn⟩ := unsigned32_shape (answers 4).value (answers 4).typed
  obtain ⟨k,hk⟩ := unsigned32_shape (answers 5).value (answers 5).typed
  refine ⟨aPtr,bPtr,cPtr,m,n,k,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (ho 0).trans (congrArg OracleValue.scalar ha)
  · exact (ho 1).trans (congrArg OracleValue.scalar hb)
  · exact (ho 2).trans (congrArg OracleValue.scalar hc)
  · exact (ho 3).trans (congrArg OracleValue.scalar hm)
  · exact (ho 4).trans (congrArg OracleValue.scalar hn)
  · exact (ho 5).trans (congrArg OracleValue.scalar hk)
  · rw [hstates 6 (by omega)];exact (parameter_prefix_register p thread answers 0).trans (congrArg some ha)
  · rw [hstates 6 (by omega)];exact (parameter_prefix_register p thread answers 1).trans (congrArg some hb)
  · rw [hstates 6 (by omega)];exact (parameter_prefix_register p thread answers 2).trans (congrArg some hc)
  · rw [hstates 6 (by omega)];exact (parameter_prefix_register p thread answers 3).trans (congrArg some hm)
  · rw [hstates 6 (by omega)];exact (parameter_prefix_register p thread answers 4).trans (congrArg some hn)
  · rw [hstates 6 (by omega)];exact (parameter_prefix_register p thread answers 5).trans (congrArg some hk)

theorem actual_row_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hm : s.registers 1=some (.bits 32 m)) :
    (coordinatePrefix p thread s 8).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 8) (.register 1) none)) =
      .ok (afterRowCompare p thread s m) := by
  have hr := (coordinates_actual_indices p thread s).2
  have hm' : (coordinatePrefix p thread s 8).registers 1=some (.bits 32 m) :=
    (coordinates_keep_parameter_registers p thread s 3).trans hm
  simp [afterRowCompare,rowInactive,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.operand,MachineState.bits,hr,hm',IntegerWidth.bits,
    combinePredicates,pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_row_branch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hs : s.status=.running) :
    (afterRowCompare p thread s m).step (geometry p) thread profile (memory p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 41)⟩ = afterRowGuard p thread s m := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  cases h : rowInactive p thread m <;>
    simp [afterRowCompare,afterRowGuard,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hstatus,pure,Except.pure]

theorem row_guard_of_coordinate_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hpc : s.pc=6) (hs : s.status=.running) (hrm : s.registers 1=some (.bits 32 m))
    (h14 : runState p profile thread O 14=coordinatePrefix p thread s 8) :
    runState p profile thread O 16=afterRowGuard p thread s m := by
  have frame := coordinate_prefix_frame p thread s 8 (by decide)
  have h15 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 14
    (coordinatePrefix p thread s 8)
    (afterRowCompare p thread s m)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 8) (.register 1) none))
    h14 (frame.2.1.trans hs)
    (by rw [frame.1,hpc];rfl)
    (actual_row_compare p profile thread O _ m hrm)
  change runState p profile thread O 15=_ at h15
  change MachineState.tick program (geometry p) thread profile (memory p) O
    (runState p profile thread O 15)=_
  rw [h15]
  have hstatus : (afterRowCompare p thread s m).status=.running := by
    simpa only [afterRowCompare,MachineState.write,MachineState.advance] using
      frame.2.1.trans hs
  have hcpc : (afterRowCompare p thread s m).pc=15 := by
    change (coordinatePrefix p thread s 8).pc+1=15
    rw [frame.1,hpc]
  simp only [MachineState.tick,hstatus,hcpc]
  change (afterRowCompare p thread s m).step
    (geometry p) thread profile (memory p) O ⟨some ⟨0,false⟩,.scalar (.branch 41)⟩=_
  exact actual_row_branch p profile thread O _ m hs

theorem complete_row_guard (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ m : BitVec 32,O 3=.scalar (.bits 32 m) ∧
      runState p profile thread O 16=afterRowGuard p thread (runState p profile thread O 6) m := by
  obtain ⟨a,b,c,m,n,k,ha,hb,hc,hm,hn,hk,hra,hrb,hrc,hrm,hrn,hrk⟩ :=
    complete_parameter_registers p profile thread O steps hexit
  obtain ⟨hpc,hs,hq,hi,_⟩ := complete_parameter_prefix p profile thread O steps hexit 6 (by omega)
  have h14 := complete_coordinates p profile thread O steps hexit 8 (by decide)
  exact ⟨m,hm,row_guard_of_coordinate_prefix p profile thread O _ m hpc hs hrm h14⟩

theorem row_out_of_range_exits (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hs : s.status=.running) (hout : rowInactive p thread m=true)
    (h16 : runState p profile thread O 16=afterRowGuard p thread s m) :
    runState p profile thread O 17=exitResult p thread (afterRowGuard p thread s m) := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  apply MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 16
    (afterRowGuard p thread s m) (exitResult p thread (afterRowGuard p thread s m))
    (.scalar .exit) h16
  · simp [afterRowGuard,afterRowCompare,hout,MachineState.advance,MachineState.write,hstatus]
  · simp [afterRowGuard,hout,program]
  · rfl

theorem actual_col_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hn : s.registers 2=some (.bits 32 n)) (hrow : rowInactive p thread m=false) :
    (afterRowGuard p thread s m).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 7) (.register 2) none)) =
      .ok (afterColCompare p thread s m n) := by
  have hc := (coordinates_actual_indices p thread s).1
  have hn' : (coordinatePrefix p thread s 8).registers 2=some (.bits 32 n) :=
    (coordinates_keep_parameter_registers p thread s 4).trans hn
  simp [afterColCompare,afterRowGuard,afterRowCompare,hrow,colInactive,
    MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
    MachineState.write,MachineState.advance,PTX.put,hc,hn',IntegerWidth.bits,
    combinePredicates,pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_col_branch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hs : s.status=.running) (hrow : rowInactive p thread m=false) :
    (afterColCompare p thread s m n).step (geometry p) thread profile (memory p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 41)⟩ = afterColGuard p thread s m n := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  cases h : colInactive p thread n <;>
    simp [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hrow,h,
      MachineState.step,MachineState.predicate,MachineState.evalOpcode,MachineState.evalScalar,
      MachineState.write,MachineState.advance,PTX.put,hstatus,pure,Except.pure]

theorem col_guard_of_row_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hpc : s.pc=6) (hs : s.status=.running) (hrn : s.registers 2=some (.bits 32 n))
    (hrow : rowInactive p thread m=false)
    (h16 : runState p profile thread O 16=afterRowGuard p thread s m) :
    runState p profile thread O 18=afterColGuard p thread s m n := by
  have frame := coordinate_prefix_frame p thread s 8 (by decide)
  have hstatus : (afterRowGuard p thread s m).status=.running := by
    simp only [afterRowGuard,hrow,Bool.false_eq_true,reduceIte,afterRowCompare,
      MachineState.advance,MachineState.write]
    exact frame.2.1.trans hs
  have hcpc : (afterRowGuard p thread s m).pc=16 := by
    simp only [afterRowGuard,hrow,Bool.false_eq_true,reduceIte,afterRowCompare,
      MachineState.advance,MachineState.write]
    rw [frame.1,hpc]
  have h17 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 16
    (afterRowGuard p thread s m)
    (afterColCompare p thread s m n)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 7) (.register 2) none))
    h16 hstatus (by rw [hcpc];rfl)
    (actual_col_compare p profile thread O _ m n hrn hrow)
  change runState p profile thread O 17=_ at h17
  change MachineState.tick program (geometry p) thread profile (memory p) O
    (runState p profile thread O 17)=_
  rw [h17]
  have hcs : (afterColCompare p thread s m n).status=.running := by
    simpa only [afterColCompare,MachineState.write,MachineState.advance] using hstatus
  have hcp : (afterColCompare p thread s m n).pc=17 := by
    change (afterRowGuard p thread s m).pc+1=17
    rw [hcpc]
  simp only [MachineState.tick,hcs,hcp]
  change (afterColCompare p thread s m n).step
    (geometry p) thread profile (memory p) O ⟨some ⟨0,false⟩,.scalar (.branch 41)⟩=_
  exact actual_col_branch p profile thread O _ m n hs hrow

theorem complete_col_guard (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (m : BitVec 32)
    (hexit : (runState p profile thread O steps).status=.exited)
    (hrow : rowInactive p thread m=false)
    (h16 : runState p profile thread O 16=afterRowGuard p thread (runState p profile thread O 6) m) :
    ∃ n : BitVec 32,O 4=.scalar (.bits 32 n) ∧
      runState p profile thread O 18=afterColGuard p thread (runState p profile thread O 6) m n := by
  obtain ⟨a,b,c,mActual,n,k,ha,hb,hc,hm,hn,hk,hra,hrb,hrc,hrm,hrn,hrk⟩ :=
    complete_parameter_registers p profile thread O steps hexit
  obtain ⟨hpc,hs,hq,hi,_⟩ := complete_parameter_prefix p profile thread O steps hexit 6 (by omega)
  exact ⟨n,hn,col_guard_of_row_prefix p profile thread O _ m n hpc hs hrn hrow h16⟩

theorem col_out_of_range_exits (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hs : s.status=.running) (hrow : rowInactive p thread m=false)
    (hout : colInactive p thread n=true)
    (h18 : runState p profile thread O 18=afterColGuard p thread s m n) :
    runState p profile thread O 19=exitResult p thread (afterColGuard p thread s m n) := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  apply MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 18
    (afterColGuard p thread s m n) (exitResult p thread (afterColGuard p thread s m n))
    (.scalar .exit) h18
  · simp [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hrow,hout,
      MachineState.advance,MachineState.write,hstatus]
  · simp [afterColGuard,hout,program]
  · rfl

theorem initial_source_fetch (i : Fin 9) :
    program[18+i.val]?=some ⟨none,.scalar (initialOpcode i)⟩ := by
  fin_cases i <;> rfl

set_option maxHeartbeats 2000000 in
theorem actual_initial_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (m n k : BitVec 32) (aPtr bPtr : BitVec 64) (i : Fin 9)
    (hn : s.registers 2=some (.bits 32 n)) (hk : s.registers 3=some (.bits 32 k))
    (ha : s.registers 10=some (.bits 64 aPtr)) (hb : s.registers 11=some (.bits 64 bPtr))
    (hrow : rowInactive p thread m=false) (hcol : colInactive p thread n=false) :
    (initialPrefix p thread s m n k aPtr bPtr i.val).evalOpcode (geometry p) thread profile
      (memory p) O (.scalar (initialOpcode i)) =
      .ok (initialPrefix p thread s m n k aPtr bPtr (i.val+1)) := by
  fin_cases i <;>
    simp [initialPrefix,initialOpcode,initialDst,initialValue,
      afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hrow,hcol,
      coordinatePrefix,coordinateDst,coordinateValue,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.readMoveOperand,
      MachineState.requireType,ScalarType.accepts,MachineState.operand,MachineState.bits,
      MachineState.write,MachineState.advance,PTX.put,hn,hk,ha,hb,
      MachineState.productBits,MachineState.productWidth,IntegerConversion.apply,
      integerBinary,rowProduct,colBytes,strideBytes,IntegerWidth.bits,
      pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem initial_prefix_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m n k : BitVec 32) (aPtr bPtr : BitVec 64) (count : Nat) (hc : count≤9) :
    (initialPrefix p thread s m n k aPtr bPtr count).pc=(afterColGuard p thread s m n).pc+count ∧
    (initialPrefix p thread s m n k aPtr bPtr count).status=(afterColGuard p thread s m n).status ∧
    (initialPrefix p thread s m n k aPtr bPtr count).query=(afterColGuard p thread s m n).query ∧
    (initialPrefix p thread s m n k aPtr bPtr count).instruction=
      (afterColGuard p thread s m n).instruction+count ∧
    (initialPrefix p thread s m n k aPtr bPtr count).events=(afterColGuard p thread s m n).events := by
  induction count with
  | zero => simp [initialPrefix]
  | succ count ih =>
    obtain ⟨hpc,hs,hq,hi,he⟩ := ih (by omega)
    have hlt : count<9 := by omega
    simp only [initialPrefix,hlt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem initial_prefix_of_dispatch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (m n k : BitVec 32) (aPtr bPtr : BitVec 64)
    (hpc : s.pc=6) (hs : s.status=.running)
    (hn : s.registers 2=some (.bits 32 n)) (hk : s.registers 3=some (.bits 32 k))
    (ha : s.registers 10=some (.bits 64 aPtr)) (hb : s.registers 11=some (.bits 64 bPtr))
    (hrow : rowInactive p thread m=false) (hcol : colInactive p thread n=false)
    (h18 : runState p profile thread O 18=afterColGuard p thread s m n) :
    ∀ count,count≤9 →
      runState p profile thread O (18+count)=initialPrefix p thread s m n k aPtr bPtr count := by
  have coordinates := coordinate_prefix_frame p thread s 8 (by decide)
  have baseStatus : (afterColGuard p thread s m n).status=.running := by
    simpa only [afterColGuard,hcol,Bool.false_eq_true,reduceIte,
      afterColCompare,afterRowGuard,hrow,afterRowCompare,MachineState.write,MachineState.advance]
      using coordinates.2.1.trans hs
  have basePC : (afterColGuard p thread s m n).pc=18 := by
    simp only [afterColGuard,hcol,Bool.false_eq_true,reduceIte,
      afterColCompare,afterRowGuard,hrow,afterRowCompare,MachineState.write,MachineState.advance]
    rw [coordinates.1,hpc]
  intro count hc
  induction count with
  | zero => exact h18
  | succ count ih =>
    let i : Fin 9 := ⟨count,by omega⟩
    have frame := initial_prefix_frame p thread s m n k aPtr bPtr count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (18+count)
      (initialPrefix p thread s m n k aPtr bPtr count)
      (initialPrefix p thread s m n k aPtr bPtr (count+1))
      (.scalar (initialOpcode i)) (ih (by omega))
      (frame.2.1.trans baseStatus)
      (by rw [frame.1,basePC];exact initial_source_fetch i)
      (actual_initial_step p profile thread O s m n k aPtr bPtr i hn hk ha hb hrow hcol)

theorem initial_keeps_parameter_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (m n k : BitVec 32) (aPtr bPtr : BitVec 64) (slot : ParameterSlot)
    (hrow : rowInactive p thread m=false) (hcol : colInactive p thread n=false) :
    (initialPrefix p thread s m n k aPtr bPtr 9).registers (slotDst slot)=
      s.registers (slotDst slot) := by
  fin_cases slot <;>
    simp [initialPrefix,initialDst,afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,
      hrow,hcol,coordinatePrefix,coordinateDst,slotDst,MachineState.write,MachineState.advance,PTX.put]

theorem initial_loop_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (m n k : BitVec 32) (aPtr bPtr : BitVec 64)
    (hrow : rowInactive p thread m=false) (hcol : colInactive p thread n=false) :
    (initialPrefix p thread s m n k aPtr bPtr 9).registers 9=some (.bits 32 0) ∧
    (initialPrefix p thread s m n k aPtr bPtr 9).registers 18=some (.real .f32 0) ∧
    (initialPrefix p thread s m n k aPtr bPtr 9).registers 13=some (.bits 64 (colBytes p thread)) ∧
    (initialPrefix p thread s m n k aPtr bPtr 9).registers 14=
      some (.bits 64 (aPtr+rowProduct p thread k*4)) ∧
    (initialPrefix p thread s m n k aPtr bPtr 9).registers 15=
      some (.bits 64 (bPtr+colBytes p thread)) ∧
    (initialPrefix p thread s m n k aPtr bPtr 9).registers 16=some (.bits 64 (strideBytes n)) ∧
    (initialPrefix p thread s m n k aPtr bPtr 9).registers 7=some (.bits 32 (colWord p thread)) ∧
    (initialPrefix p thread s m n k aPtr bPtr 9).registers 8=some (.bits 32 (rowWord p thread)) := by
  simp [initialPrefix,initialDst,initialValue,afterColGuard,afterColCompare,afterRowGuard,
    afterRowCompare,hrow,hcol,coordinatePrefix,coordinateDst,coordinateValue,
    MachineState.write,MachineState.advance,PTX.put]

theorem initial_events_unchanged (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (m n k : BitVec 32) (aPtr bPtr : BitVec 64)
    (hrow : rowInactive p thread m=false) (hcol : colInactive p thread n=false) :
    (initialPrefix p thread s m n k aPtr bPtr 9).events=s.events := by
  have frame := initial_prefix_frame p thread s m n k aPtr bPtr 9 (by decide)
  have coordinateEvents := (coordinate_prefix_frame p thread s 8 (by decide)).2.2.2.2
  rw [frame.2.2.2.2]
  simpa only [afterColGuard,hcol,Bool.false_eq_true,reduceIte,
    afterColCompare,afterRowGuard,hrow,afterRowCompare,MachineState.write,MachineState.advance]
    using coordinateEvents

theorem actual_loop_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (k : BitVec 32) (j : Nat)
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j)))
    (hk : s.registers 3=some (.bits 32 k)) :
    s.evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 9) (.register 3) none))=
      .ok (loopCompared s k j) := by
  simp [loopCompared,loopInactive,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.operand,MachineState.bits,hj,hk,IntegerWidth.bits,combinePredicates,
    pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_loop_branch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (k : BitVec 32) (j : Nat)
    (hs : s.status=.running) :
    (loopCompared s k j).step (geometry p) thread profile (memory p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 36)⟩=loopGuarded s k j := by
  cases h : loopInactive k j <;>
    simp [loopCompared,loopGuarded,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hs,pure,Except.pure]

theorem loop_guard_of_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (k : BitVec 32) (j current : Nat)
    (hpc : s.pc=27) (hs : s.status=.running)
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j)))
    (hk : s.registers 3=some (.bits 32 k))
    (hcurrent : runState p profile thread O current=s) :
    runState p profile thread O (current+2)=loopGuarded s k j := by
  have hnext := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O current
    s (loopCompared s k j)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 9) (.register 3) none))
    hcurrent hs (by rw [hpc];rfl) (actual_loop_compare p profile thread O s k j hj hk)
  change runState p profile thread O (current+1)=loopCompared s k j at hnext
  change MachineState.tick program (geometry p) thread profile (memory p) O
    (runState p profile thread O (current+1))=_
  rw [hnext]
  have hstatus : (loopCompared s k j).status=.running := by
    simpa only [loopCompared,MachineState.write,MachineState.advance] using hs
  have hcpc : (loopCompared s k j).pc=28 := by
    change s.pc+1=28
    rw [hpc]
  simp only [MachineState.tick,hstatus,hcpc]
  change (loopCompared s k j).step (geometry p) thread profile (memory p) O
    ⟨some ⟨0,false⟩,.scalar (.branch 36)⟩=_
  exact actual_loop_branch p profile thread O s k j hs

theorem loop_guard_active (k : BitVec 32) (j : Nat) (hj : j<k.toNat) :
    loopInactive k j=false := by
  have hj32 : j<2^32 := lt_trans hj k.isLt
  have hvalue : (BitVec.ofNat 32 j).toNat=j := by
    change j%2^32=j
    exact Nat.mod_eq_of_lt hj32
  change decide (k.toNat≤(BitVec.ofNat 32 j).toNat)=false
  rw [hvalue]
  simp [Nat.not_le_of_gt hj]

theorem loop_guard_at_limit (k : BitVec 32) : loopInactive k k.toNat=true := by
  simp [loopInactive,integerCompare,BitVec.ofNat_toNat,BitVec.ule_eq_decide]

#print axioms parameter_byte_resolves
#print axioms truncate64
#print axioms parameter_access_valid
#print axioms actual_parameter_load
#print axioms parameter_encoding_size
#print axioms successful_parameter_load
#print axioms source_parameter_fetch
#print axioms complete_parameter_prefix
#print axioms complete_actual_parameter
#print axioms complete_parameter_read_in_graph
#print axioms complete_parameter_normal_form
#print axioms parameter_prefix_frame
#print axioms parameter_prefix_register
#print axioms unsigned64_shape
#print axioms unsigned32_shape
#print axioms coordinate_source_fetch
#print axioms actual_coordinate_step
#print axioms coordinate_prefix_frame
#print axioms complete_coordinates
#print axioms coordinates_keep_parameter_registers
#print axioms coordinates_actual_indices
#print axioms complete_parameter_registers
#print axioms actual_row_compare
#print axioms actual_row_branch
#print axioms row_guard_of_coordinate_prefix
#print axioms complete_row_guard
#print axioms row_out_of_range_exits
#print axioms actual_col_compare
#print axioms actual_col_branch
#print axioms col_guard_of_row_prefix
#print axioms complete_col_guard
#print axioms col_out_of_range_exits
#print axioms initial_source_fetch
#print axioms actual_initial_step
#print axioms initial_prefix_frame
#print axioms initial_prefix_of_dispatch
#print axioms initial_keeps_parameter_registers
#print axioms initial_loop_registers
#print axioms initial_events_unchanged
#print axioms actual_loop_compare
#print axioms actual_loop_branch
#print axioms loop_guard_of_prefix
#print axioms loop_guard_active
#print axioms loop_guard_at_limit



theorem input_source_fetch (input : MatrixInput) :
    program[inputPC input]?=some ⟨none,.load (inputLoad input)⟩ := by
  cases input <;> rfl

theorem real32_shape (value : Scalar) (ht : (ScalarType.float .f32).accepts value) :
    ∃ x : ℝ,value=.real .f32 x := by
  cases value with
  | predicate _ => cases ht
  | bits _ _ => cases ht
  | packedReal _ _ _ => cases ht
  | real format x =>
    change FloatFormat.f32=format at ht
    cases ht
    exact ⟨x,rfl⟩

theorem actual_input_load (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (O : Oracle) (input : MatrixInput)
    (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer (geometry p) thread (inputLoad input).address=.ok raw)
    (ho : O s.query=.scalar (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
      ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access) :
    s.evalLoad (geometry p) thread (memory p) O (inputLoad input)=
      .ok (inputReadResult p thread s input x access) := by
  simp only [MachineState.evalLoad]
  rw [hp]
  cases input <;>
    simp [inputLoad,MachineState.readOracle,MachineState.requireType,ScalarType.accepts,
      encodeMemoryValue,FloatFormat.bytes,ha,ho,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
      MemoryAttributes.wellFormed,inputReadResult,pure,bind,Except.bind,Except.pure,Except.mapError]

theorem successful_input_load (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (O : Oracle) (input : MatrixInput)
    (h : s.evalLoad (geometry p) thread (memory p) O (inputLoad input)=.ok next) :
    ∃ (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread (inputLoad input).address=.ok raw ∧
      O s.query=.scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access ∧
      next=inputReadResult p thread s input x access := by
  obtain ⟨raw,value,encoded,access,hr,ho,ht,he,hwide,hproxy,haccess,hsem,hwf,hn⟩ :=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory p) O (inputLoad input) h
  have typeEq : (inputLoad input).type=.float .f32 := by cases input <;> rfl
  rw [typeEq] at ht he
  obtain ⟨x,rfl⟩ := real32_shape value ht
  change some (⟨4,by decide,realBytes .f32 x⟩ : EncodedScalar)=some encoded at he
  cases he
  cases input <;> exact ⟨raw,x,access,hr,ho,haccess,hn⟩

theorem input_read_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (x : ℝ) (access : MemoryAccess SymbolicByte) :
    (inputReadResult p thread s input x access).pc=s.pc+1 ∧
    (inputReadResult p thread s input x access).status=s.status ∧
    (inputReadResult p thread s input x access).query=s.query+1 ∧
    (inputReadResult p thread s input x access).instruction=s.instruction+1 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem actual_accumulation_fma (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (a b acc : ℝ)
    (ha : s.registers 19=some (.real .f32 a))
    (hb : s.registers 20=some (.real .f32 b))
    (hc : s.registers 18=some (.real .f32 acc)) :
    s.evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 18
        (.register 19) (.register 20) (.register 18))) =
      .ok (s.advance.write 18 (.real .f32 (a*b+acc))) := by
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,ha,hb,hc,
    MachineState.real,MachineState.saturateReal,realFma,pure,bind,Except.bind,Except.pure]

#print axioms input_source_fetch
#print axioms real32_shape
#print axioms actual_input_load
#print axioms successful_input_load
#print axioms input_read_frame
#print axioms actual_accumulation_fma



theorem tail_source_fetch (i : Fin 5) :
    program[31+i.val]?=some ⟨none,.scalar (tailOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_tail_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j : Nat) (i : Fin 5)
    (ha : s.registers 19=some (.real .f32 a))
    (hb : s.registers 20=some (.real .f32 b))
    (hc : s.registers 18=some (.real .f32 acc))
    (hpa : s.registers 14=some (.bits 64 aPtr))
    (hpb : s.registers 15=some (.bits 64 bPtr))
    (hstride : s.registers 16=some (.bits 64 stride))
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j))) :
    (tailPrefix s a b acc aPtr bPtr stride j i.val).evalOpcode
      (geometry p) thread profile (memory p) O (.scalar (tailOpcode i)) =
      .ok (tailPrefix s a b acc aPtr bPtr stride j (i.val+1)) := by
  fin_cases i <;>
    simp [tailPrefix,tailOpcode,tailDst,tailValue,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,
      MachineState.real,MachineState.bits,MachineState.saturateReal,realFma,
      MachineState.chooseInteger,integerBinary,MachineState.write,MachineState.advance,PTX.put,
      ha,hb,hc,hpa,hpb,hstride,hj,IntegerWidth.bits,BitVec.ofNat_add,
      pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem tail_prefix_frame (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j count : Nat) (hc : count≤5) :
    (tailPrefix s a b acc aPtr bPtr stride j count).pc=(if count=5 then 27 else s.pc+count) ∧
    (tailPrefix s a b acc aPtr bPtr stride j count).status=s.status ∧
    (tailPrefix s a b acc aPtr bPtr stride j count).query=s.query ∧
    (tailPrefix s a b acc aPtr bPtr stride j count).instruction=s.instruction+count ∧
    (tailPrefix s a b acc aPtr bPtr stride j count).events=s.events := by
  have cases : count=0 ∨ count=1 ∨ count=2 ∨ count=3 ∨ count=4 ∨ count=5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [tailPrefix,MachineState.write,MachineState.advance]

theorem tail_registers (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j : Nat) :
    (tailPrefix s a b acc aPtr bPtr stride j 5).registers 18=some (.real .f32 (a*b+acc)) ∧
    (tailPrefix s a b acc aPtr bPtr stride j 5).registers 14=some (.bits 64 (aPtr+4)) ∧
    (tailPrefix s a b acc aPtr bPtr stride j 5).registers 15=some (.bits 64 (bPtr+stride)) ∧
    (tailPrefix s a b acc aPtr bPtr stride j 5).registers 9=
      some (.bits 32 (BitVec.ofNat 32 (j+1))) := by
  simp [tailPrefix,tailDst,tailValue,MachineState.write,MachineState.advance,PTX.put]

theorem tail_register_frame (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j r : Nat)
    (h18 : r≠18) (h14 : r≠14) (h15 : r≠15) (h9 : r≠9) :
    (tailPrefix s a b acc aPtr bPtr stride j 5).registers r=s.registers r := by
  simp [tailPrefix,tailDst,MachineState.write,MachineState.advance,PTX.put,h18,h14,h15,h9]

theorem tail_run_of_reads (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j current : Nat)
    (hpc : s.pc=31) (hs : s.status=.running)
    (ha : s.registers 19=some (.real .f32 a))
    (hb : s.registers 20=some (.real .f32 b))
    (hc : s.registers 18=some (.real .f32 acc))
    (hpa : s.registers 14=some (.bits 64 aPtr))
    (hpb : s.registers 15=some (.bits 64 bPtr))
    (hstride : s.registers 16=some (.bits 64 stride))
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j)))
    (hcurrent : runState p profile thread O current=s) :
    ∀ count,count≤5 →
      runState p profile thread O (current+count)=tailPrefix s a b acc aPtr bPtr stride j count := by
  intro count hcount
  induction count with
  | zero=>exact hcurrent
  | succ count ih=>
    let i : Fin 5:=⟨count,by omega⟩
    have frame:=tail_prefix_frame s a b acc aPtr bPtr stride j count (by omega)
    have less : count≠5 := by omega
    have pcAt : (tailPrefix s a b acc aPtr bPtr stride j count).pc=31+count := by
      rw [frame.1,ite_eq_right less,hpc]
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (current+count)
      (tailPrefix s a b acc aPtr bPtr stride j count)
      (tailPrefix s a b acc aPtr bPtr stride j (count+1)) (.scalar (tailOpcode i))
      (ih (by omega)) (frame.2.1.trans hs)
      (by rw [pcAt];exact tail_source_fetch i)
      (actual_tail_step p profile thread O s a b acc aPtr bPtr stride j i ha hb hc hpa hpb hstride hj)

theorem input_pointer_of_register (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (ptr : BitVec 64)
    (hreg : s.registers (inputPointerRegister input)=some (.bits 64 ptr)) :
    s.memoryPointer (geometry p) thread (inputLoad input).address=.ok ptr := by
  cases input
  all_goals simp only [inputPointerRegister] at hreg
  all_goals simp [inputLoad,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,hreg,pure,Except.pure,bind,Except.bind]

theorem input_read_destination (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (x : ℝ) (access : MemoryAccess SymbolicByte) :
    (inputReadResult p thread s input x access).registers (inputLoad input).dst=
      some (.real .f32 x) := by
  simp [inputReadResult,MachineState.write,PTX.put]

theorem input_read_register_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (x : ℝ) (access : MemoryAccess SymbolicByte)
    (r : Register) (hr : r≠(inputLoad input).dst) :
    (inputReadResult p thread s input x access).registers r=s.registers r := by
  simp [inputReadResult,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put,hr]

theorem input_read_event (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (x : ℝ) (access : MemoryAccess SymbolicByte) :
    (inputReadResult p thread s input x access).events=
      s.events++[⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,
        .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
          some access,none⟩⟩] := rfl

theorem complete_loop_iteration (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps current : Nat) (s : MachineState)
    (k : BitVec 32) (j : Nat) (acc : ℝ) (aPtr bPtr stride : BitVec 64)
    (hexit : (runState p profile thread O steps).status=.exited)
    (hcurrent : runState p profile thread O current=s)
    (hpc : s.pc=27) (hs : s.status=.running) (hj : j<k.toNat)
    (hjreg : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j)))
    (hk : s.registers 3=some (.bits 32 k))
    (hacc : s.registers 18=some (.real .f32 acc))
    (hpa : s.registers 14=some (.bits 64 aPtr))
    (hpb : s.registers 15=some (.bits 64 bPtr))
    (hstride : s.registers 16=some (.bits 64 stride)) :
    ∃ (a b : ℝ) (readA readB : MemoryAccess SymbolicByte),
      O s.query=.scalar (.real .f32 a) ∧
      O (s.query+1)=.scalar (.real .f32 b) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global aPtr
        ⟨4,by decide,realBytes .f32 a⟩ 4=.ok readA ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global bPtr
        ⟨4,by decide,realBytes .f32 b⟩ 4=.ok readB ∧
      runState p profile thread O (current+9)=
        tailPrefix (inputReadResult p thread
          (inputReadResult p thread (loopGuarded s k j) .a a readA) .b b readB)
          a b acc aPtr bPtr stride j 5 := by
  let guard := loopGuarded s k j
  have hactive := loop_guard_active k j hj
  have hguard : runState p profile thread O (current+2)=guard :=
    loop_guard_of_prefix p profile thread O s k j current hpc hs hjreg hk hcurrent
  have hgs : guard.status=.running := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,hs]
  have hgp : guard.pc=29 := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,hpc]
  have hgq : guard.query=s.query := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance]
  have hga : guard.registers 14=some (.bits 64 aPtr) := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,PTX.put,hpa]
  have hgb : guard.registers 15=some (.bits 64 bPtr) := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,PTX.put,hpb]
  have hgsRun : (runState p profile thread O (current+2)).status=.running := by rw [hguard];exact hgs
  have beforeA := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps (current+2) hexit hgsRun
  obtain ⟨nextA,evalA,runA⟩ := MachineState.run_unconditional_load_success_of_exit program
    (geometry p) thread profile (memory p) O steps (current+2) (inputLoad .a)
    hexit beforeA hgsRun (by
      change program[(runState p profile thread O (current+2)).pc]?=some ⟨none,.load (inputLoad .a)⟩
      rw [hguard,hgp];exact input_source_fetch .a)
  change runState p profile thread O (current+3)=nextA at runA
  change (runState p profile thread O (current+2)).evalLoad
    (geometry p) thread (memory p) O (inputLoad .a)=.ok nextA at evalA
  rw [hguard] at evalA
  obtain ⟨rawA,a,readA,ptrA,oracleA,accessA,resultA⟩ := successful_input_load p thread guard nextA O .a evalA
  have rawAeq : rawA=aPtr :=
    Except.ok.inj (ptrA.symm.trans (input_pointer_of_register p thread guard .a aPtr hga))
  subst rawA
  let sa := inputReadResult p thread guard .a a readA
  have hrunA : runState p profile thread O (current+3)=sa := runA.trans resultA
  have hsaStatus : sa.status=.running := by
    simpa only [sa,inputReadResult,MachineState.write,MachineState.advance,MachineState.emitMemory] using hgs
  have hsaPC : sa.pc=30 := by
    change guard.pc+1=30
    rw [hgp]
  have hsaQuery : sa.query=s.query+1 := by
    change guard.query+1=s.query+1
    rw [hgq]
  have hsaB : sa.registers 15=some (.bits 64 bPtr) :=
    (input_read_register_frame p thread guard .a a readA 15 (by decide)).trans hgb
  have hsaStatusRun : (runState p profile thread O (current+3)).status=.running := by
    rw [hrunA];exact hsaStatus
  have beforeB := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps (current+3) hexit hsaStatusRun
  obtain ⟨nextB,evalB,runB⟩ := MachineState.run_unconditional_load_success_of_exit program
    (geometry p) thread profile (memory p) O steps (current+3) (inputLoad .b)
    hexit beforeB hsaStatusRun (by
      change program[(runState p profile thread O (current+3)).pc]?=some ⟨none,.load (inputLoad .b)⟩
      rw [hrunA,hsaPC];exact input_source_fetch .b)
  change runState p profile thread O (current+4)=nextB at runB
  change (runState p profile thread O (current+3)).evalLoad
    (geometry p) thread (memory p) O (inputLoad .b)=.ok nextB at evalB
  rw [hrunA] at evalB
  obtain ⟨rawB,b,readB,ptrB,oracleB,accessB,resultB⟩ := successful_input_load p thread sa nextB O .b evalB
  have rawBeq : rawB=bPtr :=
    Except.ok.inj (ptrB.symm.trans (input_pointer_of_register p thread sa .b bPtr hsaB))
  subst rawB
  let sb := inputReadResult p thread sa .b b readB
  have hrunB : runState p profile thread O (current+4)=sb := runB.trans resultB
  have hsbStatus : sb.status=.running := by
    simpa only [sb,inputReadResult,MachineState.write,MachineState.advance,MachineState.emitMemory] using hsaStatus
  have hsbPC : sb.pc=31 := by
    change sa.pc+1=31
    rw [hsaPC]
  have hsbA : sb.registers 19=some (.real .f32 a) :=
    (input_read_register_frame p thread sa .b b readB 19 (by decide)).trans
      (input_read_destination p thread guard .a a readA)
  have hsbB : sb.registers 20=some (.real .f32 b) :=
    input_read_destination p thread sa .b b readB
  have unchanged (r : Register) (h0 : r≠0) (h19 : r≠19) (h20 : r≠20) :
      sb.registers r=s.registers r := by
    simp [sb,sa,inputReadResult,inputLoad,guard,loopGuarded,hactive,loopCompared,
      MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put,h0,h19,h20]
  have htail := tail_run_of_reads p profile thread O sb a b acc aPtr bPtr stride j (current+4)
    hsbPC hsbStatus hsbA hsbB
    ((unchanged 18 (by decide) (by decide) (by decide)).trans hacc)
    ((unchanged 14 (by decide) (by decide) (by decide)).trans hpa)
    ((unchanged 15 (by decide) (by decide) (by decide)).trans hpb)
    ((unchanged 16 (by decide) (by decide) (by decide)).trans hstride)
    ((unchanged 9 (by decide) (by decide) (by decide)).trans hjreg) hrunB 5 (by decide)
  change runState p profile thread O (current+9)=tailPrefix sb a b acc aPtr bPtr stride j 5 at htail
  refine ⟨a,b,readA,readB,?_,?_,accessA,accessB,htail⟩
  · simpa only [hgq] using oracleA
  · simpa only [hsaQuery] using oracleB

theorem iteration_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64) (hactive : loopInactive k j=false) :
    (iterationResult p thread s k j data acc aPtr bPtr stride).pc=27 ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).status=s.status ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).query=s.query+2 ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).instruction=s.instruction+9 := by
  simp [iterationResult,tailPrefix,loopGuarded,hactive,loopCompared,inputReadResult,
    MachineState.write,MachineState.advance,MachineState.emitMemory,Nat.add_assoc]

theorem iteration_updated_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64) :
    (iterationResult p thread s k j data acc aPtr bPtr stride).registers 18=
      some (.real .f32 (data.a*data.b+acc)) ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).registers 14=some (.bits 64 (aPtr+4)) ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).registers 15=some (.bits 64 (bPtr+stride)) ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).registers 9=
      some (.bits 32 (BitVec.ofNat 32 (j+1))) :=
  tail_registers _ data.a data.b acc aPtr bPtr stride j

theorem iteration_register_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64) (r : Register)
    (hactive : loopInactive k j=false)
    (h0 : r≠0) (h19 : r≠19) (h20 : r≠20)
    (h18 : r≠18) (h14 : r≠14) (h15 : r≠15) (h9 : r≠9) :
    (iterationResult p thread s k j data acc aPtr bPtr stride).registers r=s.registers r := by
  simp [iterationResult,tailPrefix,tailDst,inputReadResult,inputLoad,loopGuarded,hactive,
    loopCompared,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put,
    h0,h19,h20,h18,h14,h15,h9]

theorem iteration_invariant (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64)
    (invariant : LoopInvariant s k j acc aPtr bPtr stride) (hj : j<k.toNat) :
    LoopInvariant (iterationResult p thread s k j data acc aPtr bPtr stride)
      k (j+1) (data.a*data.b+acc) (aPtr+4) (bPtr+stride) stride := by
  have active := loop_guard_active k j hj
  have frame := iteration_frame p thread s k j data acc aPtr bPtr stride active
  have updated := iteration_updated_registers p thread s k j data acc aPtr bPtr stride
  refine ⟨frame.1,frame.2.1.trans invariant.running,updated.2.2.2,?_,
    updated.1,updated.2.1,updated.2.2.1,?_⟩
  · exact (iteration_register_frame p thread s k j data acc aPtr bPtr stride 3 active
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans invariant.inner
  · exact (iteration_register_frame p thread s k j data acc aPtr bPtr stride 16 active
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans invariant.stride

theorem complete_iteration_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps current : Nat) (s : MachineState)
    (k : BitVec 32) (j : Nat) (acc : ℝ) (aPtr bPtr stride : BitVec 64)
    (hexit : (runState p profile thread O steps).status=.exited)
    (hcurrent : runState p profile thread O current=s)
    (invariant : LoopInvariant s k j acc aPtr bPtr stride) (hj : j<k.toNat) :
    ∃ data : IterationData,
      O s.query=.scalar (.real .f32 data.a) ∧
      O (s.query+1)=.scalar (.real .f32 data.b) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global aPtr
        ⟨4,by decide,realBytes .f32 data.a⟩ 4=.ok data.readA ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global bPtr
        ⟨4,by decide,realBytes .f32 data.b⟩ 4=.ok data.readB ∧
      runState p profile thread O (current+9)=iterationResult p thread s k j data acc aPtr bPtr stride := by
  obtain ⟨a,b,readA,readB,ha,hb,accessA,accessB,hrun⟩ :=
    complete_loop_iteration p profile thread O steps current s k j acc aPtr bPtr stride
      hexit hcurrent invariant.pc invariant.running hj invariant.counter invariant.inner
      invariant.accumulator invariant.aPointer invariant.bPointer invariant.stride
  exact ⟨⟨a,b,readA,readB⟩,ha,hb,accessA,accessB,hrun⟩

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
    (hentry : runState p profile thread O 27=entry)
    (base : LoopInvariant entry k 0 0 a0 b0 stride) :
    ∀ count,count≤k.toNat →
      ∃ history : List IterationData,
        history.length=count ∧ HistoryValid p thread O entry k a0 b0 stride history ∧
        runState p profile thread O (27+9*count)=historyState p thread entry k a0 b0 stride history := by
  intro count hc
  induction count with
  | zero=>exact ⟨[],rfl,True.intro,hentry⟩
  | succ count ih=>
    obtain ⟨history,hlen,hvalid,hrun⟩ := ih (by omega)
    have inv := history_invariant p thread O entry k a0 b0 stride base history hvalid
    have hnext : history.length<k.toNat := by omega
    obtain ⟨data,ha,hb,accessA,accessB,hrunNext⟩ :=
      complete_iteration_data p profile thread O steps (27+9*count) _ k history.length
        _ _ _ stride hexit hrun inv hnext
    have hindex : 27+9*count+9=27+9*(count+1) := by omega
    rw [hindex] at hrunNext
    refine ⟨data::history,?_,?_,hrunNext⟩
    · simp only [List.length_cons,hlen]
    · exact ⟨hvalid,hnext,ha,hb,accessA,accessB⟩

theorem history_register_frame (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 stride : BitVec 64)
    (history : List IterationData) (valid : HistoryValid p thread O entry k a0 b0 stride history)
    (r : Register) (h0 : r≠0) (h19 : r≠19) (h20 : r≠20)
    (h18 : r≠18) (h14 : r≠14) (h15 : r≠15) (h9 : r≠9) :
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

theorem output_source_fetch (i : Fin 4) :
    program[36+i.val]?=some ⟨none,.scalar (outputOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_output_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (row : BitVec 32) (stride colOffset cPtr : BitVec 64) (i : Fin 4)
    (hr : s.registers 8=some (.bits 32 row))
    (hstride : s.registers 16=some (.bits 64 stride))
    (hcol : s.registers 13=some (.bits 64 colOffset))
    (hptr : s.registers 12=some (.bits 64 cPtr)) :
    (outputPrefix s row stride colOffset cPtr i.val).evalOpcode
      (geometry p) thread profile (memory p) O (.scalar (outputOpcode i)) =
      .ok (outputPrefix s row stride colOffset cPtr (i.val+1)) := by
  fin_cases i <;>
    simp [outputPrefix,outputOpcode,outputValue,outputAddress,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.readMoveOperand,
      MachineState.operand,MachineState.bits,MachineState.write,MachineState.advance,PTX.put,
      hr,hstride,hcol,hptr,MachineState.productBits,MachineState.productWidth,
      IntegerConversion.apply,MachineState.chooseInteger,integerBinary,IntegerWidth.bits,
      pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem output_prefix_frame (s : MachineState)
    (row : BitVec 32) (stride colOffset cPtr : BitVec 64) (count : Nat) (hc : count≤4) :
    (outputPrefix s row stride colOffset cPtr count).pc=s.pc+count ∧
    (outputPrefix s row stride colOffset cPtr count).status=s.status ∧
    (outputPrefix s row stride colOffset cPtr count).query=s.query ∧
    (outputPrefix s row stride colOffset cPtr count).instruction=s.instruction+count ∧
    (outputPrefix s row stride colOffset cPtr count).events=s.events := by
  induction count with
  | zero=>simp [outputPrefix]
  | succ count ih=>
    obtain ⟨hpc,hs,hq,hi,he⟩ := ih (by omega)
    have hlt : count<4 := by omega
    simp only [outputPrefix,hlt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem output_prefix_registers (s : MachineState)
    (row : BitVec 32) (stride colOffset cPtr : BitVec 64) :
    (outputPrefix s row stride colOffset cPtr 4).registers 17=
      some (.bits 64 (outputAddress row stride colOffset cPtr)) ∧
    (outputPrefix s row stride colOffset cPtr 4).registers 18=s.registers 18 := by
  simp [outputPrefix,outputValue,MachineState.write,MachineState.advance,PTX.put]

theorem output_run_of_guard (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (row : BitVec 32) (stride colOffset cPtr : BitVec 64) (current : Nat)
    (hpc : s.pc=36) (hs : s.status=.running)
    (hr : s.registers 8=some (.bits 32 row))
    (hstride : s.registers 16=some (.bits 64 stride))
    (hcol : s.registers 13=some (.bits 64 colOffset))
    (hptr : s.registers 12=some (.bits 64 cPtr))
    (hcurrent : runState p profile thread O current=s) :
    ∀ count,count≤4 →
      runState p profile thread O (current+count)=outputPrefix s row stride colOffset cPtr count := by
  intro count hcount
  induction count with
  | zero=>exact hcurrent
  | succ count ih=>
    let i : Fin 4:=⟨count,by omega⟩
    have frame:=output_prefix_frame s row stride colOffset cPtr count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (current+count)
      (outputPrefix s row stride colOffset cPtr count)
      (outputPrefix s row stride colOffset cPtr (count+1)) (.scalar (outputOpcode i))
      (ih (by omega)) (frame.2.1.trans hs)
      (by rw [frame.1,hpc];exact output_source_fetch i)
      (actual_output_step p profile thread O s row stride colOffset cPtr i hr hstride hcol hptr)

theorem successful_output_store (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (acc : ℝ)
    (hacc : s.registers 18=some (.real .f32 acc))
    (h : s.evalStore (geometry p) thread (memory p) outputStore=.ok next) :
    ∃ (raw : BitVec 64) (access : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread outputStore.address=.ok raw ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 acc⟩ 4=.ok access ∧
      next=outputResult p thread s access := by
  obtain ⟨raw,value,encoded,access,hr,hv,ht,he,hwide,hproxy,hconst,hparam,haccess,hwritable,hsem,hwf,hn⟩ :=
    MachineState.evalStore_data_provenance s next (geometry p) thread (memory p) outputStore h
  have hop : s.operand (geometry p) thread outputStore.value=.ok (.real .f32 acc) := by
    simp [outputStore,MachineState.operand,hacc]
  have valueEq : value=.real .f32 acc := Except.ok.inj (hv.symm.trans hop)
  subst value
  change some (⟨4,by decide,realBytes .f32 acc⟩ : EncodedScalar)=some encoded at he
  cases he
  exact ⟨raw,access,hr,haccess,hn⟩

theorem output_result_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (access : MemoryAccess SymbolicByte) :
    (outputResult p thread s access).pc=s.pc+1 ∧
    (outputResult p thread s access).status=s.status ∧
    (outputResult p thread s access).query=s.query ∧
    (outputResult p thread s access).instruction=s.instruction+1 ∧
    (outputResult p thread s access).registers=s.registers := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem finish_of_loop_limit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps current : Nat) (s : MachineState)
    (k : BitVec 32) (acc : ℝ) (aPtr bPtr stride : BitVec 64)
    (row : BitVec 32) (colOffset cPtr : BitVec 64)
    (hexit : (runState p profile thread O steps).status=.exited)
    (hcurrent : runState p profile thread O current=s)
    (invariant : LoopInvariant s k k.toNat acc aPtr bPtr stride)
    (hrow : s.registers 8=some (.bits 32 row))
    (hcol : s.registers 13=some (.bits 64 colOffset))
    (hcptr : s.registers 12=some (.bits 64 cPtr)) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputAddress row stride colOffset cPtr) ⟨4,by decide,realBytes .f32 acc⟩ 4=.ok access ∧
      current+8≤steps ∧
      runState p profile thread O steps=
        exitResult p thread (outputResult p thread
          (outputPrefix (loopGuarded s k k.toNat) row stride colOffset cPtr 4) access) := by
  let guard:=loopGuarded s k k.toNat
  have limit:=loop_guard_at_limit k
  have hguard : runState p profile thread O (current+2)=guard :=
    loop_guard_of_prefix p profile thread O s k k.toNat current invariant.pc invariant.running
      invariant.counter invariant.inner hcurrent
  have guardStatus : guard.status=.running := by
    simp [guard,loopGuarded,limit,loopCompared,MachineState.write,MachineState.advance,invariant.running]
  have guardPC : guard.pc=36 := by
    simp [guard,loopGuarded,limit]
  have guardReg (r : Register) (hr : r≠0) : guard.registers r=s.registers r := by
    simp [guard,loopGuarded,limit,loopCompared,MachineState.write,MachineState.advance,PTX.put,hr]
  have computedPrefix:=output_run_of_guard p profile thread O guard row stride colOffset cPtr (current+2)
    guardPC guardStatus
    ((guardReg 8 (by decide)).trans hrow)
    ((guardReg 16 (by decide)).trans invariant.stride)
    ((guardReg 13 (by decide)).trans hcol)
    ((guardReg 12 (by decide)).trans hcptr) hguard 4 (by decide)
  let storeState:=outputPrefix guard row stride colOffset cPtr 4
  have runStore : runState p profile thread O (current+6)=storeState := computedPrefix
  have frame:=output_prefix_frame guard row stride colOffset cPtr 4 (by decide)
  have storePC : storeState.pc=40 := by
    dsimp only [storeState]
    rw [frame.1,guardPC]
  have storeStatus : storeState.status=.running := frame.2.1.trans guardStatus
  have storeAcc : storeState.registers 18=some (.real .f32 acc) :=
    (output_prefix_registers guard row stride colOffset cPtr).2.trans
      ((guardReg 18 (by decide)).trans invariant.accumulator)
  have storeStatusRun : (runState p profile thread O (current+6)).status=.running := by
    rw [runStore];exact storeStatus
  have beforeStore:=MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps (current+6) hexit storeStatusRun
  obtain ⟨next,evalStore,runNext⟩ := MachineState.run_unconditional_opcode_success_of_exit program
    (geometry p) thread profile (memory p) O steps (current+6) (.store outputStore)
    hexit beforeStore storeStatusRun (by
      change program[(runState p profile thread O (current+6)).pc]?=some ⟨none,.store outputStore⟩
      rw [runStore,storePC];rfl)
  change runState p profile thread O (current+7)=next at runNext
  change (runState p profile thread O (current+6)).evalStore
    (geometry p) thread (memory p) outputStore=.ok next at evalStore
  rw [runStore] at evalStore
  obtain ⟨raw,access,pointer,accessValid,result⟩ :=
    successful_output_store p thread storeState next acc storeAcc evalStore
  have targetRegister : storeState.registers 17=
      some (.bits 64 (outputAddress row stride colOffset cPtr)) :=
    (output_prefix_registers guard row stride colOffset cPtr).1
  have targetPointer : storeState.memoryPointer (geometry p) thread outputStore.address=
      .ok (outputAddress row stride colOffset cPtr) := by
    simp [outputStore,MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,
      targetRegister,pure,Except.pure,bind,Except.bind]
  have rawEq : raw=outputAddress row stride colOffset cPtr :=
    Except.ok.inj (pointer.symm.trans targetPointer)
  subst raw
  have runExit : runState p profile thread O (current+7)=outputResult p thread storeState access :=
    runNext.trans result
  have storedFrame:=output_result_frame p thread storeState access
  have exitStatus : (outputResult p thread storeState access).status=.running :=
    storedFrame.2.1.trans storeStatus
  have exitPC : (outputResult p thread storeState access).pc=41 := by
    rw [storedFrame.1,storePC]
  have hfinished:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (current+7)
    (outputResult p thread storeState access)
    (exitResult p thread (outputResult p thread storeState access)) (.scalar .exit)
    runExit exitStatus (by rw [exitPC];rfl) (by rfl)
  change runState p profile thread O (current+8)=_ at hfinished
  have beforeExit:=MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps (current+7) hexit (by
      change (runState p profile thread O (current+7)).status=.running
      rw [runExit];exact exitStatus)
  have finished : (runState p profile thread O (current+8)).status=.exited := by
    rw [hfinished];rfl
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O
    (current+8) (steps-(current+8)) finished
  have hindex : current+8+(steps-(current+8))=steps := by omega
  rw [hindex] at freeze
  change runState p profile thread O steps=runState p profile thread O (current+8) at freeze
  exact ⟨access,accessValid,by omega,freeze.trans hfinished⟩

theorem active_loop_entry (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (m n k : BitVec 32) (aPtr bPtr : BitVec 64)
    (hpc : s.pc=6) (hs : s.status=.running)
    (hn : s.registers 2=some (.bits 32 n)) (hk : s.registers 3=some (.bits 32 k))
    (ha : s.registers 10=some (.bits 64 aPtr)) (hb : s.registers 11=some (.bits 64 bPtr))
    (hrow : rowInactive p thread m=false) (hcol : colInactive p thread n=false)
    (h18 : runState p profile thread O 18=afterColGuard p thread s m n) :
    runState p profile thread O 27=initialPrefix p thread s m n k aPtr bPtr 9 ∧
    LoopInvariant (initialPrefix p thread s m n k aPtr bPtr 9) k 0 0
      (aPtr+rowProduct p thread k*4) (bPtr+colBytes p thread) (strideBytes n) := by
  have coordinates:=coordinate_prefix_frame p thread s 8 (by decide)
  have basePC : (afterColGuard p thread s m n).pc=18 := by
    simp only [afterColGuard,hcol,Bool.false_eq_true,reduceIte,afterColCompare,
      afterRowGuard,hrow,afterRowCompare,MachineState.write,MachineState.advance]
    rw [coordinates.1,hpc]
  have baseStatus : (afterColGuard p thread s m n).status=.running := by
    simpa only [afterColGuard,hcol,Bool.false_eq_true,reduceIte,afterColCompare,
      afterRowGuard,hrow,afterRowCompare,MachineState.write,MachineState.advance]
      using coordinates.2.1.trans hs
  have frame:=initial_prefix_frame p thread s m n k aPtr bPtr 9 (by decide)
  have registers:=initial_loop_registers p thread s m n k aPtr bPtr hrow hcol
  refine ⟨initial_prefix_of_dispatch p profile thread O s m n k aPtr bPtr
      hpc hs hn hk ha hb hrow hcol h18 9 (by decide),?_⟩
  refine ⟨?_,frame.2.1.trans baseStatus,registers.1,?_,registers.2.1,
    registers.2.2.2.1,registers.2.2.2.2.1,registers.2.2.2.2.2.1⟩
  · rw [frame.1,basePC]
  · exact (initial_keeps_parameter_registers p thread s m n k aPtr bPtr 5 hrow hcol).trans hk

theorem complete_active_path (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (s : MachineState)
    (m n k : BitVec 32) (aPtr bPtr cPtr : BitVec 64)
    (hexit : (runState p profile thread O steps).status=.exited)
    (hpc : s.pc=6) (hs : s.status=.running)
    (hn : s.registers 2=some (.bits 32 n)) (hk : s.registers 3=some (.bits 32 k))
    (ha : s.registers 10=some (.bits 64 aPtr)) (hb : s.registers 11=some (.bits 64 bPtr))
    (hc : s.registers 12=some (.bits 64 cPtr))
    (hrow : rowInactive p thread m=false) (hcol : colInactive p thread n=false)
    (h18 : runState p profile thread O 18=afterColGuard p thread s m n) :
    ∃ (history : List IterationData) (write : MemoryAccess SymbolicByte),
      history.length=k.toNat ∧
      HistoryValid p thread O (initialPrefix p thread s m n k aPtr bPtr 9) k
        (aPtr+rowProduct p thread k*4) (bPtr+colBytes p thread) (strideBytes n) history ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputAddress (rowWord p thread) (strideBytes n) (colBytes p thread) cPtr)
        ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩ 4=.ok write ∧
      35+9*k.toNat≤steps ∧
      runState p profile thread O steps=
        exitResult p thread (outputResult p thread
          (outputPrefix
            (loopGuarded
              (historyState p thread (initialPrefix p thread s m n k aPtr bPtr 9) k
                (aPtr+rowProduct p thread k*4) (bPtr+colBytes p thread) (strideBytes n) history)
              k k.toNat)
            (rowWord p thread) (strideBytes n) (colBytes p thread) cPtr 4) write) := by
  let entry:=initialPrefix p thread s m n k aPtr bPtr 9
  let a0:=aPtr+rowProduct p thread k*4
  let b0:=bPtr+colBytes p thread
  let stride:=strideBytes n
  obtain ⟨runEntry,base⟩:=active_loop_entry p profile thread O s m n k aPtr bPtr
    hpc hs hn hk ha hb hrow hcol h18
  obtain ⟨history,hlen,hvalid,runHistory⟩ :=
    complete_loop_prefix p profile thread O steps entry k a0 b0 stride hexit runEntry base k.toNat (by omega)
  have invariant:=history_invariant p thread O entry k a0 b0 stride base history hvalid
  have atLimit : LoopInvariant (historyState p thread entry k a0 b0 stride history)
      k k.toNat (historyAccumulator history)
      (pointerAfter a0 4 k.toNat) (pointerAfter b0 stride k.toNat) stride := by
    simpa only [hlen] using invariant
  have preserved (r : Register) (h0 : r≠0) (h19 : r≠19) (h20 : r≠20)
      (h18 : r≠18) (h14 : r≠14) (h15 : r≠15) (h9 : r≠9) :
      (historyState p thread entry k a0 b0 stride history).registers r=entry.registers r :=
    history_register_frame p thread O entry k a0 b0 stride history hvalid r h0 h19 h20 h18 h14 h15 h9
  have registers:=initial_loop_registers p thread s m n k aPtr bPtr hrow hcol
  have histRow : (historyState p thread entry k a0 b0 stride history).registers 8=
      some (.bits 32 (rowWord p thread)) :=
    (preserved 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      registers.2.2.2.2.2.2.2
  have histCol : (historyState p thread entry k a0 b0 stride history).registers 13=
      some (.bits 64 (colBytes p thread)) :=
    (preserved 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      registers.2.2.1
  have histCPtr : (historyState p thread entry k a0 b0 stride history).registers 12=
      some (.bits 64 cPtr) :=
    (preserved 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((initial_keeps_parameter_registers p thread s m n k aPtr bPtr 2 hrow hcol).trans hc)
  obtain ⟨write,access,bound,result⟩ :=
    finish_of_loop_limit p profile thread O steps (27+9*k.toNat)
      (historyState p thread entry k a0 b0 stride history) k (historyAccumulator history)
      (pointerAfter a0 4 k.toNat) (pointerAfter b0 stride k.toNat) stride
      (rowWord p thread) (colBytes p thread) cPtr hexit runHistory atLimit histRow histCol histCPtr
  exact ⟨history,write,hlen,hvalid,access,by omega,result⟩

theorem raw_parameter_frame (raw : RawParameters) (p : Params) (thread : ThreadCoord (geometry p)) :
    (raw.state p thread).pc=6 ∧ (raw.state p thread).status=.running ∧
    (raw.state p thread).query=6 ∧ (raw.state p thread).instruction=7 :=
  parameter_prefix_frame p thread raw.answers 6 (by decide)

theorem raw_parameter_registers (raw : RawParameters) (p : Params) (thread : ThreadCoord (geometry p)) :
    (raw.state p thread).registers 10=some (.bits 64 raw.aPtr) ∧
    (raw.state p thread).registers 11=some (.bits 64 raw.bPtr) ∧
    (raw.state p thread).registers 12=some (.bits 64 raw.cPtr) ∧
    (raw.state p thread).registers 1=some (.bits 32 raw.m) ∧
    (raw.state p thread).registers 2=some (.bits 32 raw.n) ∧
    (raw.state p thread).registers 3=some (.bits 32 raw.k) := by
  exact ⟨(parameter_prefix_register p thread raw.answers 0).trans (congrArg some raw.aValue),
    (parameter_prefix_register p thread raw.answers 1).trans (congrArg some raw.bValue),
    (parameter_prefix_register p thread raw.answers 2).trans (congrArg some raw.cValue),
    (parameter_prefix_register p thread raw.answers 3).trans (congrArg some raw.mValue),
    (parameter_prefix_register p thread raw.answers 4).trans (congrArg some raw.nValue),
    (parameter_prefix_register p thread raw.answers 5).trans (congrArg some raw.kValue)⟩

theorem complete_raw_parameters (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ raw : RawParameters,
      (∀ slot,O slot.val=.scalar (raw.answers slot).value) ∧
      runState p profile thread O 6=raw.state p thread := by
  obtain ⟨answers,ho,hstates⟩:=complete_parameter_normal_form p profile thread O steps hexit
  obtain ⟨aPtr,ha⟩:=unsigned64_shape (answers 0).value (answers 0).typed
  obtain ⟨bPtr,hb⟩:=unsigned64_shape (answers 1).value (answers 1).typed
  obtain ⟨cPtr,hc⟩:=unsigned64_shape (answers 2).value (answers 2).typed
  obtain ⟨m,hm⟩:=unsigned32_shape (answers 3).value (answers 3).typed
  obtain ⟨n,hn⟩:=unsigned32_shape (answers 4).value (answers 4).typed
  obtain ⟨k,hk⟩:=unsigned32_shape (answers 5).value (answers 5).typed
  exact ⟨⟨answers,aPtr,bPtr,cPtr,m,n,k,ha,hb,hc,hm,hn,hk⟩,ho,hstates 6 (by decide)⟩

theorem complete_row_out_path (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (s : MachineState) (m : BitVec 32)
    (hexit : (runState p profile thread O steps).status=.exited)
    (hs : s.status=.running) (hout : rowInactive p thread m=true)
    (h16 : runState p profile thread O 16=afterRowGuard p thread s m) :
    17≤steps ∧ runState p profile thread O steps=exitResult p thread (afterRowGuard p thread s m) := by
  have coordinates:=coordinate_prefix_frame p thread s 8 (by decide)
  have status16 : (afterRowGuard p thread s m).status=.running := by
    simpa only [afterRowGuard,hout,reduceIte,afterRowCompare,
      MachineState.write,MachineState.advance] using coordinates.2.1.trans hs
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p) O
    steps 16 hexit (by
      change (runState p profile thread O 16).status=.running
      rw [h16];exact status16)
  have run17:=row_out_of_range_exits p profile thread O s m hs hout h16
  have exit17 : (runState p profile thread O 17).status=.exited := by rw [run17];rfl
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O 17 (steps-17) exit17
  have hindex : 17+(steps-17)=steps := by omega
  rw [hindex] at freeze
  change runState p profile thread O steps=runState p profile thread O 17 at freeze
  exact ⟨by omega,freeze.trans run17⟩

theorem complete_col_out_path (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (s : MachineState) (m n : BitVec 32)
    (hexit : (runState p profile thread O steps).status=.exited)
    (hs : s.status=.running) (hrow : rowInactive p thread m=false) (hout : colInactive p thread n=true)
    (h18 : runState p profile thread O 18=afterColGuard p thread s m n) :
    19≤steps ∧ runState p profile thread O steps=exitResult p thread (afterColGuard p thread s m n) := by
  have coordinates:=coordinate_prefix_frame p thread s 8 (by decide)
  have status18 : (afterColGuard p thread s m n).status=.running := by
    simpa only [afterColGuard,hout,reduceIte,afterColCompare,
      afterRowGuard,hrow,Bool.false_eq_true,afterRowCompare,MachineState.write,MachineState.advance]
      using coordinates.2.1.trans hs
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p) O
    steps 18 hexit (by
      change (runState p profile thread O 18).status=.running
      rw [h18];exact status18)
  have run19:=col_out_of_range_exits p profile thread O s m n hs hrow hout h18
  have exit19 : (runState p profile thread O 19).status=.exited := by rw [run19];rfl
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O 19 (steps-19) exit19
  have hindex : 19+(steps-19)=steps := by omega
  rw [hindex] at freeze
  change runState p profile thread O steps=runState p profile thread O 19 at freeze
  exact ⟨by omega,freeze.trans run19⟩

theorem complete_run_normal_form (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ data : ThreadData,
      data.ParameterOracle O ∧ data.Valid p thread O ∧
      data.steps≤steps ∧ runState p profile thread O steps=data.finalState p thread := by
  obtain ⟨raw,ho,hstart⟩:=complete_raw_parameters p profile thread O steps hexit
  have frame:=raw_parameter_frame raw p thread
  have registers:=raw_parameter_registers raw p thread
  have coordinates:=complete_coordinates p profile thread O steps hexit 8 (by decide)
  rw [hstart] at coordinates
  have rowRun:=row_guard_of_coordinate_prefix p profile thread O (raw.state p thread) raw.m
    frame.1 frame.2.1 registers.2.2.2.1 coordinates
  cases hrow : rowInactive p thread raw.m with
  | true=>
    obtain ⟨bound,result⟩:=complete_row_out_path p profile thread O steps (raw.state p thread) raw.m
      hexit frame.2.1 hrow rowRun
    exact ⟨⟨raw,.rowOut⟩,ho,hrow,bound,result⟩
  | false=>
    have colRun:=col_guard_of_row_prefix p profile thread O (raw.state p thread) raw.m raw.n
      frame.1 frame.2.1 registers.2.2.2.2.1 hrow rowRun
    cases hcol : colInactive p thread raw.n with
    | true=>
      obtain ⟨bound,result⟩:=complete_col_out_path p profile thread O steps (raw.state p thread) raw.m raw.n
        hexit frame.2.1 hrow hcol colRun
      exact ⟨⟨raw,.colOut⟩,ho,⟨hrow,hcol⟩,bound,result⟩
    | false=>
      obtain ⟨history,write,hlen,hvalid,haccess,bound,result⟩ :=
        complete_active_path p profile thread O steps (raw.state p thread) raw.m raw.n raw.k
          raw.aPtr raw.bPtr raw.cPtr hexit frame.1 frame.2.1
          registers.2.2.2.2.1 registers.2.2.2.2.2 registers.1 registers.2.1 registers.2.2.1 hrow hcol colRun
      exact ⟨⟨raw,.active history write⟩,ho,⟨hrow,hcol,hlen,hvalid,haccess⟩,bound,result⟩

#print axioms tail_source_fetch
#print axioms actual_tail_step
#print axioms tail_prefix_frame
#print axioms tail_registers
#print axioms tail_register_frame
#print axioms tail_run_of_reads
#print axioms input_pointer_of_register
#print axioms input_read_destination
#print axioms input_read_register_frame
#print axioms input_read_event
#print axioms complete_loop_iteration
#print axioms iteration_frame
#print axioms iteration_updated_registers
#print axioms iteration_register_frame
#print axioms iteration_invariant
#print axioms complete_iteration_data
#print axioms history_invariant
#print axioms complete_loop_prefix
#print axioms history_register_frame
#print axioms history_metadata
#print axioms iteration_events
#print axioms history_events
#print axioms output_source_fetch
#print axioms actual_output_step
#print axioms output_prefix_frame
#print axioms output_prefix_registers
#print axioms output_run_of_guard
#print axioms successful_output_store
#print axioms output_result_frame
#print axioms finish_of_loop_limit
#print axioms active_loop_entry
#print axioms complete_active_path
#print axioms raw_parameter_frame
#print axioms raw_parameter_registers
#print axioms complete_raw_parameters
#print axioms complete_row_out_path
#print axioms complete_col_out_path
#print axioms complete_run_normal_form

end ScalarMatmul
