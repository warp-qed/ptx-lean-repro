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

end ScalarMatmul
