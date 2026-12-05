import Kernels.FlashAttention.OutputWriteProof
namespace FlashAttention
open PTX.Model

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

def allocation : Buffer → Nat
  | .q=>0 | .k=>1 | .v=>2 | .o=>3

def elementAddress (p : Params) (buffer : Buffer) (i : Nat) : BitVec 64 :=
  p.pointer buffer+BitVec.ofNat 64 (4*i)

theorem row_elements_closed (p : Params) (thread : ThreadCoord (geometry p))
    (nowrap : p.gridRows*p.blockRows≤2^32) :
    rowElements p thread=BitVec.ofNat 64 (row p thread*p.d.toNat) := by
  simp only [rowElements,integerWideProduct,Bool.false_eq_true,reduceIte]
  have hr : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread nowrap
  rw [hr]

theorem column_bytes_closed (p : Params) (thread : ThreadCoord (geometry p))
    (nowrap : p.gridCols*p.blockCols≤2^32) :
    colBytes p thread=BitVec.ofNat 64 (4*col p thread) := by
  simp only [colBytes,integerWideProduct,Bool.false_eq_true,reduceIte]
  have hc : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread nowrap
  rw [hc]
  change BitVec.ofNat 64 (col p thread*4)=_
  congr 1
  omega

theorem expected_output_closed (p : Params) (thread : ThreadCoord (geometry p))
    (rowNoWrap : p.gridRows*p.blockRows≤2^32) (colNoWrap : p.gridCols*p.blockCols≤2^32) :
    expectedOutputAddress p thread=elementAddress p .o (row p thread*p.d.toNat+col p thread) := by
  rw [expectedOutputAddress,row_elements_closed p thread rowNoWrap,column_bytes_closed p thread colNoWrap]
  change p.o+(BitVec.ofNat 64 (row p thread*p.d.toNat)*BitVec.ofNat 64 4+BitVec.ofNat 64 (4*col p thread))=_
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add]
  simp only [elementAddress,Params.pointer]
  congr 2 <;> simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem active_row_lt (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.gridRows*p.blockRows≤2^32) (hi : rowInactive p thread p.m=false) :
    row p thread<p.m.toNat := by
  have hword : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread hbound
  change decide (p.m.toNat≤(rowWord p thread).toNat)=false at hi
  have hn:=of_decide_eq_false hi
  omega

theorem active_col_lt (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.gridCols*p.blockCols≤2^32) (hi : colInactive p thread p.d=false) :
    col p thread<p.d.toNat := by
  have hword : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread hbound
  change decide (p.d.toNat≤(colWord p thread).toNat)=false at hi
  have hn:=of_decide_eq_false hi
  omega
theorem matrix_cell_lt {rows cols r c : Nat} (hr : r<rows) (hc : c<cols) :
    r*cols+c<rows*cols := by
  calc
    r*cols+c<r*cols+cols := Nat.add_lt_add_left hc _
    _=(r+1)*cols := (Nat.succ_mul _ _).symm
    _≤rows*cols := Nat.mul_le_mul_right cols hr
#print axioms row_lt_launch
#print axioms col_lt_launch
#print axioms row_word_no_wrap
#print axioms col_word_no_wrap
#print axioms coordinates_injective
#print axioms row_elements_closed
#print axioms column_bytes_closed
#print axioms expected_output_closed
#print axioms active_row_lt
#print axioms active_col_lt
#print axioms matrix_cell_lt
theorem element_address_nat (p : Params) (buffer : Buffer) (i : Fin (p.elements buffer))
    (hw : (p.pointer buffer).toNat+4*p.elements buffer≤2^64) :
    (elementAddress p buffer i.val).toNat=(p.pointer buffer).toNat+4*i.val := by
  have hi:=i.isLt
  have hoff : 4*i.val<2^64:=by omega
  have hbound : (p.pointer buffer).toNat+4*i.val<2^64:=by omega
  simp only [elementAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hoff,Nat.mod_eq_of_lt hbound]


theorem pre_output_byte_layout (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (delta : Nat) (hdelta : delta<4*p.elements .o) :
    (memory (initial:=initial) p).layout ⟨.global p.launch.device,BitVec.ofNat 64 (p.o.toNat+delta)⟩=some ⟨3,delta⟩ := by
  have hn:=pre.noWrap .o
  change p.o.toNat+4*p.elements .o≤2^64 at hn
  have hmod : (p.o.toNat+delta)%18446744073709551616=p.o.toNat+delta:=Nat.mod_eq_of_lt (by omega)
  have hmem : p.o.toNat≤p.o.toNat+delta ∧ p.o.toNat+delta<p.o.toNat+4*p.elements .o:=by omega
  have separate (other : Buffer) (hne : other≠.o) :
      ¬((p.pointer other).toNat≤p.o.toNat+delta ∧
        p.o.toNat+delta<(p.pointer other).toNat+4*p.elements other) := by
    have hsep:=pre.disjoint other .o hne
    change p.elements other=0 ∨ p.elements .o=0 ∨
      (p.pointer other).toNat+4*p.elements other≤p.o.toNat ∨
      p.o.toNat+4*p.elements .o≤(p.pointer other).toNat at hsep
    rcases hsep with hz | hz | hleft | hright <;> omega
  have hq:=separate .q (by decide)
  have hk:=separate .k (by decide)
  have hv:=separate .v (by decide)
  simp only [Params.pointer,Params.elements] at hmem hq hk hv
  simp [memory,Params.pointer,Params.elements,BitVec.toNat_ofNat,hmod,hmem,hq,hk,hv]

theorem output_access_allocation (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false)
    (access : MemoryAccess SymbolicByte) (hspace : access.footprint.space=.global p.launch.device)
    (hbase : access.footprint.base=expectedOutputAddress p thread) (hsize : access.footprint.size=4)
    (byte : PhysicalByte) (value : SymbolicByte) (h : access.atPhysical (memory (initial:=initial) p).layout byte value) :
    byte.allocation=3 := by
  have hr:=active_row_lt p thread pre.rowNoWrap hrow
  have hc:=active_col_lt p thread pre.colNoWrap hcol
  let cell : Fin (p.elements .o):=⟨row p thread*p.d.toNat+col p thread,matrix_cell_lt hr hc⟩
  have hpointer : access.footprint.base=elementAddress p .o cell.val :=
    hbase.trans (expected_output_closed p thread pre.rowNoWrap pre.colNoWrap)
  have hnat:=element_address_nat p .o cell (pre.noWrap .o)
  obtain ⟨address,hvalue,hlayout⟩:=h
  have contained : access.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have haddrspace:=contained.1.trans hspace
  have bounds:=contained.2
  rw [hpointer,hnat,hsize] at bounds
  let delta:=address.offset.toNat-p.o.toNat
  have hdelta : delta<4*p.elements .o := by
    have hi:=cell.isLt
    simp only [Params.pointer] at bounds
    dsimp [delta]
    omega
  have hoff : p.o.toNat+delta=address.offset.toNat := by
    simp only [Params.pointer] at bounds
    dsimp [delta]
    omega
  have ho : address.offset=BitVec.ofNat 64 (p.o.toNat+delta) := by
    apply BitVec.eq_of_toNat_eq
    change address.offset.toNat=(p.o.toNat+delta)%2^64
    rw [hoff,Nat.mod_eq_of_lt address.offset.isLt]
  have ha : address=⟨.global p.launch.device,BitVec.ofNat 64 (p.o.toNat+delta)⟩ := by
    cases address;simp_all
  have hout : (memory (initial:=initial) p).layout address=some ⟨3,delta⟩ := by
    rw [ha]
    exact pre_output_byte_layout p initial q k v alpha pre delta hdelta
  exact congrArg PhysicalByte.allocation (Option.some.inj (hlayout.symm.trans hout))

theorem complete_write_output_allocation (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=3 := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  obtain ⟨thread,hrow,hcol,hspace,hbase,hsize⟩:=complete_graph_write_shape p profile initial q k v alpha pre e consistent complete
    rf co sc id op access hm hw
  exact output_access_allocation p initial q k v alpha pre thread hrow hcol access hspace hbase hsize byte value hphysical
#print axioms element_address_nat
#print axioms pre_output_byte_layout
#print axioms output_access_allocation
#print axioms complete_write_output_allocation

theorem complete_readonly_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (allocation offset id : Nat) (outside : allocation≠3) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨allocation,offset⟩ value := by
  intro hw
  exact outside (complete_write_output_allocation p profile initial q k v alpha pre e consistent complete rf co sc id _ value hw)

theorem complete_readonly_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (allocation offset id : Nat) (outside : allocation≠3) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨allocation,offset⟩ := by
  rintro (⟨w,value,hw,_,_⟩ | ⟨w,z,value,other,hw,_,_,_⟩)
  · exact complete_readonly_unwritten p profile initial q k v alpha pre e consistent complete rf co sc allocation offset w outside value hw
  · exact complete_readonly_unwritten p profile initial q k v alpha pre e consistent complete rf co sc allocation offset w outside value hw

theorem consistent_readonly_byte (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) (outside : byte.allocation≠3)
    (read : (w.graph e).toByteGraph.reads id byte value) : value=initial byte := by
  have laws:=constraints.enabled_memory_laws
    (complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers)
  cases byte with
  | mk allocation offset=>
    have untainted:=complete_readonly_untainted p profile initial q k v alpha pre e consistent complete w.rf w.co w.sc
      (w.cause e) allocation offset id outside
    exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
      laws.sources laws.values id ⟨allocation,offset⟩ value read untainted
      (fun write written=>complete_readonly_unwritten p profile initial q k v alpha pre e consistent complete
        w.rf w.co w.sc allocation offset write outside written)
#print axioms complete_readonly_unwritten
#print axioms complete_readonly_untainted
#print axioms consistent_readonly_byte
end FlashAttention
