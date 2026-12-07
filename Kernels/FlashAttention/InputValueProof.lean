import Kernels.FlashAttention.BufferLayoutProof
namespace FlashAttention
open PTX.Model

noncomputable def bufferAccess (p : Params) (buffer : Buffer) (i : Fin (p.elements buffer)) (value : ℝ)
    (hw : (p.pointer buffer).toNat+4*p.elements buffer≤2^64) : MemoryAccess SymbolicByte :=
  ⟨⟨.global p.launch.device,elementAddress p buffer i.val,4,by decide,by
      rw [element_address_nat p buffer i hw];have hi:=i.isLt;omega⟩,realBytes .f32 value⟩
theorem buffer_byte_address (p : Params) (buffer : Buffer) (i : Fin (p.elements buffer)) (value : ℝ)
    (hw : (p.pointer buffer).toNat+4*p.elements buffer≤2^64) (j : Fin 4) :
    (bufferAccess p buffer i value hw).footprint.byteAt j=
      ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+4*i.val+j.val)⟩ := by
  simp only [bufferAccess,Footprint.byteAt,element_address_nat p buffer i hw]

theorem pre_buffer_layout (p : Params) (initial : InitialMemory) (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (buffer : Buffer)
    (delta : Nat) (hdelta : delta<4*p.elements buffer) :
    (memory (initial:=initial) p).layout ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+delta)⟩=
      some ⟨allocation buffer,delta⟩ := by
  have hn:=pre.noWrap buffer
  have hmod : ((p.pointer buffer).toNat+delta)%18446744073709551616=(p.pointer buffer).toNat+delta :=
    Nat.mod_eq_of_lt (by omega)
  have hmem : (p.pointer buffer).toNat≤(p.pointer buffer).toNat+delta ∧
      (p.pointer buffer).toNat+delta<(p.pointer buffer).toNat+4*p.elements buffer := by omega
  have separate (other : Buffer) (hne : other≠buffer) :
      ¬((p.pointer other).toNat≤(p.pointer buffer).toNat+delta ∧
        (p.pointer buffer).toNat+delta<(p.pointer other).toNat+4*p.elements other) := by
    have hh:=pre.disjoint other buffer hne
    rcases hh with hz | hz | hleft | hright <;> omega
  cases buffer with
  | q=>
    simp only [Params.pointer,Params.elements] at hmod hmem
    simp [memory,Params.pointer,Params.elements,allocation,BitVec.toNat_ofNat,hmod,hmem]
  | k=>
    have hnotQ:=separate .q (by decide)
    simp only [Params.pointer,Params.elements] at hmod hmem hnotQ
    simp [memory,Params.pointer,Params.elements,allocation,BitVec.toNat_ofNat,hmod,hmem,hnotQ]
  | v=>
    have hnotQ:=separate .q (by decide)
    have hnotK:=separate .k (by decide)
    simp only [Params.pointer,Params.elements] at hmod hmem hnotQ hnotK
    simp [memory,Params.pointer,Params.elements,allocation,BitVec.toNat_ofNat,hmod,hmem,hnotQ,hnotK]
  | o=>
    simpa only [Params.pointer,allocation] using pre_output_byte_layout p initial q k v alpha pre delta hdelta

theorem buffer_byte_resolves (p : Params) (initial : InitialMemory) (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (buffer : Buffer)
    (i : Fin (p.elements buffer)) (value : ℝ) (j : Fin 4) :
    (memory (initial:=initial) p).layout ((bufferAccess p buffer i value (pre.noWrap buffer)).footprint.byteAt j)=
      some ⟨allocation buffer,4*i.val+j.val⟩ := by
  rw [buffer_byte_address]
  simpa only [Nat.add_assoc] using pre_buffer_layout p initial q k v alpha pre buffer (4*i.val+j.val)
    (by have hi:=i.isLt;have hj:=j.isLt;omega)


theorem buffer_access_valid (p : Params) (initial : InitialMemory) (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (buffer : Buffer) (i : Fin (p.elements buffer)) (value : ℝ) :
    MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
      (elementAddress p buffer i.val) ⟨4,by decide,realBytes .f32 value⟩ 4=
      .ok (bufferAccess p buffer i value (pre.noWrap buffer)) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory (initial:=initial) p) ((geometry p).threadId thread) .global
    (elementAddress p buffer i.val) _ 4 ⟨.global p.launch.device,elementAddress p buffer i.val⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncate64,
      geometry,LaunchGeometry.threadId]
  · decide
  · rw [element_address_nat p buffer i (pre.noWrap buffer)]
    simp [Nat.add_mod,pre.aligned buffer (by have hi:=i.isLt;omega)]
  · change (elementAddress p buffer i.val).toNat%4=0
    rw [element_address_nat p buffer i (pre.noWrap buffer)]
    simp [Nat.add_mod,pre.aligned buffer (by have hi:=i.isLt;omega)]
  · intro j
    have hj : j.val<4:=j.isLt
    have hj64 : j.val%18446744073709551616=j.val:=Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,
      BitVec.add_def,hj64]
  · intro j
    change ((memory (initial:=initial) p).layout ((bufferAccess p buffer i value (pre.noWrap buffer)).footprint.byteAt j)).isSome=true
    rw [buffer_byte_resolves p initial q k v alpha pre buffer i value j];rfl


#print axioms buffer_byte_address
#print axioms pre_buffer_layout
#print axioms buffer_byte_resolves
#print axioms buffer_access_valid

theorem matrixByte_cell {rows cols : Nat} (matrix : Matrix rows cols)
    (row : Fin rows) (col : Fin cols) (byte : Fin 4)
    (hindex : 4*(row.val*cols+col.val)+byte.val<4*(rows*cols)) :
    matrixByte rows cols matrix ⟨4*(row.val*cols+col.val)+byte.val,hindex⟩=
      realBytes .f32 (matrix row col) byte := by
  have hcols : 0<cols:=Nat.zero_lt_of_lt col.isLt
  have hcell : (4*(row.val*cols+col.val)+byte.val)/4=row.val*cols+col.val:=by have hb:=byte.isLt;omega
  have hbyte : (4*(row.val*cols+col.val)+byte.val)%4=byte.val:=by have hb:=byte.isLt;omega
  have hrow : (row.val*cols+col.val)/cols=row.val := by
    rw [Nat.add_comm,Nat.mul_comm row.val cols,Nat.add_mul_div_left _ _ hcols,Nat.div_eq_of_lt col.isLt]
    omega
  have hcol : (row.val*cols+col.val)%cols=col.val := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt col.isLt]
  simp [matrixByte,hcell,hbyte,hrow,hcol]
  congr 1

theorem pre_q_cell_bytes (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (row : Fin p.m.toNat) (col : Fin p.d.toNat) (byte : Fin 4) :
    initial ⟨0,4*(row.val*p.d.toNat+col.val)+byte.val⟩=realBytes .f32 (q row col) byte := by
  have hcell:=matrix_cell_lt row.isLt col.isLt
  have hindex : 4*(row.val*p.d.toNat+col.val)+byte.val<4*(p.m.toNat*p.d.toNat):=by have hb:=byte.isLt;omega
  exact (pre.inputQ ⟨_,hindex⟩).trans (matrixByte_cell q row col byte hindex)

theorem pre_k_cell_bytes (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (row : Fin p.n.toNat) (col : Fin p.d.toNat) (byte : Fin 4) :
    initial ⟨1,4*(row.val*p.d.toNat+col.val)+byte.val⟩=realBytes .f32 (k row col) byte := by
  have hcell:=matrix_cell_lt row.isLt col.isLt
  have hindex : 4*(row.val*p.d.toNat+col.val)+byte.val<4*(p.n.toNat*p.d.toNat):=by have hb:=byte.isLt;omega
  exact (pre.inputK ⟨_,hindex⟩).trans (matrixByte_cell k row col byte hindex)

theorem pre_v_cell_bytes (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (row : Fin p.n.toNat) (col : Fin p.d.toNat) (byte : Fin 4) :
    initial ⟨2,4*(row.val*p.d.toNat+col.val)+byte.val⟩=realBytes .f32 (v row col) byte := by
  have hcell:=matrix_cell_lt row.isLt col.isLt
  have hindex : 4*(row.val*p.d.toNat+col.val)+byte.val<4*(p.n.toNat*p.d.toNat):=by have hb:=byte.isLt;omega
  exact (pre.inputV ⟨_,hindex⟩).trans (matrixByte_cell v row col byte hindex)
#print axioms matrixByte_cell
#print axioms pre_q_cell_bytes
#print axioms pre_k_cell_bytes
#print axioms pre_v_cell_bytes

/-- The initialized-byte premise is discharged from Pre.inputQ/K/V above;
the load payload is constrained by the unchanged same-graph memory laws. -/
theorem consistent_buffer_read_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (buffer : Buffer) (cell : Fin (p.elements buffer)) (value expected : ℝ)
    (outside : allocation buffer≠3)
    (initialized : ∀ byte : Fin 4,initial ⟨allocation buffer,4*cell.val+byte.val⟩=realBytes .f32 expected byte)
    (hm : (w.graph e).memory? id=some operation)
    (hr : operation.read=some (bufferAccess p buffer cell value (pre.noWrap buffer))) : value=expected := by
  apply represented_real_unique .f32 (realBytes .f32 value) value expected
  · exact realBytes_represents .f32 value
  · intro byte
    have hread : (w.graph e).toByteGraph.reads id ⟨allocation buffer,4*cell.val+byte.val⟩ (realBytes .f32 value byte) :=
      ⟨operation,hm,bufferAccess p buffer cell value (pre.noWrap buffer),hr,
        (bufferAccess p buffer cell value (pre.noWrap buffer)).footprint.byteAt byte,
        MemoryAccess.atAddress_byteAt (bufferAccess p buffer cell value (pre.noWrap buffer)) byte,
        buffer_byte_resolves p initial q k v alpha pre buffer cell value byte⟩
    exact (consistent_readonly_byte p profile initial q k v alpha pre e consistent complete w constraints
      id ⟨allocation buffer,4*cell.val+byte.val⟩ (realBytes .f32 value byte) outside hread).trans (initialized byte)
#print axioms consistent_buffer_read_value

theorem consistent_actual_load_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (current : Nat) (s : MachineState) (load : ScalarLoad)
    (buffer : Buffer) (cell : Fin (p.elements buffer)) (expected : ℝ)
    (outside : allocation buffer≠3)
    (initialized : ∀ byte : Fin 4,initial ⟨allocation buffer,4*cell.val+byte.val⟩=realBytes .f32 expected byte)
    (hcurrent : runState (initial:=initial) p profile thread (e.execution.oracle thread) current=s)
    (running : s.status=.running) (source : program[s.pc]?=some ⟨none,.load load⟩)
    (htype : load.type=.float .f32) (hspace : load.space=.global)
    (pointer : s.memoryPointer (geometry p) thread load.address=.ok (elementAddress p buffer cell.val)) :
    e.execution.oracle thread s.query=.scalar (.real .f32 expected) := by
  have hrunStatus : (runState (initial:=initial) p profile thread (e.execution.oracle thread) current).status=.running := by
    rw [hcurrent];exact running
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory (initial:=initial) p)
    (e.execution.oracle thread) (e.execution.steps thread) current (complete thread) hrunStatus
  obtain ⟨next,heval,hrun⟩:=MachineState.run_unconditional_load_success_of_exit program
    (geometry p) thread profile (memory (initial:=initial) p) (e.execution.oracle thread) (e.execution.steps thread) current load
    (complete thread) before hrunStatus (by
      change program[(runState p profile thread (e.execution.oracle thread) current).pc]?=some ⟨none,.load load⟩
      rw [hcurrent];exact source)
  change runState (initial:=initial) p profile thread (e.execution.oracle thread) (current+1)=next at hrun
  change (runState (initial:=initial) p profile thread (e.execution.oracle thread) current).evalLoad
    (geometry p) thread (memory (initial:=initial) p) (e.execution.oracle thread) load=.ok next at heval
  rw [hcurrent] at heval
  obtain ⟨raw,value,encoded,access,hpointer,horacle,typed,hencode,_,_,haccess,_,_,hn⟩:=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory (initial:=initial) p) (e.execution.oracle thread) load heval
  have oracleRead:=MachineState.readLoadValue_oracle_of_nonparam
    (memory (initial:=initial) p) ((geometry p).threadId thread) (e.execution.oracle thread)
    s.query load.space raw load.type value (by rw [hspace];decide) (by rw [hspace];rfl) horacle
  have hraw : raw=elementAddress p buffer cell.val:=Except.ok.inj (hpointer.symm.trans pointer)
  subst raw
  rw [htype] at typed hencode
  obtain ⟨value,rfl⟩:=real32_shape value typed
  change some (⟨4,by decide,realBytes .f32 value⟩ : EncodedScalar)=some encoded at hencode
  cases hencode
  rw [hspace] at haccess
  have heq : access=bufferAccess p buffer cell value (pre.noWrap buffer) :=
    Except.ok.inj (haccess.symm.trans (buffer_access_valid p initial q k v alpha pre thread buffer cell value))
  subst access
  let operation : MemoryOperation SymbolicByte:=
    ⟨.gpuThread ((geometry p).threadId thread),.load,load.attributes,
      some (bufferAccess p buffer cell value (pre.noWrap buffer)),none⟩
  let event : Event SymbolicByte:=⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,.memory operation⟩
  have hnextEvents : next.events=s.events++[event] := by rw [hn,MachineState.writeMemoryValue_events];rfl
  have hprefix : event∈(runState (initial:=initial) p profile thread (e.execution.oracle thread) (current+1)).events := by
    rw [hrun,hnextEvents]
    simp
  have ht:=MachineState.run_event_mem_of_le program (geometry p) thread profile (memory (initial:=initial) p)
    (e.execution.oracle thread) consistent.1.instructions (current+1) (e.execution.steps thread)
    (by omega) event hprefix
  have hrawEvent : event∈e.execution.events:=(e.execution.event_mem event).mpr ⟨thread,ht⟩
  have hevent:=raw_event_in_observed p profile initial e event hrawEvent
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hevent
  have hm : (w.graph e).memory? id=some operation := by
    change e.events[id]?.bind Event.memory?=some operation
    rw [hid]
    rfl
  have hvalue:=consistent_buffer_read_value p profile initial q k v alpha pre e consistent complete w constraints
    id operation buffer cell value expected outside initialized hm rfl
  simpa only [hvalue] using oracleRead
#print axioms consistent_actual_load_value

theorem consistent_q_load_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (current : Nat) (s : MachineState) (load : ScalarLoad)
    (row : Fin p.m.toNat) (col : Fin p.d.toNat)
    (hcurrent : runState (initial:=initial) p profile thread (e.execution.oracle thread) current=s)
    (running : s.status=.running) (source : program[s.pc]?=some ⟨none,.load load⟩)
    (htype : load.type=.float .f32) (hspace : load.space=.global)
    (pointer : s.memoryPointer (geometry p) thread load.address=
      .ok (elementAddress p .q (row.val*p.d.toNat+col.val))) :
    e.execution.oracle thread s.query=.scalar (.real .f32 (q row col)) := by
  exact consistent_actual_load_value p profile initial q k v alpha pre e consistent complete w constraints
    thread current s load .q ⟨row.val*p.d.toNat+col.val,matrix_cell_lt row.isLt col.isLt⟩ (q row col) (by decide)
    (fun byte=>pre_q_cell_bytes p initial q k v alpha pre row col byte)
    hcurrent running source htype hspace pointer
#print axioms consistent_q_load_value

theorem consistent_k_load_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (current : Nat) (s : MachineState) (load : ScalarLoad)
    (row : Fin p.n.toNat) (col : Fin p.d.toNat)
    (hcurrent : runState (initial:=initial) p profile thread (e.execution.oracle thread) current=s)
    (running : s.status=.running) (source : program[s.pc]?=some ⟨none,.load load⟩)
    (htype : load.type=.float .f32) (hspace : load.space=.global)
    (pointer : s.memoryPointer (geometry p) thread load.address=
      .ok (elementAddress p .k (row.val*p.d.toNat+col.val))) :
    e.execution.oracle thread s.query=.scalar (.real .f32 (k row col)) := by
  exact consistent_actual_load_value p profile initial q k v alpha pre e consistent complete w constraints
    thread current s load .k ⟨row.val*p.d.toNat+col.val,matrix_cell_lt row.isLt col.isLt⟩ (k row col) (by decide)
    (fun byte=>pre_k_cell_bytes p initial q k v alpha pre row col byte)
    hcurrent running source htype hspace pointer
#print axioms consistent_k_load_value

theorem consistent_v_load_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (current : Nat) (s : MachineState) (load : ScalarLoad)
    (row : Fin p.n.toNat) (col : Fin p.d.toNat)
    (hcurrent : runState (initial:=initial) p profile thread (e.execution.oracle thread) current=s)
    (running : s.status=.running) (source : program[s.pc]?=some ⟨none,.load load⟩)
    (htype : load.type=.float .f32) (hspace : load.space=.global)
    (pointer : s.memoryPointer (geometry p) thread load.address=
      .ok (elementAddress p .v (row.val*p.d.toNat+col.val))) :
    e.execution.oracle thread s.query=.scalar (.real .f32 (v row col)) := by
  exact consistent_actual_load_value p profile initial q k v alpha pre e consistent complete w constraints
    thread current s load .v ⟨row.val*p.d.toNat+col.val,matrix_cell_lt row.isLt col.isLt⟩ (v row col) (by decide)
    (fun byte=>pre_v_cell_bytes p initial q k v alpha pre row col byte)
    hcurrent running source htype hspace pointer
#print axioms consistent_v_load_value
end FlashAttention
