import Frontend.NativeMemory
import Common.Proof.Values.FiniteRules

namespace PTX.Model.Source
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem input_bind_success {α β : Type} (input : Except String α)
    (action : α → Except String β) (value : β) (success : (input >>= action)=.ok value) :
    ∃ actual,input=.ok actual ∧ action actual=.ok value := by
  cases input with
  | error reason=>cases success
  | ok actual=>exact ⟨actual,rfl,success⟩

theorem nativeGlobalBufferBytes_length (buffer : NativeGlobalBuffer)
    (normalized : List SymbolicByte) (success : nativeGlobalBufferBytes buffer=.ok normalized) :
    normalized.length=buffer.bytes.length := by
  unfold nativeGlobalBufferBytes at success
  obtain ⟨groups,checked,success⟩:=input_bind_success _ _ _ success
  dsimp only at success
  split at success
  · simp only [pure,Except.pure,Except.ok.injEq] at success
    subst normalized
    exact List.length_mapIdx
  · cases success

theorem nativeGlobalBufferBytes_raw (address : BitVec 64) (bytes : List (BitVec 8)) :
    nativeGlobalBufferBytes ⟨address,bytes,[]⟩=.ok (bytes.map SymbolicByte.bits) := by
  simp only [nativeGlobalBufferBytes,List.mapM_nil,pure,Except.pure,bind,Except.bind,
    List.flatten_nil,List.map_nil,List.nodup_nil,not_true_eq_false,ite_false,
    List.find?_nil,Option.map_none,Option.getD_none]
  apply congrArg Except.ok
  apply List.ext_getElem
  · simp
  · intro i first last
    simp

theorem nativeGlobalBufferBytes_of_groups (buffer : NativeGlobalBuffer)
    (groups : List (List (Nat × SymbolicByte)))
    (checked : buffer.fields.mapM (nativeGlobalFieldWrites buffer.bytes)=.ok groups)
    (distinct : (groups.flatten.map Prod.fst).Nodup) :
    nativeGlobalBufferBytes buffer=.ok
      (buffer.bytes.mapIdx fun offset byte=>
        ((groups.flatten.find? (fun item=>item.1==offset)).map Prod.snd).getD (.bits byte)) := by
  simp [nativeGlobalBufferBytes,checked,distinct,bind,Except.bind,pure,Except.pure]
  simpa using distinct

/-- Every supplied byte is mapped through the original global layout;
normalization neither invents nor drops physical allocations. -/
theorem nativeGlobalBufferWrites_of_normalized
    (memory : MemoryEnvironment) (device : Nat) (buffer : NativeGlobalBuffer)
    (bytes : List SymbolicByte) (physical : Fin bytes.length → PhysicalByte)
    (normalized : nativeGlobalBufferBytes buffer=.ok bytes)
    (bound : buffer.address.toNat+buffer.bytes.length≤
      2^(memory.addressing.widths.forSpace .global).bits)
    (mapped : ∀ i,memory.layout ⟨.global device,buffer.address+BitVec.ofNat 64 i.val⟩=
      some (physical i)) :
    nativeGlobalBufferWrites memory device buffer=.ok
      (List.ofFn fun i=>(physical i,bytes[i.val])) := by
  have entries:=traverseFin_of_success (ε:=String) bytes.length
    (nativeGlobalByteWrite memory device buffer.address bytes)
    (fun i=>(physical i,bytes[i.val]))
    (by intro i;simp only [nativeGlobalByteWrite,mapped i,pure,Except.pure])
  simp only [nativeGlobalBufferWrites,if_pos bound,normalized,bind,Except.bind,entries,pure,Except.pure]

theorem nativeGlobalInputWrites_of_groups (memory : MemoryEnvironment) (device : Nat)
    (buffers : List NativeGlobalBuffer) (groups : List (List (PhysicalByte × SymbolicByte)))
    (checked : buffers.mapM (nativeGlobalBufferWrites memory device)=.ok groups)
    (distinct : (groups.flatten.map Prod.fst).Nodup) :
    nativeGlobalInputWrites memory device buffers=.ok groups.flatten := by
  simp [nativeGlobalInputWrites,checked,distinct,bind,Except.bind,pure,Except.pure]
  simpa using distinct

theorem nativeGlobalInputWrites_sound (memory : MemoryEnvironment) (device : Nat)
    (buffers : List NativeGlobalBuffer) (writes : List (PhysicalByte × SymbolicByte))
    (success : nativeGlobalInputWrites memory device buffers=.ok writes) :
    ∃ groups,buffers.mapM (nativeGlobalBufferWrites memory device)=.ok groups ∧
      (groups.flatten.map Prod.fst).Nodup ∧ writes=groups.flatten := by
  unfold nativeGlobalInputWrites at success
  obtain ⟨groups,checked,success⟩:=input_bind_success _ _ _ success
  dsimp only at success
  split at success
  · rename_i distinct
    simp only [pure,Except.pure,Except.ok.injEq] at success
    exact ⟨groups,checked,distinct,success.symm⟩
  · cases success

/-- Unique physical keys make every accepted supplied byte unambiguous. -/
theorem find_native_input_write {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (writes : List (Key × Value)) (byte : Key) (value : Value)
    (distinct : (writes.map Prod.fst).Nodup) (member : (byte,value)∈writes) :
    writes.find? (fun item=>item.1==byte)=some (byte,value) := by
  induction writes with
  | nil=>cases member
  | cons entry rest previous=>
    have clean : entry.1∉rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup :=
      List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with same | inside
    · subst entry
      simp [List.find?_cons]
    · have different : entry.1≠byte := by
        intro same
        apply clean.1
        exact List.mem_map.mpr ⟨(byte,value),inside,same.symm⟩
      have absent : (entry.1==byte)=false := by simp [different]
      simpa only [List.find?_cons,absent] using previous clean.2 inside

theorem initializeNativeGlobalInputs_of_writes (memory : MemoryEnvironment) (device : Nat)
    (base : InitialMemory) (buffers : List NativeGlobalBuffer)
    (writes : List (PhysicalByte × SymbolicByte))
    (checked : nativeGlobalInputWrites memory device buffers=.ok writes) :
    initializeNativeGlobalInputs memory device base buffers=.ok
      (fun byte=>((writes.find? (fun item=>item.1==byte)).map Prod.snd).getD (base byte)) := by
  simp only [initializeNativeGlobalInputs,checked,bind,Except.bind,pure,Except.pure]

theorem initializeNativeGlobalInputs_sound (memory : MemoryEnvironment) (device : Nat)
    (base initial : InitialMemory) (buffers : List NativeGlobalBuffer)
    (success : initializeNativeGlobalInputs memory device base buffers=.ok initial) :
    ∃ writes,nativeGlobalInputWrites memory device buffers=.ok writes ∧
      initial=(fun byte=>((writes.find? (fun item=>item.1==byte)).map Prod.snd).getD (base byte)) := by
  unfold initializeNativeGlobalInputs at success
  obtain ⟨writes,checked,success⟩:=input_bind_success _ _ _ success
  simp only [pure,Except.pure,Except.ok.injEq] at success
  exact ⟨writes,checked,success.symm⟩

/-- Unprovided bytes retain the arbitrary fixed base map. In particular, an
input adapter does not zero-fill output or unrelated uninitialized storage. -/
theorem initializeNativeGlobalInputs_frame (memory : MemoryEnvironment) (device : Nat)
    (base initial : InitialMemory) (buffers : List NativeGlobalBuffer)
    (writes : List (PhysicalByte × SymbolicByte)) (byte : PhysicalByte)
    (checked : nativeGlobalInputWrites memory device buffers=.ok writes)
    (success : initializeNativeGlobalInputs memory device base buffers=.ok initial)
    (outside : byte∉writes.map Prod.fst) : initial byte=base byte := by
  have equal:=initializeNativeGlobalInputs_of_writes memory device base buffers writes checked
  have same:=Except.ok.inj (success.symm.trans equal)
  rw [same]
  have absent : writes.find? (fun item=>item.1==byte)=none := by
    apply List.find?_eq_none.mpr
    intro item member matching
    have key : item.1=byte:=eq_of_beq matching
    exact outside (List.mem_map.mpr ⟨item,member,key⟩)
  simp only [absent,Option.map_none,Option.getD_none]

/-- Every accepted input write is the actual initial value at its physical
byte; there is no last-writer/expected-output or Oracle hypothesis. -/
theorem initializeNativeGlobalInputs_at_written
    (memory : MemoryEnvironment) (device : Nat)
    (base initial : InitialMemory) (buffers : List NativeGlobalBuffer)
    (writes : List (PhysicalByte × SymbolicByte)) (byte : PhysicalByte) (value : SymbolicByte)
    (checked : nativeGlobalInputWrites memory device buffers=.ok writes)
    (success : initializeNativeGlobalInputs memory device base buffers=.ok initial)
    (member : (byte,value)∈writes) : initial byte=value := by
  obtain ⟨groups,_,distinct,identical⟩:=nativeGlobalInputWrites_sound memory device buffers writes checked
  have unique : (writes.map Prod.fst).Nodup := by simpa only [identical] using distinct
  have found:=find_native_input_write writes byte value unique member
  have equal:=initializeNativeGlobalInputs_of_writes memory device base buffers writes checked
  have same:=Except.ok.inj (success.symm.trans equal)
  rw [same]
  simp only [found,Option.map_some,Option.getD_some]

#print axioms nativeGlobalInputWrites_sound
#print axioms initializeNativeGlobalInputs_at_written
#print axioms nativeGlobalBufferBytes_length
#print axioms nativeGlobalBufferBytes_raw
#print axioms nativeGlobalBufferWrites_of_normalized
#print axioms initializeNativeGlobalInputs_sound
#print axioms initializeNativeGlobalInputs_frame
end PTX.Model.Source
