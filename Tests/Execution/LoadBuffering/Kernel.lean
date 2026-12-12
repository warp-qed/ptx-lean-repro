import Common.Proof
import Frontend.Entry
import Tests.Execution.LoadBuffering.Source

namespace PTX.Model.Tests.LoadBufferingExecution
open PTX.Model
set_option maxHeartbeats 2000000

def geometry : LaunchGeometry :=
  ⟨⟨0,0⟩,⟨1,1,1⟩,⟨2,1,1⟩,⟨1,1,1⟩⟩

def coord (t : Fin 2) : ThreadCoord geometry :=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
    ⟨t,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩

def thread (t : Fin 2) : ThreadId := geometry.threadId (coord t)

theorem coord_surjective (t : ThreadCoord geometry) :
    ∃ i : Fin 2, t=coord i := by
  change ThreadCoord (⟨⟨0,0⟩,⟨1,1,1⟩,⟨2,1,1⟩,⟨1,1,1⟩⟩ : LaunchGeometry) at t
  rcases t with ⟨⟨bx,by_,bz⟩,⟨tx,ty,tz⟩⟩
  have hx : bx=0 := Fin.eq_zero bx
  have hy : by_=0 := Fin.eq_zero by_
  have hz : bz=0 := Fin.eq_zero bz
  have hty : ty=0 := Fin.eq_zero ty
  have htz : tz=0 := Fin.eq_zero tz
  subst bx;subst by_;subst bz;subst ty;subst tz
  exact ⟨tx,rfl⟩

def attributes : MemoryAttributes := ⟨.relaxed,some .gpu,.generic⟩

def program : List Instruction :=
  [⟨none,.scalar (.move (.unsigned .w32) 0 (.special .tidX))⟩,
   ⟨none,.scalar (.product .wide false .w32 4 (.register 0) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.integerBinary .bitXor false .w32 2 (.register 0) (.immediate (.bits 32 1)))⟩,
   ⟨none,.scalar (.product .wide false .w32 5 (.register 2) (.immediate (.bits 32 4)))⟩,
   ⟨none,.load ⟨.unsigned .w32,.global,attributes,3,⟨.register 5,0⟩⟩⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 1 (.register 3))⟩,
   ⟨none,.store ⟨.unsigned .w32,.global,attributes,.register 1,⟨.register 4,0⟩⟩⟩,
   ⟨none,.scalar .exit⟩]

theorem source_decodes :
    Source.decodeFlatEntryBody PTX.Tests.LoadBufferingSource.sourceFunction0 [] =
      .ok program := rfl

def memory : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,
    fun a => if a.space=.global 0 ∧ a.offset.toNat<8 then
      some ⟨0,a.offset.toNat⟩ else none,
    fun _=>none⟩

abbrev kernel : KernelLaunch :=
  ⟨program,geometry,{ signedDivisionRounding:=.towardZero },memory,fun _=>.bits 0⟩

def execution : ExecutionCandidate kernel :=
  ⟨fun _ _=>.scalar (.bits 32 1),fun _=>8⟩

def access (cell : Fin 2) (value : BitVec 32) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,BitVec.ofNat 64 (4*cell.val),4,by decide,by
      have h:=cell.isLt
      simp only [BitVec.toNat_ofNat]
      omega⟩,integerBytes 4 value⟩

def store (t : Fin 2) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread (thread t),.store,attributes,none,some (access t 1)⟩

def load (t : Fin 2) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread (thread t),.load,attributes,some (access ⟨1-t.val,by omega⟩ 1),none⟩

def threadEvents (t : Fin 2) : List (Event SymbolicByte) :=
  [⟨.program ⟨thread t,0,0,0⟩,.threadStart⟩,
   ⟨.program ⟨thread t,5,0,0⟩,.memory (load t)⟩,
   ⟨.program ⟨thread t,7,0,0⟩,.memory (store t)⟩,
   ⟨.program ⟨thread t,8,0,0⟩,.threadExit⟩]


theorem access_valid (t cell : Fin 2) (value : BitVec 32) :
    MachineState.makeMemoryAccess memory (thread t) .global
      (BitVec.ofNat 64 (4*cell.val)) ⟨4,by decide,integerBytes 4 value⟩ 4=
      .ok (access cell value) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory (thread t) .global
    (BitVec.ofNat 64 (4*cell.val)) ⟨4,by decide,integerBytes 4 value⟩ 4
      ⟨.global 0,BitVec.ofNat 64 (4*cell.val)⟩
  all_goals fin_cases t <;> fin_cases cell
  all_goals first | decide | (unfold AddressModel.footprintMatches; intro i; fin_cases i <;> rfl) | (intro i; fin_cases i <;> rfl)

def state4 (t : Fin 2) : MachineState :=
  ((((MachineState.initial geometry (coord t)).advance.write 0
    (.bits 32 (BitVec.ofNat 32 t.val))).advance.write 4
    (.bits 64 (BitVec.ofNat 64 (4*t.val)))).advance.write 2
    (.bits 32 (BitVec.ofNat 32 (1-t.val)))).advance.write 5
    (.bits 64 (BitVec.ofNat 64 (4*(1-t.val))))

def state5 (t : Fin 2) : MachineState :=
  let s:=((state4 t).emitMemory geometry (coord t) (load t)).advance
  {s with query:=1} |>.write 3 (.bits 32 1)

def state6 (t : Fin 2) : MachineState :=
  (state5 t).advance.write 1 (.bits 32 1)

def state7 (t : Fin 2) : MachineState :=
  ((state6 t).emitMemory geometry (coord t) (store t)).advance

theorem run_four (t : Fin 2) :
    MachineState.run program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
      (fun _=>.scalar (.bits 32 1)) 4=state4 t := by
  fin_cases t <;> rfl

theorem actual_load (t : Fin 2) :
    (state4 t).evalLoad geometry (coord t) memory (fun _=>.scalar (.bits 32 1))
      ⟨.unsigned .w32,.global,attributes,3,⟨.register 5,0⟩⟩=.ok (state5 t) := by
  have hraw : (state4 t).memoryPointer geometry (coord t) ⟨.register 5,0⟩=
      .ok (BitVec.ofNat 64 (4*(1-t.val))) := by fin_cases t <;> rfl
  have hvalue : MachineState.readLoadValue memory (thread t)
      (fun _=>.scalar (.bits 32 1)) (state4 t).query .global
        (BitVec.ofNat 64 (4*(1-t.val))) (.unsigned .w32)=.ok (.bits 32 1) := rfl
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 1)=
      some ⟨4,by decide,integerBytes 4 (1 : BitVec 32)⟩ := rfl
  have ha:=access_valid t ⟨1-t.val,by omega⟩ (1 : BitVec 32)
  dsimp [thread] at ha hvalue
  unfold MachineState.evalLoad
  simp only [hraw,bind,Except.bind]
  erw [hvalue]
  simp only [bind,Except.bind]
  erw [he]
  simp only [pure,Except.pure,bind,Except.bind,attributes,show ¬8<4 from by decide,↓reduceIte,
    beq_self_eq_true,Bool.not_true]
  erw [ha]
  simp only [bind,Except.bind]
  simp [access,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,state5,load,attributes,thread,
    MachineState.loadNextQuery,MachineState.inputNextQuery,
    memory,AddressModel.entryParameterAddress,AddressModel.parameterAliasOfGlobal,
    AddressModel.parameterAliasWindows,pure,bind,Except.bind,Except.pure]
  rfl

theorem run_five (t : Fin 2) :
    MachineState.run program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
      (fun _=>.scalar (.bits 32 1)) 5=state5 t := by
  change MachineState.tick program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
    (fun _=>.scalar (.bits 32 1))
    (MachineState.run program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
      (fun _=>.scalar (.bits 32 1)) 4)=_
  rw [run_four]
  change (state4 t).step geometry (coord t) { signedDivisionRounding:=.towardZero } memory
    (fun _=>.scalar (.bits 32 1))
    ⟨none,.load ⟨.unsigned .w32,.global,attributes,3,⟨.register 5,0⟩⟩⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,show (state4 t).status=.running from rfl,
    actual_load]

theorem run_six (t : Fin 2) :
    MachineState.run program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
      (fun _=>.scalar (.bits 32 1)) 6=state6 t := by
  change MachineState.tick program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
    (fun _=>.scalar (.bits 32 1))
    (MachineState.run program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
      (fun _=>.scalar (.bits 32 1)) 5)=_
  rw [run_five]
  rfl

theorem actual_store (t : Fin 2) :
    (state6 t).evalStore geometry (coord t) memory
      ⟨.unsigned .w32,.global,attributes,.register 1,⟨.register 4,0⟩⟩=.ok (state7 t) := by
  classical
  have hraw : (state6 t).memoryPointer geometry (coord t) ⟨.register 4,0⟩=
      .ok (BitVec.ofNat 64 (4*t.val)) := by fin_cases t <;> rfl
  have hvalue : (state6 t).operand geometry (coord t) (.register 1)=
      .ok (.bits 32 1) := rfl
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 1)=
      some ⟨4,by decide,integerBytes 4 (1 : BitVec 32)⟩ := rfl
  have ha:=access_valid t t (1 : BitVec 32)
  dsimp [thread] at ha
  unfold MachineState.evalStore
  simp only [hraw,bind,Except.bind,hvalue]
  simp only [MachineState.requireTransferType,ScalarType.acceptsRegister,show (ScalarType.unsigned .w32).accepts (.bits 32 1) from by decide,
    ↓reduceIte,pure,Except.pure,bind,Except.bind]
  erw [he]
  simp only [bind,Except.bind,show ¬8<4 from by decide,attributes,
    ↓reduceIte,beq_self_eq_true,Bool.not_true]
  erw [ha]
  simp only [bind,Except.bind]
  have check : MachineState.checkEntryParameterWrite memory (geometry.threadId (coord t))
      (access t 1).footprint=.ok () := by
    fin_cases t <;> rfl
  simp [access,ordinaryStoreWritable,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,check,state7,store,attributes,thread,
    pure,bind,Except.bind,Except.pure]
  erw [check]

theorem run_seven (t : Fin 2) :
    MachineState.run program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
      (fun _=>.scalar (.bits 32 1)) 7=state7 t := by
  change MachineState.tick program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
    (fun _=>.scalar (.bits 32 1))
    (MachineState.run program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
      (fun _=>.scalar (.bits 32 1)) 6)=_
  rw [run_six]
  change (state6 t).step geometry (coord t) { signedDivisionRounding:=.towardZero } memory
    (fun _=>.scalar (.bits 32 1))
    ⟨none,.store ⟨.unsigned .w32,.global,attributes,.register 1,⟨.register 4,0⟩⟩⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,show (state6 t).status=.running from rfl,
    actual_store]

theorem final_state (t : Fin 2) :
    execution.finalState (coord t)=
      {(state7 t).advance with
        status:=.exited
        events:=(state7 t).events++[⟨.program ⟨thread t,8,0,0⟩,.threadExit⟩]} := by
  change MachineState.tick program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
    (fun _=>.scalar (.bits 32 1))
    (MachineState.run program geometry (coord t) { signedDivisionRounding:=.towardZero } memory
      (fun _=>.scalar (.bits 32 1)) 7)=_
  rw [run_seven]
  rfl

theorem actual_thread_events (t : Fin 2) :
    execution.threadEvents (coord t)=threadEvents t := by
  change (execution.finalState (coord t)).events=_
  rw [final_state]
  rfl

theorem complete : execution.Complete := by
  intro t
  obtain ⟨i,rfl⟩:=coord_surjective t
  rw [final_state]

theorem both_reads_one (t : Fin 2) :
    (execution.finalState (coord t)).registers 3=some (.bits 32 1) := by
  rw [final_state]
  rfl

theorem admission : KernelAdmitted kernel := by
  constructor
  · change geometry.structuralValidity
    unfold LaunchGeometry.structuralValidity
    decide
  · change checkFoundationProgram program=.ok ()
    decide
  · intro t space address first last ha
    simp [kernel,memory,AddressModel.matchingWindows] at ha

end PTX.Model.Tests.LoadBufferingExecution
