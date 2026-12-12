import Kernels.AmpereTiledMatmul.NativePrefixStepFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- Execute the unchanged deterministic launch/coordinate prefix in the actual
larger environment. No Oracle values or completion assumptions are needed. -/

theorem actual_parameter_prefix (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) :
    ∀ count,count≤6 → runNative p profile thread larger O count=
      parameterPrefix p thread (parameterArguments p) count := by
  intro count
  induction count with
  | zero=>intro _;rfl
  | succ count ih=>
    intro bound
    have low : count<6:=by omega
    let slot : ParameterSlot:=⟨count,low⟩
    let start:=parameterPrefix p thread (parameterArguments p) count
    obtain ⟨pc,status,query,clock⟩:=parameter_prefix_frame p thread (parameterArguments p) count (by omega)
    have load:=actual_parameter_load p larger extension thread start slot O
    have fetch : program[count]?=some ⟨none,.load (parameterLoad slot)⟩:=source_parameter_fetch slot
    change MachineState.tick program (geometry p) thread profile larger O
      (runNative p profile thread larger O count)=_
    rw [ih (by omega)]
    simp only [parameterPrefix,low,↓reduceDIte]
    change MachineState.tick program (geometry p) thread profile larger O start=_
    change start.pc=count at pc
    change start.status=.running at status
    simp only [MachineState.tick,status,pc,fetch,MachineState.step,MachineState.evalOpcode,load]
    rfl


theorem actual_coordinate_prefix (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (m n : Word)
    (hm : (runNative p profile thread larger O 6).registers 1=some (.bits 32 m))
    (hn : (runNative p profile thread larger O 6).registers 2=some (.bits 32 n)) :
    ∀ count,count≤12 →
      runNative p profile thread larger O (6+count)=
        coordinatePrefix p thread m n (runNative p profile thread larger O 6) count := by
  have frame6 : (runNative p profile thread larger O 6).pc=6 ∧
      (runNative p profile thread larger O 6).status=.running ∧
      (runNative p profile thread larger O 6).query=0 ∧
      (runNative p profile thread larger O 6).instruction=7 := by
    rw [actual_parameter_prefix p larger extension profile thread O 6 (by decide)]
    exact parameter_prefix_frame p thread (parameterArguments p) 6 (by decide)
  obtain ⟨hpc,hs,_,_⟩:=frame6
  intro count hc
  induction count with
  | zero=>rfl
  | succ count ih=>
    let i : Fin 12:=⟨count,by omega⟩
    have frame:=coordinate_prefix_frame p thread m n (runNative p profile thread larger O 6) count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile larger O
      (6+count) _ _ (.scalar (coordinateOpcode i)) (ih (by omega))
      (frame.2.1.trans hs)
      (by rw [frame.1,hpc];exact coordinate_source_fetch i)
      (actual_coordinate_step p larger extension profile thread O _ m n hm hn i)


theorem tile_guard_of_coordinates (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n : Word) (s : MachineState)
    (hpc : s.pc=6) (hs : s.status=.running)
    (h18 : runNative p profile thread larger O 18=coordinatePrefix p thread m n s 12) :
    runNative p profile thread larger O 20=afterTileGuard p thread m n s := by
  have frame:=coordinate_prefix_frame p thread m n s 12 (by decide)
  have h19:=MachineState.run_step_of_eval program (geometry p) thread profile larger O 18
    (coordinatePrefix p thread m n s 12) (afterTileCompare p thread m n s)
    (.scalar (.compare .ge (.unsigned .w64) 0 none (.register 28) (.register 30) none))
    h18 (frame.2.1.trans hs) (by rw [frame.1,hpc];rfl)
    (actual_tile_compare p larger extension profile thread O m n s)
  change runNative p profile thread larger O 19=_ at h19
  change MachineState.tick program (geometry p) thread profile larger O
    (runNative p profile thread larger O 19)=_
  rw [h19]
  have hstatus : (afterTileCompare p thread m n s).status=.running := by
    simpa only [afterTileCompare,MachineState.write,MachineState.advance] using frame.2.1.trans hs
  have hcomparePC : (afterTileCompare p thread m n s).pc=19 := by
    change (coordinatePrefix p thread m n s 12).pc+1=19
    rw [frame.1,hpc]
  simp only [MachineState.tick,hstatus,hcomparePC]
  change (afterTileCompare p thread m n s).step (geometry p) thread profile larger O
    ⟨some ⟨0,false⟩,.scalar (.branch 108)⟩=_
  exact actual_tile_branch p larger profile thread O m n s hs


theorem inactive_actual_exit (p : Params) (larger : MemoryEnvironment)
    (_extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n : Word) (s : MachineState)
    (hs : s.status=.running) (inactive : tileInactive p thread m n=true)
    (h20 : runNative p profile thread larger O 20=afterTileGuard p thread m n s) :
    runNative p profile thread larger O 21=exitResult p thread (afterTileGuard p thread m n s) := by
  have hstatus : (afterTileGuard p thread m n s).status=.running :=
    (dispatch_frame p thread m n s).1.trans hs
  have hpc : (afterTileGuard p thread m n s).pc=108 := by
    simp [afterTileGuard,inactive]
  exact MachineState.run_step_of_eval program (geometry p) thread profile larger O 20
    _ _ (.scalar .exit) h20 hstatus (by rw [hpc];rfl) (by
      simp [exitResult,MachineState.evalOpcode,MachineState.evalScalar,MachineState.advance,geometry,LaunchGeometry.threadId,
        pure,Except.pure])


theorem actual_tile_addresses_of_dispatch (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (s : MachineState)
    (hpc : s.pc=6) (hs : s.status=.running) (hk : s.registers 3=some (.bits 32 k))
    (active : tileInactive p thread m n=false)
    (h20 : runNative p profile thread larger O 20=afterTileGuard p thread m n s) :
    ∀ count,count≤6 → runNative p profile thread larger O (20+count)=
      tileAddressPrefix p thread m n k s count := by
  have basePC:=active_dispatch_pc p thread m n s hpc active
  intro count hc
  induction count with
  | zero=>exact h20
  | succ count ih=>
    let i : Fin 6:=⟨count,by omega⟩
    have frame:=tile_address_prefix_frame p thread m n k s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile larger O (20+count)
      _ _ (.scalar (tileAddressOpcode i)) (ih (by omega)) (frame.2.1.trans hs)
      (by rw [frame.1,basePC];exact tile_address_source_fetch i)
      (actual_tile_address_step p larger extension profile thread O m n k s hk active i)


theorem actual_copy_pointers_of_tile_addresses (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (a b : BitVec 64)
    (s : MachineState) (hpc : s.pc=6) (hs : s.status=.running)
    (ha : s.registers 25=some (.bits 64 a)) (hb : s.registers 26=some (.bits 64 b))
    (active : tileInactive p thread m n=false)
    (h26 : runNative p profile thread larger O 26=tileAddressPrefix p thread m n k s 6) :
    ∀ count,count≤20 → runNative p profile thread larger O (26+count)=
      copyPointerPrefix p thread m n k a b s count := by
  have tileFrame:=tile_address_prefix_frame p thread m n k s 6 (by decide)
  have tilePC : (tileAddressPrefix p thread m n k s 6).pc=26 := by
    rw [tileFrame.1,active_dispatch_pc p thread m n s hpc active]
  intro count hc
  induction count with
  | zero=>exact h26
  | succ count ih=>
    let i : Fin 20:=⟨count,by omega⟩
    have frame:=copy_pointer_prefix_frame p thread m n k a b s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile larger O
      (26+count) _ _ (.scalar (copyPointerOpcode i)) (ih (by omega))
      (frame.2.1.trans (tileFrame.2.1.trans hs))
      (by rw [frame.1,tilePC];exact copy_pointer_source_fetch i)
      (actual_copy_pointer_step p larger extension profile thread O m n k a b s ha hb active i)


theorem actual_shared_init_of_copy_pointers (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (a b : BitVec 64)
    (s : MachineState) (hpc : s.pc=6) (hs : s.status=.running)
    (active : tileInactive p thread m n=false)
    (h46 : runNative p profile thread larger O 46=copyPointerPrefix p thread m n k a b s 20) :
    ∀ count,count≤29 → runNative p profile thread larger O (46+count)=
      sharedInitPrefix p thread m n k a b s count := by
  have tileFrame:=tile_address_prefix_frame p thread m n k s 6 (by decide)
  have copyFrame:=copy_pointer_prefix_frame p thread m n k a b s 20 (by decide)
  have copyPC : (copyPointerPrefix p thread m n k a b s 20).pc=46 := by
    rw [copyFrame.1,tileFrame.1,active_dispatch_pc p thread m n s hpc active]
  have copyStatus : (copyPointerPrefix p thread m n k a b s 20).status=.running :=
    copyFrame.2.1.trans (tileFrame.2.1.trans hs)
  intro count hc
  induction count with
  | zero=>exact h46
  | succ count ih=>
    let i : Fin 29:=⟨count,by omega⟩
    have frame:=shared_init_prefix_frame p thread m n k a b s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile larger O
      (46+count) _ _ (.scalar (sharedInitOpcode i)) (ih (by omega))
      (frame.2.1.trans copyStatus)
      (by rw [frame.1,copyPC];exact shared_init_source_fetch i)
      (actual_shared_init_step p larger extension profile thread O m n k a b s active i)


#print axioms actual_parameter_prefix
#print axioms actual_coordinate_prefix
#print axioms actual_shared_init_of_copy_pointers
end AmpereTiledMatmul.NativeFrame
