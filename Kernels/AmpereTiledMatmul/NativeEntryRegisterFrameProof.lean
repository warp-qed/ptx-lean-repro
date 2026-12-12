import Kernels.AmpereTiledMatmul.NativePrefixRunFrameProof
import Kernels.AmpereTiledMatmul.NativeHistoryRegisterFrameProof
import Kernels.AmpereTiledMatmul.MatrixRowPrefixProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem parameter_registers (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (slot : ParameterSlot) :
    (runNative p profile thread larger O 6).registers (slotDst slot)=
      some ((launchReadParams p).value slot) := by
  rw [actual_parameter_prefix p larger extension profile thread O 6 (by decide),
    parameter_prefix_register,launch_parameter_value]

theorem parameter_control (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) :
    (runNative p profile thread larger O 6).pc=6 ∧
    (runNative p profile thread larger O 6).status=.running := by
  rw [actual_parameter_prefix p larger extension profile thread O 6 (by decide)]
  have frame:=parameter_prefix_frame p thread (parameterArguments p) 6 (by decide)
  exact ⟨frame.1,frame.2.1⟩

theorem parameter_matrix_rows (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) :
    ActualMatrixRows p thread (runNative p profile thread larger O 6) := by
  rw [actual_parameter_prefix p larger extension profile thread O 6 (by decide)]
  exact parameter_prefix_matrix_rows p thread (parameterArguments p) 6 (by decide)

theorem actual_dispatch (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) :
    runNative p profile thread larger O 20=afterTileGuard p thread p.m p.n
      (runNative p profile thread larger O 6) := by
  have hm : (runNative p profile thread larger O 6).registers 1=some (.bits 32 p.m):=
    parameter_registers p larger extension profile thread O 3
  have hn : (runNative p profile thread larger O 6).registers 2=some (.bits 32 p.n):=
    parameter_registers p larger extension profile thread O 4
  have coordinateRun:=actual_coordinate_prefix p larger extension profile thread O p.m p.n hm hn 12 (by decide)
  have control:=parameter_control p larger extension profile thread O
  exact tile_guard_of_coordinates p larger extension profile thread O p.m p.n _
    control.1 control.2 coordinateRun

/-- The real immutable launch reader and unchanged scalar prefix establish
the complete loop-entry invariant, for every Oracle in the larger memory.
Neither the old candidate's completion nor matrix-product correctness is used. -/
theorem actual_active_entry (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (active : tileInactive p thread p.m p.n=false) :
    ∃ s : MachineState,
      runNative p profile thread larger O 75=s ∧ s.pc=75 ∧ s.status=.running ∧
      LoopRegisters p thread (launchReadParams p) (aCopySource p thread p.n p.k p.a)
        (bCopySource p thread p.n p.k p.b) 0 (fun _=>0) s ∧
      ActualMatrixRows p thread s := by
  let s6:=runNative p profile thread larger O 6
  have control:=parameter_control p larger extension profile thread O
  have hk : s6.registers 3=some (.bits 32 p.k):=parameter_registers p larger extension profile thread O 5
  have ha : s6.registers 25=some (.bits 64 p.a):=parameter_registers p larger extension profile thread O 0
  have hb : s6.registers 26=some (.bits 64 p.b):=parameter_registers p larger extension profile thread O 1
  have h20:=actual_dispatch p larger extension profile thread O
  have h26:=actual_tile_addresses_of_dispatch p larger extension profile thread O p.m p.n p.k
    s6 control.1 control.2 hk active h20 6 (by decide)
  have h46:=actual_copy_pointers_of_tile_addresses p larger extension profile thread O p.m p.n p.k
    p.a p.b s6 control.1 control.2 ha hb active h26 20 (by decide)
  have h75:=actual_shared_init_of_copy_pointers p larger extension profile thread O p.m p.n p.k
    p.a p.b s6 control.1 control.2 active h46 29 (by decide)
  let s:=sharedInitPrefix p thread p.m p.n p.k p.a p.b s6 29
  have tileFrame:=tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)
  have copyFrame:=copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)
  have sharedFrame:=shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)
  have guardPC:=active_dispatch_pc p thread p.m p.n s6 control.1 active
  have pc : s.pc=75:=by
    change (sharedInitPrefix p thread p.m p.n p.k p.a p.b s6 29).pc=75
    rw [sharedFrame.1,copyFrame.1,tileFrame.1,guardPC]
  have status : s.status=.running:=
    sharedFrame.2.1.trans (copyFrame.2.1.trans (tileFrame.2.1.trans control.2))
  have parameter (slot : ParameterSlot) : s.registers (slotDst slot)=some ((launchReadParams p).value slot) :=
    (shared_initial_keeps_parameters p thread p.m p.n p.k p.a p.b s6 active slot).trans
      (parameter_registers p larger extension profile thread O slot)
  have initialRegs:=initialized_loop_registers p thread p.m p.n p.k p.a p.b s6 hk active
  refine ⟨s,h75,pc,status,LoopRegisters.initial p thread (launchReadParams p) s initialRegs parameter,?_⟩
  exact matrix_rows_events_eq p thread s6 s (parameter_matrix_rows p larger extension profile thread O)
    (sharedFrame.2.2.2.2.trans (copyFrame.2.2.2.2.trans tileFrame.2.2.2.2))

theorem actual_active_entry_normal_form (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (active : tileInactive p thread p.m p.n=false) :
    runNative p profile thread larger O 75=sharedInitPrefix p thread p.m p.n p.k p.a p.b
      (runNative p profile thread larger O 6) 29 := by
  let s6:=runNative p profile thread larger O 6
  have control:=parameter_control p larger extension profile thread O
  have hk : s6.registers 3=some (.bits 32 p.k):=parameter_registers p larger extension profile thread O 5
  have ha : s6.registers 25=some (.bits 64 p.a):=parameter_registers p larger extension profile thread O 0
  have hb : s6.registers 26=some (.bits 64 p.b):=parameter_registers p larger extension profile thread O 1
  have h20:=actual_dispatch p larger extension profile thread O
  have h26:=actual_tile_addresses_of_dispatch p larger extension profile thread O p.m p.n p.k
    s6 control.1 control.2 hk active h20 6 (by decide)
  have h46:=actual_copy_pointers_of_tile_addresses p larger extension profile thread O p.m p.n p.k
    p.a p.b s6 control.1 control.2 ha hb active h26 20 (by decide)
  have h75:=actual_shared_init_of_copy_pointers p larger extension profile thread O p.m p.n p.k
    p.a p.b s6 control.1 control.2 active h46 29 (by decide)
  exact h75

#print axioms actual_active_entry
end AmpereTiledMatmul.NativeFrame
