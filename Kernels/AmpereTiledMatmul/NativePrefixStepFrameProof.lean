import Kernels.AmpereTiledMatmul.NativeOpcodeFrameProof
import Kernels.AmpereTiledMatmul.NativeGuardControlFrameProof
import Kernels.AmpereTiledMatmul.LaunchKHistoryProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/- Reuse the actual original evaluator equations and transport their whole
successful next states. Immutable ld.param still reads the launch image. -/

theorem actual_coordinate_step (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : Word)
    (hm : s.registers 1=some (.bits 32 m)) (hn : s.registers 2=some (.bits 32 n))
    (i : Fin 12) :
    (coordinatePrefix p thread m n s i.val).evalOpcode (geometry p) thread profile larger O
      (.scalar (coordinateOpcode i)) =
      .ok (coordinatePrefix p thread m n s (i.val+1)) := by
  exact opcode_success p larger extension _ _ thread profile O
    ⟨none,(.scalar (coordinateOpcode i))⟩ (List.mem_of_getElem? (coordinate_source_fetch i))
    (AmpereTiledMatmul.actual_coordinate_step p profile thread O s m n hm hn i)

theorem actual_tile_compare (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n : Word) (s : MachineState) :
    (coordinatePrefix p thread m n s 12).evalOpcode (geometry p) thread profile larger O
      (.scalar (.compare .ge (.unsigned .w64) 0 none (.register 28) (.register 30) none)) =
      .ok (afterTileCompare p thread m n s) := by
  exact opcode_success p larger extension _ _ thread profile O
    ⟨none,(.scalar (.compare .ge (.unsigned .w64) 0 none (.register 28) (.register 30) none))⟩ (List.mem_of_getElem? (show program[18]?=some ⟨none,(.scalar (.compare .ge (.unsigned .w64) 0 none (.register 28) (.register 30) none))⟩ from rfl))
    (AmpereTiledMatmul.actual_tile_compare p profile thread O m n s)

theorem actual_tile_address_step (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (s : MachineState)
    (hk : s.registers 3=some (.bits 32 k)) (active : tileInactive p thread m n=false)
    (i : Fin 6) :
    (tileAddressPrefix p thread m n k s i.val).evalOpcode (geometry p) thread profile larger O
      (.scalar (tileAddressOpcode i))=
      .ok (tileAddressPrefix p thread m n k s (i.val+1)) := by
  exact opcode_success p larger extension _ _ thread profile O
    ⟨none,(.scalar (tileAddressOpcode i))⟩ (List.mem_of_getElem? (tile_address_source_fetch i))
    (AmpereTiledMatmul.actual_tile_address_step p profile thread O m n k s hk active i)

theorem actual_copy_pointer_step (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (a b : BitVec 64)
    (s : MachineState) (ha : s.registers 25=some (.bits 64 a))
    (hb : s.registers 26=some (.bits 64 b)) (active : tileInactive p thread m n=false)
    (i : Fin 20) :
    (copyPointerPrefix p thread m n k a b s i.val).evalOpcode
      (geometry p) thread profile larger O (.scalar (copyPointerOpcode i))=
      .ok (copyPointerPrefix p thread m n k a b s (i.val+1)) := by
  exact opcode_success p larger extension _ _ thread profile O
    ⟨none,(.scalar (copyPointerOpcode i))⟩ (List.mem_of_getElem? (copy_pointer_source_fetch i))
    (AmpereTiledMatmul.actual_copy_pointer_step p profile thread O m n k a b s ha hb active i)

theorem actual_shared_init_step (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (a b : BitVec 64)
    (s : MachineState) (active : tileInactive p thread m n=false) (i : Fin 29) :
    (sharedInitPrefix p thread m n k a b s i.val).evalOpcode
      (geometry p) thread profile larger O (.scalar (sharedInitOpcode i))=
      .ok (sharedInitPrefix p thread m n k a b s (i.val+1)) := by
  exact opcode_success p larger extension _ _ thread profile O
    ⟨none,(.scalar (sharedInitOpcode i))⟩ (List.mem_of_getElem? (shared_init_source_fetch i))
    (AmpereTiledMatmul.actual_shared_init_step p profile thread O m n k a b s active i)

theorem actual_parameter_load (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (thread : ThreadCoord (geometry p)) (s : MachineState) (slot : ParameterSlot) (O : Oracle) :
    s.evalLoad (geometry p) thread larger O (parameterLoad slot)=
      .ok (parameterResult p thread s slot (parameterArguments p slot).value
        (parameterArguments p slot).encoded (parameterArguments p slot).size) :=
  extension.evalLoad s _ (geometry p) thread O (parameterLoad slot)
    (AmpereTiledMatmul.actual_parameter_load p thread s slot O)

theorem actual_tile_branch (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n : Word) (s : MachineState)
    (hs : s.status=.running) :
    (afterTileCompare p thread m n s).step (geometry p) thread profile larger O
      ⟨some ⟨0,false⟩,.scalar (.branch 108)⟩=afterTileGuard p thread m n s :=
  AmpereTiledMatmul.actual_tile_branch p profile thread O m n s hs

#print axioms actual_coordinate_step
#print axioms actual_shared_init_step
#print axioms actual_parameter_load
end AmpereTiledMatmul.NativeFrame
