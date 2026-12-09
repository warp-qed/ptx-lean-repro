import Common.Proof

namespace PTX.Tests.TmaData
open PTX.Model

/- Component accounting and oracle-independence checks. These do not assert
full Consistent or parsed-kernel admission. -/

def tile : TensorMap2D := ⟨.u8,0,16,1,16,16,2,1,.none⟩
def strided : TensorMap2D := ⟨.u8,0,16,4,16,16,5,2,.none⟩

theorem tile_host_properties_valid : tile.valid := by decide
theorem tile_target_elements : tile.elements = 32 := rfl
theorem tile_source_reads : MachineState.tmaReadCount tile 0 0 (List.range tile.elements) = 16 := by decide
theorem tile_complete_tx_bytes_include_zero_fill : tile.transferBytes = 32 := rfl
theorem negative_origin_reads_no_source :
    MachineState.tmaReadCount tile (-16) 0 (List.range tile.elements) = 0 := by decide
theorem past_last_row_reads_no_source :
    MachineState.tmaReadCount tile 0 1 (List.range tile.elements) = 0 := by decide
theorem fully_inbounds_two_rows_read_every_element :
    MachineState.tmaReadCount {tile with height := 2} 0 0 (List.range tile.elements) = 32 := by decide
theorem strided_host_properties_valid : strided.valid := by decide
theorem strided_target_elements : strided.elements = 48 := rfl
theorem strided_source_reads_exclude_last_oob_row :
    MachineState.tmaReadCount strided 0 0 (List.range strided.elements) = 32 := by decide
theorem strided_complete_tx_bytes : strided.transferBytes = 48 := rfl

theorem negative_origin_each_element_is_oob (element : Nat) (_h : element < tile.elements) :
    tile.sourceByte (-16) 0 (element%tile.boxWidth) (element/tile.boxWidth) = none := by
  apply tensor_map_negative_column_zero_fills
  have hm : element%16 < 16 := Nat.mod_lt _ (by decide)
  change (-16 : Int)+(element%16 : Nat) < 0
  omega

theorem all_oob_copy_never_queries_source_oracle
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (left right : Oracle)
    (spec : Tma2DInstruction) (destination : BitVec 64) :
    s.tma2DElements geometry thread environment left spec tile (-16) 0 destination =
    s.tma2DElements geometry thread environment right spec tile (-16) 0 destination := by
  apply MachineState.tma2DElements_oob_oracle_independent
  exact negative_origin_each_element_is_oob

theorem partial_oob_actual_element_accounting
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (destination : BitVec 64) (query : Nat) (events : List (Event SymbolicByte))
    (ordinary : ∀ element∈List.range tile.elements,∀ address,
      tile.sourceByte 0 0 (element%tile.boxWidth) (element/tile.boxWidth)=some address →
      environment.addressing.entryParameterAddress (geometry.threadId thread) .global
        (BitVec.ofNat 64 address)=.ok none)
    (h : s.tma2DElements geometry thread environment oracle spec tile 0 0 destination =
      .ok (query,events)) :
    query = s.query+17 ∧ events.length = 48 := by
  have ha := MachineState.tma2DElements_accounting s geometry thread environment oracle
    spec tile 0 0 destination query events h
  have countEqual : MachineState.tmaQueryCount environment (geometry.threadId thread) tile 0 0
      (List.range tile.elements)=MachineState.tmaReadCount tile 0 0 (List.range tile.elements):=by
    unfold MachineState.tmaQueryCount MachineState.tmaReadCount
    apply congrArg List.sum
    apply List.map_congr_left
    intro element member
    cases source : tile.sourceByte 0 0 (element%tile.boxWidth) (element/tile.boxWidth) with
    | none=>rfl
    | some address=>simp [MachineState.inputQueryIncrement,ordinary element member address source]
  rw [countEqual,tile_source_reads,tile_target_elements] at ha
  constructor <;> omega

theorem all_oob_actual_element_accounting
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (destination : BitVec 64) (query : Nat) (events : List (Event SymbolicByte))
    (h : s.tma2DElements geometry thread environment oracle spec tile (-16) 0 destination =
      .ok (query,events)) :
    query = s.query+1 ∧ events.length = 32 := by
  have ha := MachineState.tma2DElements_accounting s geometry thread environment oracle
    spec tile (-16) 0 destination query events h
  have countEqual : MachineState.tmaQueryCount environment (geometry.threadId thread) tile (-16) 0
      (List.range tile.elements)=MachineState.tmaReadCount tile (-16) 0 (List.range tile.elements):=by
    unfold MachineState.tmaQueryCount MachineState.tmaReadCount
    apply congrArg List.sum
    apply List.map_congr_left
    intro element member
    rw [negative_origin_each_element_is_oob element (List.mem_range.mp member)]
    rfl
  rw [countEqual,negative_origin_reads_no_source,tile_target_elements] at ha
  simpa using ha

end PTX.Tests.TmaData
