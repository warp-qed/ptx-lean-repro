import Common.PTX.Execution.Machine
import Common.PTX.Base.Finite

namespace PTX.Model

/-- sync.aligned.m16n8k16.row.col.f32.{f16,bf16}.{f16,bf16}.f32.
Shape/layout/tuple sizes are ISA form parameters, not kernel launch choices. -/
structure Mma16816Instruction where
  format : FloatFormat
  destination : Fin 4 → Register
  a : Fin 4 → Operand
  b : Fin 2 → Operand
  accumulator : Fin 4 → Operand

namespace MachineState

def packedHalf (format : FloatFormat) (lanes : Nat) (value : Scalar) :
    Except MachineFault (Fin lanes → ℝ) :=
  match packedHalfView format lanes value with
  | some values => .ok values
  | none => .error .operandType

def writeRegisters (s : MachineState) (n : Nat) (destination : Fin n → Register)
    (values : Fin n → Scalar) : MachineState :=
  (List.finRange n).foldl (fun state i => state.write (destination i) (values i)) s

/-- Typed vector loads establish the same per-component integer boundary as
scalar loads; matrix-register writes keep the ordinary writeRegisters path. -/
def writeMemoryRegisters (s : MachineState) (type : ScalarType) (n : Nat)
    (destination : Fin n → Register) (values : Fin n → Scalar) : MachineState :=
  (List.finRange n).foldl
    (fun state i=>state.writeMemoryValue type (destination i) (values i)) s

noncomputable def evalMma16816 (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (spec : Mma16816Instruction) :
    Except MachineFault MachineState := do
  if !spec.format.isHalf then
    throw (.memory "this mma.m16n8k16 form requires f16 or bf16 multiplicands")
  if ¬ ((List.finRange 4).map spec.destination).Nodup then
    throw (.memory "matrix result register tuple must have distinct registers")
  let a ← traverseFin 4 (fun i => do
    let value ← s.operand geometry thread (spec.a i)
    packedHalf spec.format 2 value)
  let b ← traverseFin 2 (fun i => do
    let value ← s.operand geometry thread (spec.b i)
    packedHalf spec.format 2 value)
  let c ← traverseFin 4 (fun i => do
    real .f32 (← s.operand geometry thread (spec.accumulator i)))
  let d ← traverseFin 4 (fun i => do
    let value ← readOracle oracle (s.query + i.val)
    (real .f32 value).mapError (fun _ => .oracleType))
  let record : Mma16816Record :=
    { pc := s.pc
      format := spec.format
      a := fun i => a ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩
      b := fun i => b ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩
      accumulator := c
      result := d }
  let next : MachineState :=
    { s with
      query := s.query + 4
      events := s.events ++ [
        { origin := .program ⟨geometry.threadId thread, s.instruction, 0, 0⟩
          kind := .mma16816 record }] }
  return (next.writeRegisters 4 spec.destination (fun i => .real .f32 (d i))).advance

end MachineState
end PTX.Model
