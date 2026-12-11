import Common.PTX.Semantics.VectorMemory

namespace PTX.Model

/-- PTX9.4 §9.4.1: ordinary ld/st may use a declared PTX register wider than
the memory instruction type. Width conversion does not change the memory
footprint or create another memory access. -/
def integerMemoryWidth : ScalarType → Option IntegerWidth
  | .raw width | .unsigned width | .signed width=>some width
  | _=>none

def memoryInstructionSigned : ScalarType → Bool
  | .signed _=>true
  | _=>false

structure RegisterScalarLoad where
  load : ScalarLoad
  registerWidth : Nat

structure RegisterScalarStore where
  store : ScalarStore
  registerWidth : Nat

structure RegisterVectorLoad where
  load : VectorLoad
  registerWidth : Fin load.count.lanes → Nat

structure RegisterVectorStore where
  store : VectorStore
  registerWidth : Fin store.count.lanes → Nat

/-- One ordinary-memory transfer family for unified dispatch. Equal-width
source instructions keep the existing opcodes; these forms record a distinct
declared PTX register width without changing the memory instruction type. -/
inductive RegisterMemoryOpcode where
  | load (spec : RegisterScalarLoad)
  | store (spec : RegisterScalarStore)
  | vectorLoad (spec : RegisterVectorLoad)
  | vectorStore (spec : RegisterVectorStore)

namespace MachineState

/-- Transform only the written register value AFTER the actual memory read.
The original typed memory payload is retained by the scalar load evaluator.
Noninteger symbolic fragments are accepted unchanged at equal width; widening
them would require an IEEE bit reinterpretation absent from the paper model. -/
def loadRegisterValue (type : ScalarType) (registerWidth : Nat) (value : Scalar) :
    Except MachineFault Scalar := do
  match integerMemoryWidth type with
  | none=>
      match type with
      | .float format=>
          if registerWidth=8*format.bytes then requireType type value
          else throw (.memory "floating register widening requires bit reinterpretation")
      | _=>throw (.memory "memory instruction type has no register transfer")
  | some width=>
      if registerWidth<width.bits then
        throw (.memory "load destination is narrower than memory type")
      if registerWidth=width.bits then requireLoadType type value
      else
        let source←bits width.bits (←requireType type value)
        pure (.bits registerWidth
          (if memoryInstructionSigned type then BitVec.ofInt registerWidth source.toInt
            else source.setWidth registerWidth))

/-- Truncate a wider declared PTX register BEFORE the existing store encoder.
Only the low instruction-width bits become memory bytes. Equal-width
symbolic raw fragments pass through the existing typed representation. -/
def storeMemoryValue (type : ScalarType) (registerWidth : Nat) (value : Scalar) :
    Except MachineFault Scalar := do
  match integerMemoryWidth type with
  | none=>
      match type with
      | .float format=>
          if registerWidth=8*format.bytes then requireTransferType type value
          else throw (.memory "floating register truncation requires bit reinterpretation")
      | _=>throw (.memory "memory instruction type has no register transfer")
  | some width=>
      if registerWidth<width.bits then
        throw (.memory "store source is narrower than memory type")
      if registerWidth=width.bits then requireTransferType type value
      else
        let source←bits registerWidth value
        pure (.bits width.bits (source.setWidth width.bits))

theorem unsigned_byte_load_zero_extends (value : BitVec 8) :
    loadRegisterValue (.unsigned .w8) 32 (.bits 8 value)=
      .ok (.bits 32 (value.setWidth 32)) := by
  simp [loadRegisterValue,integerMemoryWidth,memoryInstructionSigned,
    IntegerWidth.bits,requireType,ScalarType.accepts,bits,bind,pure,Except.bind,Except.pure]
  all_goals rfl

theorem signed_byte_load_sign_extends (value : BitVec 8) :
    loadRegisterValue (.signed .w8) 32 (.bits 8 value)=
      .ok (.bits 32 (BitVec.ofInt 32 value.toInt)) := by
  simp [loadRegisterValue,integerMemoryWidth,memoryInstructionSigned,
    IntegerWidth.bits,requireType,ScalarType.accepts,bits,bind,pure,Except.bind,Except.pure]
  all_goals rfl

theorem wider_register_byte_store_truncates (value : BitVec 64) :
    storeMemoryValue (.unsigned .w8) 64 (.bits 64 value)=
      .ok (.bits 8 (value.setWidth 8)) := by
  simp [storeMemoryValue,integerMemoryWidth,IntegerWidth.bits,bits,
    bind,pure,Except.bind,Except.pure]
  all_goals rfl


def writeDeclaredMemoryValue (s : MachineState) (type : ScalarType)
    (width : Nat) (dst : Register) (value : Scalar) : MachineState :=
  if width=16 then s.writeMemoryValue type dst value else s.write dst value

def writeDeclaredMemoryRegisters (s : MachineState) (type : ScalarType) (n : Nat)
    (width : Fin n → Nat) (dst : Fin n → Register) (values : Fin n → Scalar) : MachineState :=
  (List.finRange n).foldl
    (fun state i=>state.writeDeclaredMemoryValue type (width i) (dst i) (values i)) s

/-- Reuse the real scalar load event, fixed-input classification and query
cursor; only its architectural register writeback is widened. -/
noncomputable def evalRegisterLoad (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : RegisterScalarLoad) : Except MachineFault MachineState := do
  let loaded←s.evalLoad geometry thread environment oracle spec.load
  let value←match loaded.registers spec.load.dst with
    | some value=>pure value
    | none=>throw (.missingRegister spec.load.dst)
  let written←loadRegisterValue spec.load.type spec.registerWidth value
  pure (loaded.writeDeclaredMemoryValue spec.load.type spec.registerWidth spec.load.dst written)

/-- Operand truncation precedes the unchanged scalar store evaluator.
No temporary architectural register or additional memory event is added. -/
noncomputable def evalRegisterStore (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : RegisterScalarStore) : Except MachineFault MachineState := do
  let source←s.operand geometry thread spec.store.value
  let memoryValue←storeMemoryValue spec.store.type spec.registerWidth source
  s.evalStore geometry thread environment {spec.store with value:=.immediate memoryValue}

theorem evalRegisterLoad_parameter_oracle_irrelevant (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (first second : Oracle) (spec : RegisterScalarLoad) (parameter : spec.load.space=.param) :
    s.evalRegisterLoad geometry thread environment first spec=
      s.evalRegisterLoad geometry thread environment second spec := by
  unfold evalRegisterLoad
  rw [evalLoad_parameter_oracle_irrelevant s geometry thread environment first second spec.load parameter]


/-- Physical-register extension is component-wise and does not alter the
underlying vector permutation, scalar footprints or parameter-data source. -/
noncomputable def evalRegisterVectorLoad (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : RegisterVectorLoad) : Except MachineFault MachineState := do
  let loaded←s.evalVectorLoad geometry thread environment oracle spec.load
  let written←traverseFin spec.load.count.lanes (fun i=>do
    let value←match loaded.registers (spec.load.destination i) with
      | some value=>pure value
      | none=>throw (.missingRegister (spec.load.destination i))
    loadRegisterValue spec.load.type (spec.registerWidth i) value)
  pure (loaded.writeDeclaredMemoryRegisters spec.load.type spec.load.count.lanes
    spec.registerWidth spec.load.destination written)

/-- Each source is truncated from the same incoming state. The ordinary
vector evaluator still performs the whole-access and all scalar checks. -/
noncomputable def evalRegisterVectorStore (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : RegisterVectorStore) : Except MachineFault MachineState := do
  let values←traverseFin spec.store.count.lanes (fun i=>do
    let source←s.operand geometry thread (spec.store.source i)
    storeMemoryValue spec.store.type (spec.registerWidth i) source)
  s.evalVectorStore geometry thread environment oracle
    {spec.store with source:=fun i=>.immediate (values i)}



noncomputable def evalRegisterMemory (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle) :
    RegisterMemoryOpcode → Except MachineFault MachineState
  | .load spec=>s.evalRegisterLoad geometry thread environment oracle spec
  | .store spec=>s.evalRegisterStore geometry thread environment spec
  | .vectorLoad spec=>s.evalRegisterVectorLoad geometry thread environment oracle spec
  | .vectorStore spec=>s.evalRegisterVectorStore geometry thread environment oracle spec


#print axioms evalRegisterLoad_parameter_oracle_irrelevant

#print axioms unsigned_byte_load_zero_extends
#print axioms signed_byte_load_sign_extends
#print axioms wider_register_byte_store_truncates
end MachineState
end PTX.Model
