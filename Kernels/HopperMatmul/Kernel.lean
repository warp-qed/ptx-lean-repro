import Common.PTX
import Frontend.MatrixContext
import Frontend.Parameters
import Kernels.HopperMatmul.Ptx
import Kernels.HopperMatmul.SharedLayoutProof

namespace HopperMatmul
open PTX.Model
abbrev Matrix (rows cols : Nat) := Fin rows → Fin cols → ℝ

structure Params where
  launch : LaunchId
  slices : BitVec 32
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64
  mapA : BitVec 64
  mapB : BitVec 64
  deriving Repr

def inner (p : Params) : Nat := 16 * p.slices.toNat
def geometry (p : Params) : LaunchGeometry :=
  ⟨p.launch,⟨1,1,1⟩,⟨128,1,1⟩,⟨1,1,1⟩⟩

inductive Buffer where
  | a | b | c | mapA | mapB
  deriving DecidableEq, Repr

def Buffer.allocation : Buffer → Nat
  | .a=>0 | .b=>1 | .c=>2 | .mapA=>4 | .mapB=>5
def Params.pointer (p : Params) : Buffer → BitVec 64
  | .a=>p.a | .b=>p.b | .c=>p.c | .mapA=>p.mapA | .mapB=>p.mapB
def Params.byteLength (p : Params) : Buffer → Nat
  | .a=>2*(64*inner p) | .b=>2*(inner p*8) | .c=>4*(64*8)
  | .mapA | .mapB=>128
def Buffer.alignment : Buffer → Nat
  | .a | .b=>16 | .c=>4 | .mapA | .mapB=>64

def aMap (p : Params) : TensorMap2D := tileMap p.a (inner p) 64
def bMap (p : Params) : TensorMap2D := tileMap p.b (inner p) 8

def parameterSymbols : List Source.AddressSymbol :=
  [⟨"MapA",64,0⟩,⟨"MapB",64,8⟩,⟨"C",64,16⟩,⟨"T",64,24⟩]
noncomputable def program : List Instruction :=
  (Source.decodeFlatEntryBody Kernels.HopperMatmul.Source.sourceFunction0 parameterSymbols).toOption.get
    (by decide)

def parameterByte (p : Params) (byte : Fin 28) : SymbolicByte :=
  if before : byte.val<24 then
    let pointer := if byte.val<8 then p.mapA else if byte.val<16 then p.mapB else p.c
    integerBytes 8 pointer ⟨byte.val%8,by omega⟩
  else integerBytes 4 p.slices ⟨byte.val-24,by omega⟩

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b32,.b64,.b64⟩,[]⟩,fun address=>
    match address.space with
    | .global device=>
      if device=p.launch.device then
        if p.a.toNat≤address.offset.toNat ∧ address.offset.toNat<p.a.toNat+p.byteLength .a then
          some ⟨0,address.offset.toNat-p.a.toNat⟩
        else if p.b.toNat≤address.offset.toNat ∧ address.offset.toNat<p.b.toNat+p.byteLength .b then
          some ⟨1,address.offset.toNat-p.b.toNat⟩
        else if p.c.toNat≤address.offset.toNat ∧ address.offset.toNat<p.c.toNat+p.byteLength .c then
          some ⟨2,address.offset.toNat-p.c.toNat⟩
        else if p.mapA.toNat≤address.offset.toNat ∧ address.offset.toNat<p.mapA.toNat+128 then
          some ⟨4,address.offset.toNat-p.mapA.toNat⟩
        else if p.mapB.toNat≤address.offset.toNat ∧ address.offset.toNat<p.mapB.toNat+128 then
          some ⟨5,address.offset.toNat-p.mapB.toNat⟩
        else none
      else none
    | .kernelParam device grid=>
      if device=p.launch.device ∧ grid=p.launch.grid ∧ address.offset.toNat<28 then
        some ⟨3,address.offset.toNat⟩ else none
    | .shared owner=>
      if owner.cluster.device=p.launch.device ∧ owner.cluster.grid=p.launch.grid ∧
          owner.cluster.cluster=0 ∧ owner.block=0 ∧ address.offset.toNat<4624 then
        some ⟨6,address.offset.toNat⟩ else none
    | _=>none,EntryParameters.imageOfBytes p.launch 28 (parameterByte p)⟩

noncomputable def matrixByte (format : FloatFormat) (columnMajor : Bool)
    (rows cols : Nat) (matrix : Matrix rows cols)
    (offset : Fin (format.bytes*(rows*cols))) : SymbolicByte :=
  let cell:=offset.val/format.bytes
  have positive:=format.bytes_positive
  have cellLt : cell<rows*cols := by
    dsimp only [cell]
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    simpa only [Nat.mul_comm] using offset.isLt
  have rowsPos : 0<rows := by
    by_contra h
    have hz : rows=0 := by omega
    simp [hz] at cellLt
  have colsPos : 0<cols := by
    by_contra h
    have hz : cols=0 := by omega
    simp [hz] at cellLt
  let row : Fin rows:=if columnMajor then
      ⟨cell%rows,Nat.mod_lt _ rowsPos⟩
    else ⟨cell/cols,(Nat.div_lt_iff_lt_mul colsPos).mpr cellLt⟩
  let col : Fin cols:=if columnMajor then
      ⟨cell/rows,by
        apply (Nat.div_lt_iff_lt_mul rowsPos).mpr
        simpa only [Nat.mul_comm] using cellLt⟩
    else ⟨cell%cols,Nat.mod_lt _ colsPos⟩
  realBytes format (matrix row col) ⟨offset.val%format.bytes,Nat.mod_lt _ positive⟩


/-- Original launch conditions: arbitrary slice count T>=2 within signed TMA
coordinate range; disjoint and aligned data/maps, actual ABI and initial bytes.
No correct-oracle/noMixed/expected-output assumption is included. -/
structure Pre (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) : Prop where
  atLeastTwoSlices : 2≤p.slices.toNat
  coordinateRange : inner p≤2^31
  aligned : ∀ buffer,(p.pointer buffer).toNat%buffer.alignment=0
  noWrap : ∀ buffer,(p.pointer buffer).toNat+p.byteLength buffer≤2^64
  disjoint : ∀ first second,first≠second →
    (p.pointer first).toNat+p.byteLength first≤(p.pointer second).toNat ∨
    (p.pointer second).toNat+p.byteLength second≤(p.pointer first).toNat
  parameters : ∀ byte : Fin 28,initial ⟨3,byte.val⟩=parameterByte p byte
  inputA : ∀ byte : Fin (2*(64*inner p)),
    initial ⟨0,byte.val⟩=matrixByte .f16 false 64 (inner p) a byte
  inputB : ∀ byte : Fin (2*(inner p*8)),
    initial ⟨1,byte.val⟩=matrixByte .f16 true (inner p) 8 b byte
  tensorMapA : ∀ byte : Fin 128,initial ⟨4,byte.val⟩=.tensorMapFragment (aMap p) byte
  tensorMapB : ∀ byte : Fin 128,initial ⟨5,byte.val⟩=.tensorMapFragment (bMap p) byte

noncomputable def product (p : Params) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) : Matrix 64 8 :=
  fun row col=>∑ k : Fin (inner p),a row k*b k col

noncomputable def Post (p : Params) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (final : InitialMemory) : Prop :=
  ∀ byte : Fin (4*(64*8)),
    final ⟨2,byte.val⟩=matrixByte .f32 false 64 8 (product p a b) byte

noncomputable def kernel (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) : KernelLaunch :=
  ⟨program,geometry p,profile,memory p,initial⟩

noncomputable def initialFor (p : Params) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (other : InitialMemory) : InitialMemory := fun byte=>
  if byte.allocation=0 then
    if h : byte.offset<2*(64*inner p) then
      matrixByte .f16 false 64 (inner p) a ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=1 then
    if h : byte.offset<2*(inner p*8) then
      matrixByte .f16 true (inner p) 8 b ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=3 then
    if h : byte.offset<28 then parameterByte p ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=4 then
    if h : byte.offset<128 then .tensorMapFragment (aMap p) ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=5 then
    if h : byte.offset<128 then .tensorMapFragment (bMap p) ⟨byte.offset,h⟩ else other byte
  else other byte

def demoParams : Params := ⟨⟨0,0⟩,3,4096,12288,16384,20480,20608⟩
end HopperMatmul
