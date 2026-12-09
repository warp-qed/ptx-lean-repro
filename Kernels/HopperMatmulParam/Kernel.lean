import Frontend.Module
import Common.PTX.MemoryModel.Consistency
import Kernels.HopperMatmulParam.SharedLayoutProof
import Kernels.HopperMatmulParam.Ptx
namespace HopperMatmulParam
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Source ABI addresses, not descriptor values: two 128-byte by-value
objects followed by C and T. The actual host image must provide their bytes. -/
def parameterSymbols : List Source.AddressSymbol:=
  [⟨"MapA",64,0⟩,⟨"MapB",64,128⟩,⟨"C",64,256⟩,⟨"T",64,264⟩]
noncomputable def program : List Instruction:=
  (Source.decodeFlatEntryBody Kernels.HopperMatmulParam.Source.sourceFunction0 parameterSymbols).toOption.get (by decide)

def sourceHeader : Source.PTXModuleHeader:=
  (Source.decodeModuleHeader Kernels.HopperMatmulParam.Source.module.directives).toOption.get (by decide)
def sourceGlobals : List Source.StorageDecl:=
  (Source.decodeModuleGlobals Kernels.HopperMatmulParam.Source.module.globals).toOption.get (by decide)
def sourceABI : Source.SourceEntryABI:=
  (Source.decodeSourceEntryABI sourceHeader sourceGlobals Kernels.HopperMatmulParam.Source.sourceFunction0 parameterSymbols).toOption.get (by decide)

abbrev Matrix (rows cols : Nat):=Fin rows → Fin cols → ℝ

/-- parameterWindow is launch/ABI address metadata, not a host-passed global
pointer. Its bounded span may include arbitrary parameter-buffer padding. -/
structure Params where
  launch : LaunchId
  slices : BitVec 32
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64
  parameterWindow : AddressWindow

def inner (p : Params) : Nat:=16*p.slices.toNat
def geometry (p : Params) : LaunchGeometry:=
  ⟨p.launch,⟨1,1,1⟩,⟨128,1,1⟩,⟨1,1,1⟩⟩

inductive Buffer where
  | a | b | c | arguments
  deriving DecidableEq, Repr

def Buffer.allocation : Buffer → Nat
  | .a=>0 | .b=>1 | .c=>2 | .arguments=>3

def Params.pointer (p : Params) : Buffer → BitVec 64
  | .a=>p.a | .b=>p.b | .c=>p.c | .arguments=>p.parameterWindow.base

def Params.byteLength (p : Params) : Buffer → Nat
  | .a=>2*(64*inner p) | .b=>2*(inner p*8) | .c=>4*(64*8)
  | .arguments=>p.parameterWindow.size

def Buffer.alignment : Buffer → Nat
  | .a | .b=>16 | .c=>4 | .arguments=>64

def aMap (p : Params) : TensorMap2D:=tileMap p.a (inner p) 64
def bMap (p : Params) : TensorMap2D:=tileMap p.b (inner p) 8

/-- Expected VALID HOST ARGUMENT schema; execution reads actual initial
parameter bytes, not this function or a desired matrix result. -/
def parameterByte (p : Params) (byte : Fin 268) : SymbolicByte:=
  if first : byte.val<128 then .tensorMapFragment (aMap p) ⟨byte.val,first⟩
  else if second : byte.val<256 then .tensorMapFragment (bMap p) ⟨byte.val-128,by omega⟩
  else if pointer : byte.val<264 then integerBytes 8 p.c ⟨byte.val-256,by omega⟩
  else integerBytes 4 p.slices ⟨byte.val-264,by omega⟩

/-- Both the explicit parameter view and its global alias map to physical
allocation3. Actual arguments and unconstrained padding come from initial.
The same Common interpreter/Oracle/protocols are used for every kernel. -/
def memory (p : Params) (initial : InitialMemory) : MemoryEnvironment:=
  ⟨⟨⟨.b64,.b64,.b64,.b32,.b64,.b64⟩,[p.parameterWindow]⟩,fun address=>
    match address.space with
    | .global device=>
      if device=p.launch.device then
        if p.a.toNat≤address.offset.toNat ∧ address.offset.toNat<p.a.toNat+p.byteLength .a then
          some ⟨0,address.offset.toNat-p.a.toNat⟩
        else if p.b.toNat≤address.offset.toNat ∧ address.offset.toNat<p.b.toNat+p.byteLength .b then
          some ⟨1,address.offset.toNat-p.b.toNat⟩
        else if p.c.toNat≤address.offset.toNat ∧ address.offset.toNat<p.c.toNat+p.byteLength .c then
          some ⟨2,address.offset.toNat-p.c.toNat⟩
        else if p.parameterWindow.contains address.offset then
          some ⟨3,address.offset.toNat-p.parameterWindow.base.toNat⟩
        else none
      else none
    | .kernelParam device grid=>
      if device=p.launch.device ∧ grid=p.launch.grid ∧ address.offset.toNat<p.parameterWindow.size then
        some ⟨3,address.offset.toNat⟩ else none
    | .shared owner=>
      if owner.cluster.device=p.launch.device ∧ owner.cluster.grid=p.launch.grid ∧
          owner.cluster.cluster=0 ∧ owner.block=0 ∧ address.offset.toNat<4624 then
        some ⟨6,address.offset.toNat⟩ else none
    | _=>none,
    EntryParameters.imageOfBytes p.launch p.parameterWindow.size (fun byte=>initial ⟨3,byte.val⟩)⟩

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



/-- Same matrix-input range as the global-descriptor reconstruction. The
parameter-window conditions express the REAL changed ABI, not UBFree,
noMixed, a correct Oracle, or a result assumption. Padding remains arbitrary. -/
structure Pre (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) : Prop where
  atLeastTwoSlices : 2≤p.slices.toNat
  coordinateRange : inner p≤2^31
  parameterSource : p.parameterWindow.source=.generic
  parameterTarget : p.parameterWindow.target=.kernelParam p.launch.device p.launch.grid
  parameterOwner : p.parameterWindow.owner=.launch p.launch
  parameterCapacity : 268≤p.parameterWindow.size
  aligned : ∀ buffer,(p.pointer buffer).toNat%buffer.alignment=0
  noWrap : ∀ buffer,(p.pointer buffer).toNat+p.byteLength buffer≤2^64
  disjoint : ∀ first second,first≠second →
    (p.pointer first).toNat+p.byteLength first≤(p.pointer second).toNat ∨
    (p.pointer second).toNat+p.byteLength second≤(p.pointer first).toNat
  parameters : ∀ byte : Fin 268,initial ⟨3,byte.val⟩=parameterByte p byte
  inputA : ∀ byte : Fin (2*(64*inner p)),
    initial ⟨0,byte.val⟩=matrixByte .f16 false 64 (inner p) a byte
  inputB : ∀ byte : Fin (2*(inner p*8)),
    initial ⟨1,byte.val⟩=matrixByte .f16 true (inner p) 8 b byte

noncomputable def product (p : Params) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) : Matrix 64 8:=
  fun row col=>∑ k : Fin (inner p),a row k*b k col

noncomputable def Post (p : Params) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (final : InitialMemory) : Prop:=
  ∀ byte : Fin (4*(64*8)),final ⟨2,byte.val⟩=
    matrixByte .f32 false 64 8 (product p a b) byte

noncomputable def kernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch:=
  ⟨program,geometry p,profile,memory p initial,initial⟩

noncomputable def initialFor (p : Params) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (other : InitialMemory) : InitialMemory:=fun byte=>
  if byte.allocation=0 then
    if h : byte.offset<2*(64*inner p) then
      matrixByte .f16 false 64 (inner p) a ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=1 then
    if h : byte.offset<2*(inner p*8) then
      matrixByte .f16 true (inner p) 8 b ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=3 then
    if h : byte.offset<268 then parameterByte p ⟨byte.offset,h⟩ else other byte
  else other byte

def demoParameterWindow : AddressWindow:=
  ⟨.launch ⟨0,0⟩,.generic,20480,320,by decide,by decide,.kernelParam 0 0⟩
def demoParams : Params:=⟨⟨0,0⟩,3,4096,12288,16384,demoParameterWindow⟩

end HopperMatmulParam
