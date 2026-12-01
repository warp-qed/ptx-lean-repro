-- SPDX-License-Identifier: Apache-2.0
import Frontend.vendor.tx_verify.Syntax

/- Derived lexical/register utilities from mlc-ai/tx-verify, Apache-2.0.
Upstream: Core/Source/Operand.lean at 399dad554150824bb6e3784d8479808ff0c10e7b.
Original SHA256: 637bd16450739a27a157df5ccd27088314ffe62b7ad7324346d1c23ca44048ac.
Changes: separate literal datatype, project namespace, no upstream model or ISA-9.5 grammar.
These utilities do not constitute a complete source/ISA decoder or launch contract. -/
namespace PTX.Model.Source

inductive Literal where
  | integer (value : Int)
  | binary32 (bits : Nat)
  deriving DecidableEq, Repr

abbrev M := Except String

def digit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def digits (base : Nat) (d : Char → Option Nat) : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc => d c >>= fun v => digits base d cs (acc * base + v)

def octDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '7' then some (c.toNat - '0'.toNat) else none

def binDigit? (c : Char) : Option Nat :=
  if c = '0' then some 0 else if c = '1' then some 1 else none

/-- §4.5.1: `0[xX]` hexadecimal, `0[bB]` binary, a leading `0` octal, otherwise decimal. -/
def natLit? : List Char → Option Nat
  | [] => none
  | '0' :: 'x' :: cs | '0' :: 'X' :: cs => if cs = [] then none else digits 16 hexDigit? cs 0
  | '0' :: 'b' :: cs | '0' :: 'B' :: cs => if cs = [] then none else digits 2 binDigit? cs 0
  | '0' :: cs => digits 8 octDigit? cs 0
  | cs => digits 10 digit? cs 0

/-- An integer literal (§4.5.1): its value and whether its type is `.u64` — it has the `U`
suffix, or its value is not representable in `.s64`; otherwise it is `.s64`. A value not
representable in `.u64` is not a literal. -/
def intLit (text : String) (cs : List Char) : M (Nat × Bool) := do
  let (body, suffix) := if cs.getLast? = some 'U' then (cs.dropLast, true) else (cs, false)
  let some v := natLit? body | throw s!"bad literal {text}"
  unless v < 18446744073709551616 do throw s!"literal outside 64 bits {text}"
  pure (v, suffix || decide (9223372036854775808 ≤ v))

/-- Literal operand. `0f` + 8 hex digits is binary32. An integer constant is an integer literal
or one unary minus applied to one (§4.5.5: "Unary plus and minus preserve the type of the input
operand."): an `.s64` literal is negated as an integer, a `.u64` literal modulo `2^64`. The
operand holds the constant's value, in `[-2^63, 2^63)` for `.s64` and `[0, 2^64)` for `.u64`. -/
def literal (text : String) : M Literal :=
  match text.toList with
  | '0' :: 'f' :: cs | '0' :: 'F' :: cs =>
    if cs.length = 8 then
      match digits 16 hexDigit? cs 0 with
      | some v => pure (.binary32 v)
      | none => throw s!"bad float literal {text}"
    else throw s!"unsupported float literal {text}"
  | '-' :: cs => do
    let (v, unsigned) ← intLit text cs
    pure (.integer (if unsigned then ((18446744073709551616 - v) % 18446744073709551616 : Nat)
      else -(v : Int)))
  | cs => do
    let (v, _) ← intLit text cs
    pure (.integer v)

/-- Register class declared by `.reg .<type> %prefix<count>`. -/
structure RegClass where
  pre : List Char
  /-- Count zero denotes one scalar register whose exact name is `pre`. -/
  count : Nat
  /-- 1 for predicates. -/
  width : Nat
  deriving Repr

def typeWidth : String → Option Nat
  | "pred" => some 1
  | "b8" | "u8" | "s8" => some 8
  | "b16" | "u16" | "s16" | "f16" | "bf16" => some 16
  | "b32" | "u32" | "s32" | "f32" => some 32
  | "b64" | "u64" | "s64" | "f64" => some 64
  | "b128" => some 128
  | _ => none

/-- The names of a comma list `a , b , …` of at least two plain names. -/
def commaNames : List String → Option (List String)
  | [a, ",", b] => if a = "," ∨ b = "," then none else some [a, b]
  | a :: "," :: rest => if a = "," then none else (a :: ·) <$> commaNames rest
  | _ => none

/-- The register classes a `.reg` declaration declares, in source order: one name, a
parameterized name `pre<n>`, or a comma list of names `.reg .t a, b, …` (each one register). -/
def regClass : List String → M (List RegClass)
  | [".reg", ty, pre, "<", n, ">"] => do
    let some w := typeWidth (String.ofList (ty.toList.drop 1)) | throw s!"register type {ty}"
    let some c := natLit? n.toList | throw s!"register count {n}"
    unless ty.toList.head? = some '.' ∧ 0 < c do throw s!"register declaration {pre}"
    pure [⟨pre.toList, c, w⟩]
  | ".reg" :: ty :: names => do
    let some w := typeWidth (String.ofList (ty.toList.drop 1)) | throw s!"register type {ty}"
    unless ty.toList.head? = some '.' do throw s!"register type {ty}"
    let ns ← match names with
      | [name] => pure [name]
      | _ => match commaNames names with
        | some ns => pure ns
        | none => throw s!"unsupported declaration {".reg" :: ty :: names}"
    pure (ns.map fun n => ⟨n.toList, 0, w⟩)
  | ts => throw s!"unsupported declaration {ts}"

def stripPrefix : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | _ :: _, [] => none
  | p :: ps, c :: cs => if p = c then stripPrefix ps cs else none

/-- Canonical decimal index: digits without a leading zero, except `0` itself. -/
def canonIndex? : List Char → Option Nat
  | [] => none
  | ['0'] => some 0
  | '0' :: _ => none
  | cs => digits 10 digit? cs 0

/-- The number of names a class declares. -/
def RegClass.size (c : RegClass) : Nat := if c.count = 0 then 1 else c.count

/-- The decimal digits of `n`, prepended to `acc` (fuel: one step per digit). -/
def decimalAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc := Char.ofNat (n % 10 + '0'.toNat) :: acc
    if n < 10 then acc else decimalAux fuel (n / 10) acc

/-- The names a class declares, in index order. -/
def RegClass.names (c : RegClass) : List String :=
  if c.count = 0 then [String.ofList c.pre]
  else (List.range c.count).map fun i => String.ofList (c.pre ++ decimalAux (i + 1) i [])

/-- The index of `r` among the names `c` declares. -/
def RegClass.index? (c : RegClass) (r : List Char) : Option Nat :=
  if c.count = 0 then (if c.pre = r then some 0 else none)
  else match stripPrefix c.pre r with
    | some rest => match canonIndex? rest with
      | some i => if i < c.count then some i else none
      | none => none
    | none => none

/-- Width and id of `r` in each class that declares it; `base` is the id of the first name
of the first class. -/
def regMatches : List RegClass → Nat → List Char → List (Nat × Nat)
  | [], _, _ => []
  | c :: cs, base, r =>
    (match c.index? r with | some i => [(c.width, base + i)] | none => []) ++
      regMatches cs (base + c.size) r

/-- Width and id of a declared register. -/
def regInfo (classes : List RegClass) (r : String) : M (Nat × Nat) :=
  match regMatches classes 0 r.toList with
  | [x] => pure x
  | _ => throw s!"undeclared or ambiguous register {r}"

def regWidth (classes : List RegClass) (r : String) : M Nat :=
  (·.1) <$> regInfo classes r


/-- Width and unique declared-register id. Full instruction type checking is
performed by the instruction decoder, not by width lookup alone. -/
def typedRegister (classes : List RegClass) (expected : Nat) (name : String) : M Nat := do
  let (actual,id) ← regInfo classes name
  if actual = expected then pure id
  else throw s!"register {name} has width {actual}, expected {expected}"

/-- Accumulate register declarations in source order and reject overlapping
banks, including overlaps between a bank and an explicitly named register. -/
def registerClasses (declarations : List (List String)) : M (List RegClass) := do
  let classes ← declarations.foldlM (fun acc tokens => do return acc ++ (← regClass tokens)) []
  if (classes.flatMap RegClass.names).Nodup then pure classes
  else throw "duplicate or overlapping register declarations"

end PTX.Model.Source
