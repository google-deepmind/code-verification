/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.SnprintfDecimal
public import VerifiedLibraries.Musl.Proofs.Pure.Snprintf
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel

/-!
# Pure Musl 1.2.5 `printf_core` / `vsnprintf` / `snprintf` Model (`VerifiedLibraries.Musl.Proofs.Pure.SnprintfFmt`)

ISA-free, kernel-reducible pure formatting model matching Zig 0.17.1 / musl 1.2.5
`src/stdio/vfprintf.c` (`printf_core`) and `src/stdio/vsnprintf.c` (`sn_write`, `vsnprintf`) on
AArch64 LP64:
- Format AST: `FmtFlags` (`-`, `#`, `0`, `+`, ` `), `FmtLength` (`none`, `hh`, `h`, `l`, `ll`,
  `L`, `z`, `j`, `t`), `FmtConv` (`%d`, `%i`, `%u`, `%x`, `%X`, `%o`, `%p`, `%s`, `%c`, `%e`,
  `%E`, `%f`, `%F`, `%g`, `%G`, `%%`), `FmtWidth` (`none`, `.fixed w`, `.star`), `FmtPrec`
  (`none`, `.fixed p`, `.star`), `FmtSpec`.
- Exact directive formatting (`fmtPadAssemble`, `fmtDirectiveBytes`, `fmtSpecConsume`) and
  item-stream formatting (`FmtArg`, `FmtItem`, `fmtItemsBytes`, `fmtItemsFmtBytesZ`).
- Bounded-buffer truncation (`snTruncate`, `snWriteBuf`) and incremental `sn_write` chunk invariant.
- Compatibility layer: `FmtToken`, `isSafeIntFmt`, `isSafeOneStrFmt`, `RetErrorFmtKind`,
  pure token decomposition lemmas, and `<ol start="%d">` / `<U+%.4X>` bridges.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

/-! ## 1. Format Specifier AST (`FmtFlags`, `FmtLength`, `FmtConv`, `FmtSpec`) -/

/-- Printf modifier flags matching musl's `FLAGMASK` bits (`-`, `#`, `0`, `+`, ` `). -/
public structure FmtFlags where
  leftAdj   : Bool := false
  altForm   : Bool := false
  zeroPad   : Bool := false
  plusSign  : Bool := false
  spaceSign : Bool := false
  deriving DecidableEq, Repr

/-- Exact musl `fl` bitmask (`1U << (c - ' ')`). -/
@[expose] public def FmtFlags.toMask (f : FmtFlags) : BitVec 32 :=
  (if f.spaceSign then 0x00000001#32 else 0#32) |||
  (if f.altForm   then 0x00000008#32 else 0#32) |||
  (if f.plusSign  then 0x00000800#32 else 0#32) |||
  (if f.leftAdj   then 0x00002000#32 else 0#32) |||
  (if f.zeroPad   then 0x00010000#32 else 0#32)

/-- Canonical ASCII serialization of modifier flags. -/
@[expose] public def FmtFlags.toBytes (f : FmtFlags) : List (BitVec 8) :=
  (if f.leftAdj   then [0x2d#8] else []) ++ (if f.plusSign  then [0x2b#8] else []) ++
  (if f.spaceSign then [0x20#8] else []) ++ (if f.altForm   then [0x23#8] else []) ++
  (if f.zeroPad   then [0x30#8] else [])

/-- Length modifiers supported by musl 1.2.5 `printf_core`. -/
public inductive FmtLength | none | hh | h | l | ll | L | z | j | t
  deriving DecidableEq, Repr

@[expose] public def FmtLength.toBytes : FmtLength → List (BitVec 8)
  | .none => []       | .hh => [0x68#8, 0x68#8] | .h => [0x68#8]
  | .l    => [0x6c#8] | .ll => [0x6c#8, 0x6c#8] | .L => [0x4c#8]
  | .z    => [0x7a#8] | .j  => [0x6a#8]         | .t => [0x74#8]

/-- Musl `states[]` state-machine row index (`BARE=0`, `LPRE=1`, ..., `BIGLPRE=5`, ..., `JPRE=7`). -/
@[expose] public def FmtLength.stateIdx : FmtLength → Nat
  | .none => 0 | .l => 1 | .ll => 2 | .h => 3 | .hh => 4 | .L => 5 | .z => 6 | .t => 6 | .j => 7

/-- AArch64 LP64 `pop_arg` signed narrowing into `uintmax_t` (`BitVec 64`). -/
@[expose] public def FmtLength.narrowSigned (len : FmtLength) (v : BitVec 64) : BitVec 64 :=
  match len with
  | .none => (v.truncate 32).signExtend 64 | .h => (v.truncate 16).signExtend 64
  | .hh => (v.truncate 8).signExtend 64 | .l | .ll | .L | .z | .j | .t => v

/-- AArch64 LP64 `pop_arg` unsigned narrowing into `uintmax_t` (`BitVec 64`). -/
@[expose] public def FmtLength.narrowUnsigned (len : FmtLength) (v : BitVec 64) : BitVec 64 :=
  match len with
  | .none => (v.truncate 32).zeroExtend 64 | .h => (v.truncate 16).zeroExtend 64
  | .hh => (v.truncate 8).zeroExtend 64 | .l | .ll | .L | .z | .j | .t => v

/-- Supported `printf_core` conversion specifiers. -/
public inductive FmtConv | d | i | u | x | X | o | p | s | c | e | E | f | F | g | G | percent
  deriving DecidableEq, Repr

@[expose] public def FmtConv.toByte : FmtConv → BitVec 8
  | .d => 0x64#8 | .i => 0x69#8 | .u => 0x75#8 | .x => 0x78#8 | .X => 0x58#8
  | .o => 0x6f#8 | .p => 0x70#8 | .s => 0x73#8 | .c => 0x63#8
  | .e => 0x65#8 | .E => 0x45#8 | .f => 0x66#8 | .F => 0x46#8 | .g => 0x67#8 | .G => 0x47#8
  | .percent => 0x25#8

/-- Whether `c` is a decimal floating-point conversion specifier (`%e`/`%E`/`%f`/`%F`/`%g`/`%G`). -/
@[expose] public def FmtConv.isDecFloat : FmtConv → Bool
  | .e | .E | .f | .F | .g | .G => true
  | _ => false

public theorem FmtConv.isDecFloatConv_toByte {conv : FmtConv} (h : conv.isDecFloat = true) :
    FmtFp.isDecFloatConv (conv.toByte.zeroExtend 32) = true := by
  cases conv <;> first | exact absurd h (by decide) | decide

/-- Field width specification (absent, static positive decimal, or dynamic `*`). -/
public inductive FmtWidth | none | fixed (w : Nat) | star
  deriving DecidableEq, Repr

@[expose] public def FmtWidth.toBytes : FmtWidth → List (BitVec 8)
  | .none => [] | .fixed w => if w = 0 then [] else fmtDecDigits w | .star => [0x2a#8]

/-- Precision specification (absent, static `.N`, or dynamic `.*`). -/
public inductive FmtPrec | none | fixed (p : Nat) | star
  deriving DecidableEq, Repr

@[expose] public def FmtPrec.toBytes : FmtPrec → List (BitVec 8)
  | .none => [] | .fixed p => 0x2e#8 :: fmtDecDigits p | .star => [0x2e#8, 0x2a#8]

/-- Structured representation of a single `%...` conversion directive. -/
public structure FmtSpec where
  flags  : FmtFlags  := {}
  width  : FmtWidth  := .none
  prec   : FmtPrec   := .none
  length : FmtLength := .none
  conv   : FmtConv
  deriving DecidableEq, Repr

/-- Reconstruct the ASCII bytes of a `%...` conversion directive. -/
@[expose] public def FmtSpec.toBytes (s : FmtSpec) : List (BitVec 8) :=
  match s.conv with
  | .percent => [0x25#8, 0x25#8]
  | _ =>
    [0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
      s.length.toBytes ++ [s.conv.toByte]

/-- Number of arguments consumed by `s` (`0` for `%%`; `1` plus dynamic `*` / `.*` args). -/
@[expose] public def FmtSpec.argCount (s : FmtSpec) : Nat :=
  match s.conv with
  | .percent => 0
  | _ => (match s.width with | .star => 1 | _ => 0) + (match s.prec with | .star => 1 | _ => 0) + 1

/-! ## 2. Arguments & Exact Musl 1.2.5 Directive Formatter -/

/-- Pure argument value passed to `printf_core` (scalars use AArch64 GPR/FPR slots). -/
public inductive FmtArg
  | int (v : BitVec 64)
  | str (bs : List (BitVec 8))
  | nullStr
  | f64 (v : BitVec 64)
  | f128 (v : BitVec 128)
  deriving DecidableEq, Repr

public abbrev FmtArg.ofInt32  (v : BitVec 32) : FmtArg := .int (v.signExtend 64)
public abbrev FmtArg.ofUInt32 (v : BitVec 32) : FmtArg := .int (v.zeroExtend 64)
public abbrev FmtArg.ofInt64  (v : BitVec 64) : FmtArg := .int v
public abbrev FmtArg.ofUInt64 (v : BitVec 64) : FmtArg := .int v
public abbrev FmtArg.ofNat    (n : Nat)       : FmtArg := .int (BitVec.ofNat 64 n)
public abbrev FmtArg.ofByte   (b : BitVec 8)  : FmtArg := .int (b.zeroExtend 64)
public abbrev FmtArg.ofPtr    (p : BitVec 64) : FmtArg := .int p

@[expose] public def FmtArg.asInt64 : FmtArg → BitVec 64 | .int v => v | _ => 0#64

/-- Promote a `FmtArg` floating-point payload to IEEE 754 `binary128` (`long double` on AArch64). -/
@[expose] public def FmtArg.asF128 : FmtArg → BitVec 128
  | .f64 d => FmtFp.f64ToF128 d
  | .f128 q => q
  | _ => 0#128

/-- Literal `"(null)"` emitted by musl `%s` on a NULL pointer. -/
public abbrev nullStrBytes : List (BitVec 8) := [0x28#8, 0x6e#8, 0x75#8, 0x6c#8, 0x6c#8, 0x29#8]

/-- Musl 1.2.5 6-part output assembly (`vfprintf.c` lines 632–644):
    left spaces, prefix, width zeros, precision zeros, body/digits, right spaces. -/
@[expose] public def fmtPadAssemble (fl : FmtFlags) (w p : Nat)
    (prefixBs bodyBs : List (BitVec 8)) : List (BitVec 8) :=
  let effZero := fl.zeroPad && !fl.leftAdj
  let pFinal  := max p bodyBs.length
  let padLen  := w - (prefixBs.length + pFinal)
  let leftSp  := if !fl.leftAdj && !effZero then List.replicate padLen 0x20#8 else []
  let wZeros  := if !fl.leftAdj &&  effZero then List.replicate padLen 0x30#8 else []
  let pZeros  := List.replicate (pFinal - bodyBs.length) 0x30#8
  let rightSp := if  fl.leftAdj             then List.replicate padLen 0x20#8 else []
  leftSp ++ prefixBs ++ wZeros ++ pZeros ++ bodyBs ++ rightSp

/-- Exact emitted length of `fmtPadAssemble`, matching musl's `l = max w (pl + max p (z - a))`. -/
public theorem fmtPadAssemble_length (fl : FmtFlags) (w p : Nat)
    (prefixBs bodyBs : List (BitVec 8)) :
    (fmtPadAssemble fl w p prefixBs bodyBs).length =
      max w (prefixBs.length + max p bodyBs.length) := by
  unfold fmtPadAssemble
  cases hL : fl.leftAdj <;> cases hZ : fl.zeroPad <;>
    simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte,
      List.length_append, List.length_replicate, List.length_nil] <;> omega

/-- Exact musl 1.2.5 byte output for one resolved directive (`vfprintf.c` lines 545–644). -/
@[expose] public def fmtDirectiveBytes (fl0 : FmtFlags) (w : Nat) (prec : Option Nat)
    (len : FmtLength) (conv : FmtConv) (arg : FmtArg) : List (BitVec 8) :=
  let fl := if fl0.leftAdj then { fl0 with zeroPad := false } else fl0
  let flInt := if prec.isSome then { fl with zeroPad := false } else fl
  match conv with
  | .percent => [0x25#8]
  | .d | .i =>
    let s := len.narrowSigned arg.asInt64
    let isNeg := s.msb
    let mag := if isNeg then (-s).toNat else s.toNat
    let pfx : List (BitVec 8) :=
      if isNeg then [0x2d#8] else if fl.plusSign then [0x2b#8]
      else if fl.spaceSign then [0x20#8] else []
    let digs := fmtDecDigitsRaw mag
    let p' := if mag = 0 ∧ prec = some 0 then 0
      else max (prec.getD 0) (digs.length + if mag = 0 then 1 else 0)
    fmtPadAssemble flInt w p' pfx digs
  | .u =>
    let u := len.narrowUnsigned arg.asInt64
    let digs := fmtDecDigitsRaw u.toNat
    let p' := if u = 0#64 ∧ prec = some 0 then 0
      else max (prec.getD 0) (digs.length + if u = 0#64 then 1 else 0)
    fmtPadAssemble flInt w p' [] digs
  | .x | .X =>
    let lower := (conv == .x)
    let u := len.narrowUnsigned arg.asInt64
    let digs := fmtHexDigitsRaw lower u.toNat
    let pfx : List (BitVec 8) :=
      if u != 0#64 && fl.altForm then [0x30#8, if lower then 0x78#8 else 0x58#8] else []
    let p' := if u = 0#64 ∧ prec = some 0 then 0
      else max (prec.getD 0) (digs.length + if u = 0#64 then 1 else 0)
    fmtPadAssemble flInt w p' pfx digs
  | .o =>
    let u := len.narrowUnsigned arg.asInt64
    let digs := fmtOctDigitsRaw u.toNat
    let pAlt := if fl.altForm then max (prec.getD 0) (digs.length + 1) else prec.getD 0
    let p' := if u = 0#64 ∧ pAlt = 0 ∧ prec = some 0 then 0
      else max pAlt (digs.length + if u = 0#64 then 1 else 0)
    fmtPadAssemble flInt w p' [] digs
  | .p =>
    let u := arg.asInt64
    let digs := fmtHexDigitsRaw true u.toNat
    let pfx : List (BitVec 8) := if u != 0#64 then [0x30#8, 0x78#8] else []
    let pBase := match prec with | none => 0 | some pNat => max pNat 16
    let p' := max pBase (digs.length + if u = 0#64 then 1 else 0)
    fmtPadAssemble flInt w p' pfx digs
  | .c => fmtPadAssemble { fl with zeroPad := false } w 1 [] [arg.asInt64.truncate 8]
  | .s =>
    let src := match arg with | .str bs => bs | _ => nullStrBytes
    let body := match prec with | none => src | some pNat => src.take pNat
    fmtPadAssemble { fl with zeroPad := false } w body.length [] body
  | .e | .E | .f | .F | .g | .G =>
    let pBv : BitVec 32 := match prec with | none => 0xffffffff#32 | some p => BitVec.ofNat 32 p
    FmtFp.fmtFpDecBytes arg.asF128 (BitVec.ofNat 32 w) pBv fl.toMask (conv.toByte.zeroExtend 32)

/-- Normalized flag mask never sets both `LEFT_ADJ` and `ZERO_PAD` (`fmt_fp` precondition). -/
public theorem fmtFlags_norm_noZeroPad_mask (fl0 : FmtFlags) :
    let flNorm : FmtFlags := if fl0.leftAdj then { fl0 with zeroPad := false } else fl0
    (flNorm.toMask &&& FmtFp.flLeftAdj) ≠ 0#32 → (flNorm.toMask &&& FmtFp.flZeroPad) = 0#32 := by
  cases fl0 with
  | mk l a z p s => cases l <;> cases a <;> cases z <;> cases p <;> cases s <;> decide

/-- Normalized flag mask equals the bit-level `b91` `LEFT_ADJ` → clear `ZERO_PAD` instruction. -/
public theorem fmtFlags_norm_mask_eq_b91 (fl0 : FmtFlags) :
    (if fl0.leftAdj then { fl0 with zeroPad := false } else fl0).toMask =
      (if (fl0.toMask &&& 0x2000#32) ≠ 0#32 then fl0.toMask &&& ~~~0x10000#32 else fl0.toMask) := by
  cases fl0 with
  | mk l a z p s => cases l <;> cases a <;> cases z <;> cases p <;> cases s <;> decide

/-- Consume dynamic `*` width, `.*` precision, and conversion arguments from `args` in musl's
    exact order, returning `(emittedBytes, remainingArgs)`. -/
@[expose] public def fmtSpecConsume (spec : FmtSpec) (args : List FmtArg) :
    List (BitVec 8) × List FmtArg :=
  if spec.conv == .percent then ([0x25#8], args)
  else
    let (fl1, w, args1) :=
      match spec.width with
      | .none => (spec.flags, 0, args) | .fixed n => (spec.flags, n, args)
      | .star =>
        let wi := ((args.headD (.int 0#64)).asInt64.truncate 32).toInt
        if wi < 0 then ({ spec.flags with leftAdj := true }, wi.natAbs, args.tail)
        else (spec.flags, wi.toNat, args.tail)
    let (prec, args2) :=
      match spec.prec with
      | .none => (none, args1) | .fixed p => (some p, args1)
      | .star =>
        let pi := ((args1.headD (.int 0#64)).asInt64.truncate 32).toInt
        if pi < 0 then (none, args1.tail) else (some pi.toNat, args1.tail)
    (fmtDirectiveBytes fl1 w prec spec.length spec.conv (args2.headD (.int 0#64)), args2.tail)

private theorem list_tail_eq_drop1 {α : Type} (xs : List α) : xs.tail = xs.drop 1 := by
  cases xs <;> rfl

public theorem fmtSpecConsume_snd (spec : FmtSpec) (args : List FmtArg) :
    (fmtSpecConsume spec args).2 = args.drop spec.argCount := by
  by_cases hpct : spec.conv = .percent
  · simp [fmtSpecConsume, FmtSpec.argCount, hpct]
  · have hbeq : (spec.conv == .percent) = false := beq_false_of_ne hpct
    have hArg : spec.argCount =
        (match spec.width with | .star => 1 | _ => 0) +
        (match spec.prec with | .star => 1 | _ => 0) + 1 := by
      unfold FmtSpec.argCount
      cases hc : spec.conv <;> first | exact absurd hc hpct | rfl
    rw [hArg]; unfold fmtSpecConsume
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases spec.width <;> cases spec.prec <;>
      simp only [list_tail_eq_drop1] <;>
      (try split) <;> (try split) <;> simp only [List.drop_drop] <;> rfl

/-! ## 3. Format Items & Full Format-String Stream (`FmtItem`, `fmtItemsBytes`) -/

/-- A format string decomposed into literal byte runs and structured conversion directives. -/
public inductive FmtItem | lit (bs : List (BitVec 8)) | spec (s : FmtSpec)
  deriving DecidableEq, Repr

/-- Predicate asserting a single directive uses neither decimal float conversions nor `%L`. -/
@[expose] public def FmtSpecNoFloat (s : FmtSpec) : Prop :=
  s.conv.isDecFloat = false ∧ s.length ≠ .L

/-- Predicate asserting every directive in `items` uses neither decimal float nor `%L`. -/
@[expose] public def FmtItemsNoFloat : List FmtItem → Prop
  | [] => True
  | .lit _ :: rest => FmtItemsNoFloat rest
  | .spec s :: rest => FmtSpecNoFloat s ∧ FmtItemsNoFloat rest

public theorem fmtItemsNoFloat_iff (items : List FmtItem) :
    FmtItemsNoFloat items ↔ ∀ s, .spec s ∈ items → FmtSpecNoFloat s := by
  induction items with
  | nil => simp [FmtItemsNoFloat]
  | cons it rest ih =>
    cases it with
    | lit _ => simp [FmtItemsNoFloat, ih]
    | spec s => simp [FmtItemsNoFloat, ih]

@[expose] public def FmtItem.toFmtBytes : FmtItem → List (BitVec 8)
  | .lit bs => bs | .spec s => s.toBytes
@[expose] public def FmtItem.argCount : FmtItem → Nat | .lit _ => 0 | .spec s => s.argCount
/-- Reconstruct the non-NUL format string bytes from `items`. -/
@[expose] public def fmtItemsFmtBytes (items : List FmtItem) : List (BitVec 8) :=
  items.flatMap FmtItem.toFmtBytes
/-- Reconstruct the NUL-terminated C format string bytes from `items`. -/
@[expose] public def fmtItemsFmtBytesZ (items : List FmtItem) : List (BitVec 8) :=
  fmtItemsFmtBytes items ++ [0#8]
/-- Total number of `va_list` arguments consumed by `items`. -/
@[expose] public def fmtItemsArgCount : List FmtItem → Nat
  | [] => 0 | it :: rest => it.argCount + fmtItemsArgCount rest
/-- Full formatted byte output of `printf_core` for `items` and `args`. -/
@[expose] public def fmtItemsBytes : List FmtItem → List FmtArg → List (BitVec 8)
  | [], _ => []
  | .lit bs :: rest, args => bs ++ fmtItemsBytes rest args
  | .spec s :: rest, args => (fmtSpecConsume s args).1 ++ fmtItemsBytes rest (fmtSpecConsume s args).2

public theorem fmtItemsBytes_nil (args : List FmtArg) : fmtItemsBytes [] args = [] := rfl
public theorem fmtItemsBytes_lit (bs : List (BitVec 8)) (rest : List FmtItem) (args : List FmtArg) :
    fmtItemsBytes (.lit bs :: rest) args = bs ++ fmtItemsBytes rest args := rfl
public theorem fmtItemsBytes_spec (s : FmtSpec) (rest : List FmtItem) (args : List FmtArg) :
    fmtItemsBytes (.spec s :: rest) args =
      (fmtSpecConsume s args).1 ++ fmtItemsBytes rest (args.drop s.argCount) := by
  dsimp only [fmtItemsBytes]; rw [fmtSpecConsume_snd]

public theorem fmtItemsArgCount_append (xs ys : List FmtItem) :
    fmtItemsArgCount (xs ++ ys) = fmtItemsArgCount xs + fmtItemsArgCount ys := by
  induction xs with
  | nil => simp [fmtItemsArgCount]
  | cons x xs ih => simp [fmtItemsArgCount, ih, Nat.add_assoc]

public theorem fmtItemsBytes_append :
    ∀ (xs ys : List FmtItem) (args : List FmtArg),
      fmtItemsBytes (xs ++ ys) args =
        fmtItemsBytes xs args ++ fmtItemsBytes ys (args.drop (fmtItemsArgCount xs))
  | [], ys, args => by simp [fmtItemsBytes, fmtItemsArgCount]
  | .lit bs :: xs, ys, args => by
    simp only [List.cons_append, fmtItemsBytes_lit, fmtItemsArgCount, FmtItem.argCount,
      Nat.zero_add, fmtItemsBytes_append xs ys args, List.append_assoc]
  | .spec s :: xs, ys, args => by
    simp only [List.cons_append, fmtItemsBytes_spec, fmtItemsArgCount, FmtItem.argCount,
      fmtItemsBytes_append xs ys (args.drop s.argCount), List.drop_drop, List.append_assoc,
      Nat.add_comm]

/-! ## 4. Bounded-Buffer Truncation (`snTruncate`, `snWriteBuf`) & `sn_write` Invariant -/

/-- Bytes written by `vsnprintf(dst, bufCap, ...)`: `[]` if `bufCap = 0`, else `out.take (bufCap - 1) ++ [0#8]`. -/
@[expose] public def snTruncate (bufCap : Nat) (out : List (BitVec 8)) : List (BitVec 8) :=
  if bufCap = 0 then [] else out.take (bufCap - 1) ++ [0#8]

/-- Full `buf.length`-byte destination buffer state after `vsnprintf`, preserving untouched tail bytes. -/
@[expose] public def snWriteBuf (buf out : List (BitVec 8)) : List (BitVec 8) :=
  if buf.length = 0 then []
  else let w := out.take (buf.length - 1) ++ [0#8]; w ++ buf.drop w.length

public theorem snTruncate_zero (out : List (BitVec 8)) : snTruncate 0 out = [] := rfl
public theorem snTruncate_pos {bufCap : Nat} (h : 1 ≤ bufCap) (out : List (BitVec 8)) :
    snTruncate bufCap out = out.take (bufCap - 1) ++ [0#8] := by
  unfold snTruncate
  have hne : bufCap ≠ 0 := by omega
  simp [hne]
public theorem snTruncate_length {bufCap : Nat} (h : 1 ≤ bufCap) (out : List (BitVec 8)) :
    (snTruncate bufCap out).length = min out.length (bufCap - 1) + 1 := by
  rw [snTruncate_pos h, List.length_append, List.length_take, List.length_singleton]; omega
public theorem snTruncate_length_le (bufCap : Nat) (out : List (BitVec 8)) :
    (snTruncate bufCap out).length ≤ bufCap := by
  by_cases h0 : bufCap = 0
  · subst h0; simp [snTruncate_zero]
  · rw [snTruncate_length (by omega)]; omega
public theorem snTruncate_of_fit {bufCap : Nat} {out : List (BitVec 8)}
    (h : out.length + 1 ≤ bufCap) : snTruncate bufCap out = out ++ [0#8] := by
  rw [snTruncate_pos (by omega), List.take_of_length_le (by omega)]
public theorem snWriteBuf_length (buf out : List (BitVec 8)) :
    (snWriteBuf buf out).length = buf.length := by
  unfold snWriteBuf; by_cases h0 : buf.length = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, List.length_append, List.length_drop,
      List.length_take, List.length_singleton]; omega
public theorem snWriteBuf_take_snTruncate (buf out : List (BitVec 8)) :
    (snWriteBuf buf out).take (snTruncate buf.length out).length = snTruncate buf.length out := by
  unfold snWriteBuf snTruncate; by_cases h0 : buf.length = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, List.take_left]
/-- Incremental `sn_write` cookie associativity. -/
public theorem snCookie_take_append (cap : Nat) (full chunk : List (BitVec 8)) :
    full.take cap ++ chunk.take (cap - (full.take cap).length) = (full ++ chunk).take cap := by
  rw [List.take_append, List.length_take]
  by_cases h : full.length ≤ cap
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), Nat.sub_self, Nat.sub_eq_zero_of_le (by omega)]

/-! ## 5. Compatibility Layer (`FmtToken`, `isSafeIntFmt`, `RetErrorFmtKind`, Bridges) -/

/-- Compact format token algebra compatible with `RetErrorFmtKind` and general `FmtSpec`. -/
public inductive FmtToken | lit (bs : List (BitVec 8)) | specD | specC | spec04x | specS | spec (s : FmtSpec)
  deriving DecidableEq, Repr

@[expose] public def FmtToken.toFmtItem : FmtToken → FmtItem
  | .lit bs => .lit bs | .specD => .spec { conv := .d } | .specC => .spec { conv := .c }
  | .spec04x => .spec { flags := { zeroPad := true }, width := .fixed 4, conv := .x }
  | .specS => .spec { conv := .s } | .spec s => .spec s

@[expose] public def FmtToken.bytes (t : FmtToken) : List (BitVec 8) := t.toFmtItem.toFmtBytes
@[expose] public def FmtToken.isSpec : FmtToken → Bool | .lit _ => false | _ => true
@[expose] public def fmtTokensBytes (toks : List FmtToken) : List (BitVec 8) := toks.flatMap FmtToken.bytes
@[expose] public def fmtTokensToItems (toks : List FmtToken) : List FmtItem := toks.map FmtToken.toFmtItem

public theorem fmtTokensBytes_cons (t : FmtToken) (ts : List FmtToken) :
    fmtTokensBytes (t :: ts) = t.bytes ++ fmtTokensBytes ts := rfl

public theorem fmtItemsFmtBytes_of_tokens (toks : List FmtToken) :
    fmtItemsFmtBytes (fmtTokensToItems toks) = fmtTokensBytes toks := by
  induction toks with
  | nil => rfl
  | cons t ts ih =>
    simp only [fmtItemsFmtBytes, fmtTokensToItems, fmtTokensBytes, List.map_cons,
      List.flatMap_cons, FmtToken.bytes] at ih ⊢; rw [ih]

/-- Check whether `fmt` contains only non-NUL literals and at most `k` of `%d`, `%c`, `%04x`. -/
@[expose] public def isSafeIntFmt : Nat → List (BitVec 8) → Bool
  | _, [] => true
  | 0, 0x25#8 :: _ => false
  | k + 1, 0x25#8 :: 0x64#8 :: rest => isSafeIntFmt k rest
  | k + 1, 0x25#8 :: 0x63#8 :: rest => isSafeIntFmt k rest
  | k + 1, 0x25#8 :: 0x30#8 :: 0x34#8 :: 0x78#8 :: rest => isSafeIntFmt k rest
  | _, 0x25#8 :: _ => false
  | k, b :: rest => (b != 0#8) && isSafeIntFmt k rest

/-- Check whether `fmt` contains only non-NUL literals and at most one `%s` (`0` other `%`s). -/
@[expose] public def isSafeOneStrFmt : Bool → List (BitVec 8) → Bool
  | _, [] => true
  | false, 0x25#8 :: 0x73#8 :: rest => isSafeOneStrFmt true rest
  | _, 0x25#8 :: _ => false
  | seen, b :: rest => (b != 0#8) && isSafeOneStrFmt seen rest

/-- Pure format-string classification matching `cVsnprintfEbufBoundedSpec`. -/
public inductive RetErrorFmtKind | noPtrArgs (fmt : List (BitVec 8)) | oneStrArg (fmt s : List (BitVec 8))
  deriving DecidableEq, Repr
@[expose] public def RetErrorFmtKind.fmt : RetErrorFmtKind → List (BitVec 8)
  | .noPtrArgs f => f | .oneStrArg f _ => f
@[expose] public def RetErrorFmtKind.isValid : RetErrorFmtKind → Prop
  | .noPtrArgs f => 0#8 ∉ f ∧ isSafeIntFmt 2 f = true ∧ f.length ≤ 1024
  | .oneStrArg f s =>
    0#8 ∉ f ∧ isSafeOneStrFmt false f = true ∧ f.length ≤ 1024 ∧ 0#8 ∉ s ∧ s.length ≤ 16777216
@[expose] public def consLitToken (b : BitVec 8) : List FmtToken → List FmtToken
  | .lit bs :: ts => .lit (b :: bs) :: ts | ts => .lit [b] :: ts
private theorem fmtTokensBytes_consLitToken (b : BitVec 8) (ts : List FmtToken) :
    fmtTokensBytes (consLitToken b ts) = b :: fmtTokensBytes ts := by
  cases ts with | nil => rfl | cons t tl => cases t <;> rfl
private theorem isSafeIntFmt_nonPct {k : Nat} {b : BitVec 8} {rest : List (BitVec 8)}
    (hp : b ≠ 0x25#8) : isSafeIntFmt k (b :: rest) = ((b != 0#8) && isSafeIntFmt k rest) := by
  cases k <;> (conv => lhs; unfold isSafeIntFmt) <;> split <;> simp_all

/-- Pure decomposition of any `isSafeIntFmt k f = true` into `FmtToken`s. -/
public theorem tokens_of_safeIntFmt_pure :
    ∀ (k : Nat) (f : List (BitVec 8)),
      isSafeIntFmt k f = true → ∃ toks : List FmtToken, fmtTokensBytes toks = f
  | _, [], _ => ⟨[], rfl⟩
  | 0, b :: rest, hfmt => by
    by_cases hp : b = 0x25#8
    · subst hp; simp [isSafeIntFmt] at hfmt
    · rw [isSafeIntFmt_nonPct hp] at hfmt
      obtain ⟨ts, hts⟩ := tokens_of_safeIntFmt_pure 0 rest (Bool.and_eq_true_iff.mp hfmt).2
      exact ⟨consLitToken b ts, by rw [fmtTokensBytes_consLitToken, hts]⟩
  | k + 1, b :: rest, hfmt => by
    by_cases hp : b = 0x25#8
    · subst hp
      by_cases hc : (∃ tl, rest = 0x64#8 :: tl) ∨ (∃ tl, rest = 0x63#8 :: tl) ∨
          (∃ tl, rest = 0x30#8 :: 0x34#8 :: 0x78#8 :: tl)
      · rcases hc with ⟨tl, rfl⟩ | ⟨tl, rfl⟩ | ⟨tl, rfl⟩
        · obtain ⟨ts, hts⟩ := tokens_of_safeIntFmt_pure k tl hfmt
          exact ⟨.specD :: ts, by rw [fmtTokensBytes_cons, hts]; rfl⟩
        · obtain ⟨ts, hts⟩ := tokens_of_safeIntFmt_pure k tl hfmt
          exact ⟨.specC :: ts, by rw [fmtTokensBytes_cons, hts]; rfl⟩
        · obtain ⟨ts, hts⟩ := tokens_of_safeIntFmt_pure k tl hfmt
          exact ⟨.spec04x :: ts, by rw [fmtTokensBytes_cons, hts]; rfl⟩
      · have hf : isSafeIntFmt (k + 1) (0x25#8 :: rest) = false := by
          unfold isSafeIntFmt; split <;> simp_all
        exact absurd (hf.symm.trans hfmt) Bool.false_ne_true
    · rw [isSafeIntFmt_nonPct hp] at hfmt
      obtain ⟨ts, hts⟩ := tokens_of_safeIntFmt_pure (k + 1) rest (Bool.and_eq_true_iff.mp hfmt).2
      exact ⟨consLitToken b ts, by rw [fmtTokensBytes_consLitToken, hts]⟩

/-- Pure decomposition of any `isSafeOneStrFmt seen f = true` into `FmtToken`s. -/
public theorem tokens_of_safeOneStrFmt_pure :
    ∀ (seen : Bool) (f : List (BitVec 8)),
      isSafeOneStrFmt seen f = true → ∃ toks : List FmtToken, fmtTokensBytes toks = f
  | _, [], _ => ⟨[], rfl⟩
  | seen, b :: rest, hfmt => by
    by_cases hp : b = 0x25#8
    · subst hp; cases seen with
      | true => simp [isSafeOneStrFmt] at hfmt
      | false => cases rest with
        | nil => simp [isSafeOneStrFmt] at hfmt
        | cons c1 tl =>
          by_cases hc1 : c1 = 0x73#8
          · subst hc1; obtain ⟨ts, hts⟩ := tokens_of_safeOneStrFmt_pure true tl hfmt
            exact ⟨.specS :: ts, by rw [fmtTokensBytes_cons, hts]; rfl⟩
          · have hf : isSafeOneStrFmt false (0x25#8 :: c1 :: tl) = false := by
              unfold isSafeOneStrFmt; split <;> simp_all
            exact absurd (hf.symm.trans hfmt) Bool.false_ne_true
    · have hstep : isSafeOneStrFmt seen (b :: rest) = ((b != 0#8) && isSafeOneStrFmt seen rest) := by
        conv => lhs; unfold isSafeOneStrFmt
        split <;> simp_all
      rw [hstep] at hfmt; obtain ⟨_, hrest⟩ := Bool.and_eq_true_iff.mp hfmt
      obtain ⟨ts, hts⟩ := tokens_of_safeOneStrFmt_pure seen rest hrest
      exact ⟨consLitToken b ts, by rw [fmtTokensBytes_consLitToken, hts]⟩

/-- `<ol start="%d">` as `List FmtItem`. -/
public abbrev olStartItems : List FmtItem := [.lit olStartPrefixBytes, .spec { conv := .d }, .lit [0x22#8]]
public theorem olStartItems_fmtBytes : fmtItemsFmtBytesZ olStartItems = olStartFmtBytes := rfl

/-- Bridge: `fmtItemsBytes olStartItems [.ofNat start]` equals `olStartBytes start` (`start < 2^31`). -/
public theorem fmtItemsBytes_olStart {start : Nat} (h : start < 2 ^ 31) :
    fmtItemsBytes olStartItems [.ofNat start] = olStartBytes start := by
  by_cases h0 : start = 0
  · subst h0; unfold olStartBytes; rw [natDecBytes_lt10 (by decide : 0 < 10)]; rfl
  have hnarrow : FmtLength.narrowSigned .none (BitVec.ofNat 64 start) = BitVec.ofNat 64 start := by
    apply BitVec.eq_of_toNat_eq; unfold FmtLength.narrowSigned
    have htr : (BitVec.truncate 32 (BitVec.ofNat 64 start)).toNat = start := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : start < 2 ^ 64), Nat.mod_eq_of_lt (by omega : start < 2 ^ 32)]
    have hmsb : (BitVec.truncate 32 (BitVec.ofNat 64 start)).msb = false := by
      rw [BitVec.msb_eq_decide, htr]; exact decide_eq_false (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth, htr, BitVec.toNat_ofNat]
  have hmsb64 : (BitVec.ofNat 64 start).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; exact decide_eq_false (by omega)
  have htoNat : (BitVec.ofNat 64 start).toNat = start := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold olStartItems olStartBytes
  simp only [fmtItemsBytes, fmtSpecConsume, fmtDirectiveBytes, FmtArg.asInt64,
    hnarrow, hmsb64, htoNat, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.getD_none,
    List.headD, List.tail, List.append_nil, List.append_assoc]
  unfold fmtPadAssemble; rw [fmtDecDigitsRaw_pos_eq_natDecBytes (by omega) (by omega)]; simp [h0]

/-- `"<U+%.4X>"` as `List FmtItem`. -/
public abbrev u04XItems : List FmtItem :=
  [.lit [0x3c#8, 0x55#8, 0x2b#8], .spec { prec := .fixed 4, conv := .X }, .lit [0x3e#8]]
public theorem u04XItems_fmtBytes : fmtItemsFmtBytesZ u04XItems = u04XFmtBytes := rfl

/-- Bridge: `fmtItemsBytes u04XItems [.ofUInt32 c]` equals `u04XBodyBytes c` (`c.toNat ≤ 0x1F`). -/
public theorem fmtItemsBytes_u04X (c : BitVec 32) (hc : c.toNat ≤ 0x1F) :
    fmtItemsBytes u04XItems [.ofUInt32 c] = u04XBodyBytes c := by
  have hcEq : c = BitVec.ofNat 32 c.toNat := by simp
  rw [hcEq]; generalize c.toNat = n at hc
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | n + 32 => omega

/-! ## 6. Kernel-Checked Formatting Sanity Tests -/

private theorem sanity_d_neg : fmtDirectiveBytes {} 0 none .none .d (.ofInt32 (-42#32)) = [0x2d#8, 0x34#8, 0x32#8] := rfl
private theorem sanity_d_plus_zero : fmtDirectiveBytes { plusSign := true, zeroPad := true } 5 none .none .d (.ofNat 7) = [0x2b#8, 0x30#8, 0x30#8, 0x30#8, 0x37#8] := rfl
private theorem sanity_d_zero_prec0 : fmtDirectiveBytes {} 3 (some 0) .none .d (.ofNat 0) = [0x20#8, 0x20#8, 0x20#8] := rfl
private theorem sanity_lld_min : fmtDirectiveBytes {} 0 none .ll .d (.ofInt64 0x8000000000000000#64) =
    [0x2d#8, 0x39#8, 0x32#8, 0x32#8, 0x33#8, 0x33#8, 0x37#8, 0x32#8, 0x30#8, 0x33#8,
     0x36#8, 0x38#8, 0x35#8, 0x34#8, 0x37#8, 0x37#8, 0x35#8, 0x38#8, 0x30#8, 0x38#8] := rfl
private theorem sanity_zu_max : fmtDirectiveBytes {} 0 none .z .u (.ofUInt64 0xffffffffffffffff#64) =
    [0x31#8, 0x38#8, 0x34#8, 0x34#8, 0x36#8, 0x37#8, 0x34#8, 0x34#8, 0x30#8, 0x37#8,
     0x33#8, 0x37#8, 0x30#8, 0x39#8, 0x35#8, 0x35#8, 0x31#8, 0x36#8, 0x31#8, 0x35#8] := rfl
private theorem sanity_x_alt : fmtDirectiveBytes { altForm := true } 0 none .none .x (.ofNat 0x2a) = [0x30#8, 0x78#8, 0x32#8, 0x61#8] := rfl
private theorem sanity_o_alt_zero_prec0 : fmtDirectiveBytes { altForm := true } 0 (some 0) .none .o (.ofNat 0) = [0x30#8] := rfl
private theorem sanity_p_null : fmtDirectiveBytes {} 0 none .none .p (.ofPtr 0#64) = [0x30#8] := rfl
private theorem sanity_p_nonzero : fmtDirectiveBytes {} 0 none .none .p (.ofPtr 0x1a#64) = [0x30#8, 0x78#8, 0x31#8, 0x61#8] := rfl
private theorem sanity_p_prec0_null : fmtDirectiveBytes {} 0 (some 0) .none .p (.ofPtr 0#64) = List.replicate 16 0x30#8 := rfl
private theorem sanity_p_prec0_nonzero : fmtDirectiveBytes {} 0 (some 0) .none .p (.ofPtr 0x1a#64) = [0x30#8, 0x78#8] ++ List.replicate 14 0x30#8 ++ [0x31#8, 0x61#8] := rfl
private theorem sanity_star_prec_str : fmtItemsBytes [.spec { width := .star, prec := .star, conv := .s }] [.ofInt32 (-5#32), .ofNat 3, .str [0x61#8, 0x62#8, 0x63#8, 0x64#8, 0x65#8]] = [0x61#8, 0x62#8, 0x63#8, 0x20#8, 0x20#8] := rfl
private theorem sanity_s_null : fmtDirectiveBytes {} 0 none .none .s .nullStr = nullStrBytes := rfl
private theorem sanity_percent_c : fmtItemsBytes [.spec { conv := .percent }, .spec { conv := .c }] [.ofByte 0x41#8] = [0x25#8, 0x41#8] := rfl
private theorem sanity_snTruncate : snTruncate 4 [0x61#8, 0x62#8, 0x63#8, 0x64#8] = [0x61#8, 0x62#8, 0x63#8, 0x00#8] := rfl

end VerifiedLibraries.Musl.Pure
