/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigAtoms
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigDefs
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigRodataLemmas
public import VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame

/-!
# Shared ProofLib V5 Environment & Phase Contracts for Zig/Musl `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEnv`)

Defines the shared Tier-0 (`MidProg`) context, `SymId` / `BlockId` constants, stream & `va_list`
parameter bundles (`SnStreamCfg`, `VaListCfg`), heap-backed argument ownership (`FmtArgMem`,
`fmtArgsMem`, `FmtItemsSyntaxValid`, `FmtItemsValid`), public Pass-1 / Pass-2 `AbiSpec`s
(`zigPrintfCorePass1Spec`, `zigPrintfCorePass2Spec`), external callee linking
(`printfCoreEnvCtx`, `PrintfCoreCallees`, `arm64ExtSound_printfCoreEnvCtx`,
`arm64ProgLinked_printfCore`), persistent `.rodata` bundle (`printfCoreRodataMem`),
`7840+8`-byte local alloca split/reclaim lemmas (`CoreFrameStatic`, `CoreFrameLoop`,
`coreAlloca0_split`, `coreFrame_reclaim`), and phase-boundary state/argument helpers for the
parallel proof of Zig 0.17.1 / musl 1.2.5 `printf_core` (`zigPrintfCoreAtom`, `1,769` insns).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

public section

/-! ## 1. Stack Budget, Interned `SymId`s, Canonical Addresses, & Phase `BlockId`s -/

/-- Exact stack budget for `printf_core`: `frameSize = 7952` + max reachable callee `pad` (`384`). -/
@[expose] def zigPrintfCoreStackNeed : Nat := 8336

/-- Magic unsigned-division-by-10 reciprocal held in `x0` across `printf_core`'s main loop. -/
@[expose] def coreMagic10 : BitVec 64 := 0xcccccccccccccccd#64

/-- Interned `SymId`s matching `zigPrintfCore_hints.{dataRefs,syms,callees}`. -/
@[expose] def symCst16Off30    : SymId := 0
@[expose] def symCst16Off0     : SymId := 1
@[expose] def symCst16Off10    : SymId := 2
@[expose] def symCst16Off20    : SymId := 3
@[expose] def symFwritex       : SymId := 4
@[expose] def symStates        : SymId := 5
@[expose] def symPopArg        : SymId := 6
@[expose] def symPrintfCoreTab : SymId := 7
@[expose] def symLStr          : SymId := 8
@[expose] def symPad           : SymId := 24
@[expose] def symXdigits       : SymId := 26
@[expose] def symNullStr       : SymId := 29
@[expose] def symStrnlen       : SymId := 30
@[expose] def symLStr1         : SymId := 35
/-- Fresh internal `MidProg` symbol ID for `printf_core` itself (disjoint from `0..38`). -/
@[expose] def symPrintfCore    : SymId := 100

/-- Phase-boundary `BlockId`s in `zigPrintfCore_l2` (`394` blocks total). -/
@[expose] def bEntry          : BlockId := 0    -- off=0x0000: prologue
@[expose] def bLoop           : BlockId := 1    -- off=0x00cc: main loop overflow check
@[expose] def bLoopBody       : BlockId := 2    -- off=0x00d8: cnt += l; NUL check
@[expose] def bLitScan        : BlockId := 3    -- off=0x00e8: literal / %% scan entry
@[expose] def bParseEntry     : BlockId := 15   -- off=0x0160: '%' directive parser entry
@[expose] def bPopArg         : BlockId := 89   -- off=0x04f4: pop_arg(ab 0 + 384, st, ap)
@[expose] def bDispatch       : BlockId := 90   -- off=0x0510: f->flags & F_ERR check + flag norm
@[expose] def bSwitch         : BlockId := 93   -- off=0x0554: conversion jump-table switch
@[expose] def bArmInt         : BlockId := 94   -- off=0x056c: %d / %i entry
@[expose] def bArmChar        : BlockId := 127  -- off=0x084c: %c entry
@[expose] def bArmOct         : BlockId := 129  -- off=0x086c: %o entry
@[expose] def bArmPtr         : BlockId := 151  -- off=0x0974: %p entry
@[expose] def bArmHex         : BlockId := 152  -- off=0x0988: %x / %X entry
@[expose] def bArmUint        : BlockId := 160  -- off=0x09dc: %u entry
@[expose] def bArmStr         : BlockId := 162  -- off=0x0a08: %s entry
@[expose] def bEmitPrefixLStr : BlockId := 185  -- off=0x0c30: x14 = lStr; br bEmitEpilogue
@[expose] def bNumEpilogue    : BlockId := 215  -- off=0x0e9c: numeric prec/ZERO_PAD epilogue
@[expose] def bEmitEpilogue   : BlockId := 220  -- off=0x0ef0: shared 6-call pad/fwritex epilogue
@[expose] def bRet            : BlockId := 380  -- off=0x1aec: return w21
@[expose] def bExitCheck      : BlockId := 381  -- off=0x1b18: f != 0 ? ret cnt : pass-1 exit
@[expose] def bExitPass1      : BlockId := 382  -- off=0x1b1c: l10n == 0 ? ret 0 : nl_arg loop
@[expose] def bExitZero       : BlockId := 387  -- off=0x1b64: mov w21, 0; br bRet

/-- Canonical `SymId → BitVec 64` address map for `zigPrintfCoreAtom` under `pl`. -/
@[expose] def printfCoreSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0   => pl.atomAddr zigCst16Off30AtomId       | 1   => pl.atomAddr zigCst16Off0AtomId
  | 2   => pl.atomAddr zigCst16Off10AtomId       | 3   => pl.atomAddr zigCst16Off20AtomId
  | 4   => pl.symAddr "__fwritex"                | 5   => pl.atomAddr zigStatesAtomId
  | 6   => pl.atomAddr zigPopArgAtomId           | 7   => pl.atomAddr zigPrintfCoreTabAtomId
  | 8   => pl.atomAddr zigLStrAtomId             | 9   => pl.symAddr "__signbitl"
  | 10  => pl.atomAddr zigFloatPrefixStrAtomId   | 11  => pl.atomAddr zigFloatPrefixStrAtomId + 1#64
  | 12  => pl.atomAddr zigFloatPrefixStrAtomId + 3#64 | 13 => pl.symAddr "__fpclassifyl"
  | 14  => pl.symAddr "frexpl"                   | 15  => pl.symAddr "__floatsitf"
  | 16  => pl.symAddr "__multf3"                 | 17  => pl.symAddr "__eqtf2"
  | 18  => pl.symAddr "__extenddftf2"            | 19  => pl.symAddr "__netf2"
  | 20  => pl.atomAddr zigInfUpperStrAtomId      | 21  => pl.atomAddr zigNanUpperStrAtomId
  | 22  => pl.atomAddr zigInfLowerStrAtomId      | 23  => pl.atomAddr zigNanLowerStrAtomId
  | 24  => pl.atomAddr zigPadAtomId              | 25  => pl.symAddr "wctomb"
  | 26  => pl.atomAddr zigXdigitsAtomId          | 27  => pl.symAddr "___errno_location"
  | 28  => pl.symAddr "strerror"                 | 29  => pl.atomAddr zigNullStrAtomId
  | 30  => pl.symAddr "strnlen"                  | 31  => pl.symAddr "__fixunstfsi"
  | 32  => pl.symAddr "__floatunsitf"            | 33  => pl.symAddr "__subtf3"
  | 34  => pl.symAddr "__addtf3"                 | 35  => pl.atomAddr zigLStrAtomId + 1#64
  | 36  => pl.symAddr "__fixtfsi"                | 37  => pl.symAddr "__divtf3"
  | 38  => pl.atomAddr zigDotStrAtomId           | 100 => pl.atomAddr zigPrintfCoreAtomId
  | _   => 0#64

/-- Per-symbol stack requirements for `printf_core` and its 4 reachable callees. -/
@[expose] def printfCoreStackOf : SymId → Nat
  | 4 => zigFwritexStackNeed | 6 => zigPopArgStackNeed | 24 => zigPadStackNeed
  | 30 => 16 | 100 => zigPrintfCoreStackNeed | _ => 0

/-- Exact `abPred` produced by `zigPrintfCore_lowerSoundWith`. -/
@[expose] def printfCoreAbPred : (AllocaId → BitVec 64) → Prop :=
  FrameChunksAbLayout zigPrintfCore_hints.frameSize zigPrintfCore_hints.chunks

/-- Single-function `MidProg` containing `zigPrintfCore_l2` at `symPrintfCore`. -/
@[expose] def printfCoreProg : MidProg :=
  MidProg.add MidProg.empty symPrintfCore
    { fn := zigPrintfCore_l2, cc := 0, abPred := printfCoreAbPred }

/-! ## 2. Stream / `va_list` Bundles, `FmtArgMem`, Validity, & Public `AbiSpec`s -/

/-- Fixed `FILE` / `sn_write` / `cookie` stream parameters across one `printf_core` invocation. -/
structure SnStreamCfg where
  fAddr       : BitVec 64
  snWriteAddr : BitVec 64
  cookieAddr  : BitVec 64
  outBuf      : BitVec 64
  dummyAddr   : BitVec 64
  fBuf        : BitVec 64
  fBufSize    : Nat
  bufCap      : Nat
  tail        : Option (List (BitVec 8))

@[expose] def SnStreamCfg.fileOwn (sc : SnStreamCfg) (towriteDone : Bool)
    (acc : List (BitVec 8)) : SepProp :=
  SnFileOwn sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
    sc.fBufSize sc.bufCap sc.tail towriteDone acc

/-- Fixed AAPCS64 `va_list` backing parameters across one `printf_core` invocation. -/
structure VaListCfg where
  apAddr     : BitVec 64
  dq         : Dfrac
  grTop      : BitVec 64
  stackBase  : BitVec 64
  gprSlots   : List (BitVec 64)
  stackSlots : List (BitVec 64)

@[expose] def VaListCfg.allSlots (vc : VaListCfg) : List (BitVec 64) :=
  vc.gprSlots ++ vc.stackSlots

@[expose] def VaListCfg.own (vc : VaListCfg) (idx : Nat) : SepProp :=
  VaListOwn vc.apAddr vc.dq vc.grTop vc.stackBase vc.gprSlots vc.stackSlots idx

/-- Heap memory descriptor backing a single `FmtArg` in `va_list`, preserving exact caller pointer,
    fraction `dq`, and backing suffix `tail` across `printf_core`. -/
inductive FmtArgMem
  | int (v : BitVec 64)
  | str (ptr : BitVec 64) (dq : Dfrac) (bs tail : List (BitVec 8))
  | nullStr
  | f64 (v : BitVec 64)
  | f128 (v : BitVec 128)

@[expose] def FmtArgMem.toArg : FmtArgMem → FmtArg
  | .int v => .int v | .str _ _ bs _ => .str bs | .nullStr => .nullStr
  | .f64 v => .f64 v | .f128 v => .f128 v

@[expose] def FmtArgMem.rawVal : FmtArgMem → BitVec 64
  | .int v => v | .str ptr _ _ _ => ptr | .nullStr => 0#64
  | .f64 _ | .f128 _ => 0#64

@[expose] def FmtArgMem.mem : FmtArgMem → SepProp
  | .int _ => emp | .str ptr dq bs tail => ptsTo ptr dq (bs ++ tail) | .nullStr => emp
  | .f64 _ | .f128 _ => emp

/-- Heap ownership for a list of `FmtArgMem` values (preserved unchanged across `printf_core`). -/
@[expose] def fmtArgsMem : List FmtArgMem → SepProp
  | [] => emp | m :: ms => m.mem ∗ fmtArgsMem ms

/-- Pure syntactic well-formedness of one `FmtSpec` for musl `printf_core` (non-positional). -/
@[expose] def FmtSpecSyntaxValid (s : FmtSpec) : Prop :=
  match s.conv with
  | .percent => True
  | .e | .E | .f | .F | .g | .G =>
    (s.length = .none ∨ s.length = .l ∨ s.length = .L) ∧
    (match s.width with | .fixed w => w < 2 ^ 31 | _ => True) ∧
    (match s.prec with | .fixed p => p < 2 ^ 31 | _ => True)
  | _ =>
    ((s.conv = .c ∨ s.conv = .s ∨ s.conv = .p ∨ s.length = .L) → s.length = .none) ∧
    (match s.width with | .fixed w => w < 2 ^ 31 | _ => True) ∧
    (match s.prec with | .fixed p => p < 2 ^ 31 | _ => True)

@[expose] def FmtItemSyntaxValid : FmtItem → Prop
  | .lit bs => 0#8 ∉ bs ∧ 0x25#8 ∉ bs | .spec s => FmtSpecSyntaxValid s

@[expose] def FmtItemsSyntaxValid (items : List FmtItem) : Prop :=
  ∀ it ∈ items, FmtItemSyntaxValid it

/-- Validity of the conversion value argument `valMem` for `(conv, precOpt)` (int/str/char/ptr). -/
@[expose] def FmtConvValValid (conv : FmtConv) (precOpt : Option Nat) (valMem : FmtArgMem) : Prop :=
  match conv, valMem with
  | .s, .nullStr => True
  | .s, .str ptr _ bs tail =>
    ptr ≠ 0#64 ∧ 0#8 ∉ bs ∧ ptr.toNat + (bs ++ tail).length ≤ 2 ^ 64 ∧
    ((bs.length < 2 ^ 31 ∧ ∃ rest, tail = 0#8 :: rest) ∨
     (∃ p, precOpt = some p ∧ p ≤ bs.length ∧ p < 2 ^ 31))
  | .s, .int _ => False
  | .p, .nullStr => True
  | .e, _ | .E, _ | .f, _ | .F, _ | .g, _ | .G, _ => False
  | _, .int _ => True
  | _, _ => False

theorem fmtConvValValid_noFloat {conv : FmtConv} {precOpt : Option Nat} {valMem : FmtArgMem}
    (h : FmtConvValValid conv precOpt valMem) : conv.isDecFloat = false := by
  cases conv <;> first | rfl | (simp [FmtConvValValid] at h)

/-- Validity of the precision + value tail of `mems` consumed by `s`. -/
@[expose] def FmtSpecPrecMemValid (s : FmtSpec) (mems : List FmtArgMem) : Prop :=
  match s.prec, mems with
  | .star, .int pv :: valMem :: _ =>
    let precOpt := if (pv.truncate 32).msb then none else some (pv.truncate 32).toNat
    FmtConvValValid s.conv precOpt valMem
  | .star, _ => False
  | .none, valMem :: _ => FmtConvValValid s.conv none valMem
  | .fixed p, valMem :: _ => FmtConvValValid s.conv (some p) valMem
  | _, [] => False

/-- Heap/value typing of the `s.argCount` leading entries of `mems` consumed by `s`. -/
@[expose] def FmtSpecMemValid (s : FmtSpec) (mems : List FmtArgMem) : Prop :=
  match s.conv with
  | .percent => True
  | _ =>
    match s.width, mems with
    | .star, .int wv :: mems1 => wv.truncate 32 ≠ 0x80000000#32 ∧ FmtSpecPrecMemValid s mems1
    | .star, _ => False
    | _, mems1 => FmtSpecPrecMemValid s mems1

@[expose] def FmtItemsMemValid : List FmtItem → List FmtArgMem → Prop
  | [], _ => True
  | .lit _ :: rest, mems => FmtItemsMemValid rest mems
  | .spec s :: rest, mems => FmtSpecMemValid s mems ∧ FmtItemsMemValid rest (mems.drop s.argCount)

/-- Raw `va_list` slot alignment: `vc.allSlots` starting at `idx` matches `mems.map FmtArgMem.rawVal`. -/
@[expose] def VaSlotsMatch (vc : VaListCfg) (idx : Nat) (mems : List FmtArgMem) : Prop :=
  ∃ hLen : idx + mems.length ≤ vc.allSlots.length,
    ∀ (k : Nat) (hk : k < mems.length),
      vc.allSlots[idx + k]'(by omega) = (mems[k]'hk).rawVal

/-- Complete Pass-2 validity of `(items, mems)` with no `INT_MAX` output-length overflow. -/
@[expose] def FmtItemsValid (items : List FmtItem) (mems : List FmtArgMem) : Prop :=
  FmtItemsSyntaxValid items ∧
  FmtItemsMemValid items mems ∧
  mems.length = fmtItemsArgCount items ∧
  (fmtItemsBytes items (mems.map FmtArgMem.toArg)).length < 2 ^ 31

/-- Value typing for one conversion directive including decimal floating-point (`%e`/`%E`/`%f`/
    `%F`/`%g`/`%G` with `double` for `none`/`l` and `long double` for `L`, precision `≤ 1000`). -/
@[expose] def FmtConvFpValValid (len : FmtLength) (conv : FmtConv) (precOpt : Option Nat)
    (valMem : FmtArgMem) : Prop :=
  if conv.isDecFloat then
    precOpt.getD 0 ≤ 1000 ∧
    match len, valMem with
    | .none, .f64 _ | .l, .f64 _ => True
    | .L, .f128 _ => True
    | _, _ => False
  else
    FmtConvValValid conv precOpt valMem

/-- Validity of the precision + value tail of `mems` consumed by `s` (int + float). -/
@[expose] def FmtSpecFpPrecMemValid (s : FmtSpec) (mems : List FmtArgMem) : Prop :=
  match s.prec, mems with
  | .star, .int pv :: valMem :: _ =>
    let precOpt := if (pv.truncate 32).msb then none else some (pv.truncate 32).toNat
    FmtConvFpValValid s.length s.conv precOpt valMem
  | .star, _ => False
  | .none, valMem :: _ => FmtConvFpValValid s.length s.conv none valMem
  | .fixed p, valMem :: _ => FmtConvFpValValid s.length s.conv (some p) valMem
  | _, [] => False

/-- Heap/value typing of the `s.argCount` leading entries of `mems` consumed by `s` (int + float). -/
@[expose] def FmtSpecFpMemValid (s : FmtSpec) (mems : List FmtArgMem) : Prop :=
  match s.conv with
  | .percent => True
  | _ =>
    match s.width, mems with
    | .star, .int wv :: mems1 =>
      wv.truncate 32 ≠ 0x80000000#32 ∧ FmtSpecFpPrecMemValid s mems1
    | .star, _ => False
    | _, mems1 => FmtSpecFpPrecMemValid s mems1

@[expose] def FmtItemsFpMemValid : List FmtItem → List FmtArgMem → Prop
  | [], _ => True
  | .lit _ :: rest, mems => FmtItemsFpMemValid rest mems
  | .spec s :: rest, mems =>
    FmtSpecFpMemValid s mems ∧ FmtItemsFpMemValid rest (mems.drop s.argCount)

/-- Complete Pass-2 validity of `(items, mems)` allowing decimal floating-point directives
    alongside all integer, string, pointer, and character directives. -/
@[expose] def FmtItemsFpValid (items : List FmtItem) (mems : List FmtArgMem) : Prop :=
  FmtItemsSyntaxValid items ∧
  FmtItemsFpMemValid items mems ∧
  mems.length = fmtItemsArgCount items ∧
  (fmtItemsBytes items (mems.map FmtArgMem.toArg)).length < 2 ^ 31

theorem fmtConvFpValValid_of_int {len : FmtLength} {conv : FmtConv} {precOpt : Option Nat}
    {valMem : FmtArgMem} (h : FmtConvValValid conv precOpt valMem) :
    FmtConvFpValValid len conv precOpt valMem := by
  unfold FmtConvFpValValid; rw [fmtConvValValid_noFloat h]; exact h

theorem fmtItemsFpMemValid_of_int : ∀ {items : List FmtItem} {mems : List FmtArgMem},
    FmtItemsMemValid items mems → FmtItemsFpMemValid items mems
  | [], _, _ => trivial
  | .lit _ :: rest, _, h => fmtItemsFpMemValid_of_int (items := rest) h
  | .spec s :: rest, mems, ⟨hSpec, hRest⟩ => by
    refine ⟨?_, fmtItemsFpMemValid_of_int hRest⟩
    unfold FmtSpecMemValid at hSpec; unfold FmtSpecFpMemValid
    cases hc : s.conv with
    | percent => trivial
    | _ =>
      rw [hc] at hSpec
      have hPrec : ∀ ms, FmtSpecPrecMemValid s ms → FmtSpecFpPrecMemValid s ms := by
        intro ms hp
        unfold FmtSpecPrecMemValid at hp; unfold FmtSpecFpPrecMemValid
        cases hsp : s.prec with
        | star =>
          rw [hsp] at hp
          cases ms with
          | nil => exact hp
          | cons m0 ms' =>
            cases m0 with
            | int _ => cases ms' with | nil => exact hp | cons _ _ => exact fmtConvFpValValid_of_int hp
            | _ => exact hp
        | none =>
          rw [hsp] at hp
          cases ms with | nil => exact hp | cons _ _ => exact fmtConvFpValValid_of_int hp
        | fixed _ =>
          rw [hsp] at hp
          cases ms with | nil => exact hp | cons _ _ => exact fmtConvFpValValid_of_int hp
      cases hw : s.width with
      | star =>
        rw [hw] at hSpec
        cases mems with
        | nil => exact hSpec
        | cons m0 ms' =>
          cases m0 with
          | int _ => exact ⟨hSpec.1, hPrec ms' hSpec.2⟩
          | _ => exact hSpec
      | none | fixed _ =>
        rw [hw] at hSpec; exact hPrec mems hSpec

theorem fmtItemsFpValid_of_fmtItemsValid {items : List FmtItem} {mems : List FmtArgMem}
    (h : FmtItemsValid items mems) : FmtItemsFpValid items mems :=
  ⟨h.1, fmtItemsFpMemValid_of_int h.2.1, h.2.2.1, h.2.2.2⟩

/-- AAPCS64 Pass-1 (`f = 0`) dry-run contract for `printf_core(NULL, fmt, ap, nl_arg, nl_type)`. -/
@[expose] def zigPrintfCorePass1Spec (fmtAddr apAddr nlArgAddr nlTypeAddr : BitVec 64)
    (fmtDq : Dfrac) (items : List FmtItem) : AbiSpec where
  stackNeed := zigPrintfCoreStackNeed
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧ rb.x1 = fmtAddr ∧ rb.x2 = apAddr ∧ rb.x3 = nlArgAddr ∧ rb.x4 = nlTypeAddr ∧
      FmtItemsSyntaxValid items ∧
      fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
      (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items)
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items)

/-- AAPCS64 Pass-2 (`f ≠ 0`) formatting contract for `printf_core(f, fmt, ap, nl_arg, nl_type)`. -/
@[expose] def zigPrintfCorePass2Spec (sc : SnStreamCfg) (vc : VaListCfg)
    (fmtAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) : AbiSpec where
  stackNeed := zigPrintfCoreStackNeed
  pre := fun rb =>
    let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
    ⌜rb.x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ rb.x1 = fmtAddr ∧ rb.x2 = vc.apAddr ∧
      rb.x3 = nlArgAddr ∧ rb.x4 = nlTypeAddr ∧
      FmtItemsValid items mems ∧ VaSlotsMatch vc idx0 mems ∧
      fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧ out.length < 2 ^ 31⌝ ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true acc ∗
    vc.own idx0 ∗ fmtArgsMem mems
  post := fun _ rb' =>
    let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true (acc ++ out) ∗
    vc.own (idx0 + fmtItemsArgCount items) ∗ fmtArgsMem mems

/-! ## 3. V5 Callee Contracts (`core*V4Spec`), `printfCoreEnvCtx`, & `CoreWpBlk` -/

/-- Contract for `strnlen(ptr, maxlen)` (definitionally equal to `VerifiedLibraries.Musl.strnlenSpec`). -/
@[expose] def zigStrnlenSpec (ptr maxlen : BitVec 64) (dq : Dfrac)
    (xs rest : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = maxlen ∧ 0#8 ∉ xs ∧
      ptr.toNat + (xs ++ rest).length ≤ 2 ^ 64 ∧
      (maxlen.toNat = xs.length ∨ (xs.length < maxlen.toNat ∧ ∃ tail, rest = 0#8 :: tail))⌝ ∗
    ptsTo ptr dq (xs ++ rest)
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 xs.length⌝ ∗ ptsTo ptr dq (xs ++ rest)

/-- V4/V5 callee contract for `__fwritex(src, len, f)` (`sym=4, cc=1`). -/
@[expose] def coreFwritexV4Spec (sc : SnStreamCfg)
    (p : BitVec 64 × Dfrac × Bool × List (BitVec 8) × List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := 1
  pre
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
      let (srcAddr, dq, td, acc, srcBytes) := p
      ⌜x0 = srcAddr ∧ x1 = BitVec.ofNat 64 srcBytes.length ∧ x2 = sc.fAddr ∧
        srcBytes.length < 2 ^ 64 ∧ srcAddr.toNat + srcBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo srcAddr dq srcBytes ∗ sc.fileOwn td acc
    | _ => ⌜False⌝
  post
    | [.int .w64 _, .int .w64 _, .int .w64 _], [.int .w64 r0] =>
      let (srcAddr, dq, _, acc, srcBytes) := p
      ⌜r0 = BitVec.ofNat 64 srcBytes.length⌝ ∗
      ptsTo srcAddr dq srcBytes ∗ sc.fileOwn true (acc ++ srcBytes)
    | _, _ => ⌜False⌝

/-- Parameter bundle for one `pop_arg(argAddr, st, ap)` call (`sym=6, cc=2`). -/
structure PopArgCallParam (vc : VaListCfg) where
  argAddr : BitVec 64
  idx     : Nat
  st      : BitVec 32
  hIdx    : idx < vc.allSlots.length

/-- V4/V5 callee contract for `pop_arg(arg, st, ap)` (`sym=6, cc=2`). -/
@[expose] def corePopArgV4Spec (vc : VaListCfg) (p : PopArgCallParam vc) :
    V4CallSpec SepProp where
  cc := 2
  pre
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
      ⌜x0 = p.argAddr ∧ x1.truncate 32 = p.st ∧ x2 = vc.apAddr ∧
        9 ≤ p.st.toNat ∧ p.st.toNat ≤ 24⌝ ∗
      ptsToUninit p.argAddr 8 ∗ vc.own p.idx
    | _ => ⌜False⌝
  post
    | [.int .w64 _, .int .w64 _, .int .w64 _], [] =>
      ptsToU64 p.argAddr .full (popArgNarrow p.st (vc.allSlots[p.idx]'p.hIdx)) ∗
      vc.own (p.idx + 1)
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `pad(f, c, w, l, fl)` (`sym=24, cc=9`). -/
@[expose] def corePadV4Spec (sc : SnStreamCfg)
    (p : Bool × List (BitVec 8) × BitVec 8 × BitVec 32 × BitVec 32 × BitVec 32) :
    V4CallSpec SepProp where
  cc := 9
  pre
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4] =>
      let (td, acc, c, w, l, fl) := p
      ⌜x0 = sc.fAddr ∧ x1.truncate 8 = c ∧ x2.truncate 32 = w ∧
        x3.truncate 32 = l ∧ x4.truncate 32 = fl ∧
        w.toNat < 2 ^ 31 ∧ l.toNat < 2 ^ 31⌝ ∗ sc.fileOwn td acc
    | _ => ⌜False⌝
  post
    | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _], [] =>
      let (td, acc, c, w, l, fl) := p
      let n := zigPadLen w l fl
      sc.fileOwn (td || decide (0 < n)) (acc ++ List.replicate n c)
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `strnlen(ptr, maxlen)` (`sym=30, cc=10`). -/
@[expose] def coreStrnlenV4Spec
    (p : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8) × List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := 10
  pre
    | [.int .w64 x0, .int .w64 x1] =>
      let (ptr, maxlen, dq, xs, rest) := p
      ⌜x0 = ptr ∧ x1 = maxlen ∧ 0#8 ∉ xs ∧
        ptr.toNat + (xs ++ rest).length ≤ 2 ^ 64 ∧
        (maxlen.toNat = xs.length ∨ (xs.length < maxlen.toNat ∧ ∃ tail, rest = 0#8 :: tail))⌝ ∗
      ptsTo ptr dq (xs ++ rest)
    | _ => ⌜False⌝
  post
    | [.int .w64 _, .int .w64 _], [.int .w64 r0] =>
      let (ptr, _, dq, xs, rest) := p
      ⌜r0 = BitVec.ofNat 64 xs.length⌝ ∗ ptsTo ptr dq (xs ++ rest)
    | _, _ => ⌜False⌝

/-- Shared V5 `Arm64EnvCtx` for Pass 2 of `printf_core` wiring its 4 reachable callees. -/
@[expose] def printfCoreEnvCtx (symAddr : SymId → BitVec 64)
    (sc : SnStreamCfg) (vc : VaListCfg) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty symAddr zigPrintfCore_ccTable)
    |>.withCallFam symFwritex 1 (coreFwritexV4Spec sc))
    |>.withCallFam symPopArg 2 (corePopArgV4Spec vc))
    |>.withCallFam symPad 9 (corePadV4Spec sc))
    |>.withCallFam symStrnlen 10 coreStrnlenV4Spec

/-- Minimal V5 `Arm64EnvCtx` for Pass 1 (`f = 0`) of `printf_core` (zero external calls). -/
@[expose] def printfCorePass1EnvCtx (symAddr : SymId → BitVec 64) : Arm64EnvCtx :=
  Arm64EnvCtx.empty symAddr zigPrintfCore_ccTable

theorem printfCoreEnvCtx_calls_strnlen (symAddr : SymId → BitVec 64) (sc : SnStreamCfg)
    (vc : VaListCfg) (ptr maxlen : BitVec 64) (dq : Dfrac) (xs rest : List (BitVec 8)) :
    (printfCoreEnvCtx symAddr sc vc).calls symStrnlen 10
      (coreStrnlenV4Spec (ptr, maxlen, dq, xs, rest)) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ (ptr, maxlen, dq, xs, rest)

theorem printfCoreEnvCtx_calls_pad (symAddr : SymId → BitVec 64) (sc : SnStreamCfg)
    (vc : VaListCfg) (td : Bool) (acc : List (BitVec 8)) (c : BitVec 8) (w l fl : BitVec 32) :
    (printfCoreEnvCtx symAddr sc vc).calls symPad 9
      (corePadV4Spec sc (td, acc, c, w, l, fl)) :=
  Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ _ _ _ (td, acc, c, w, l, fl))

theorem printfCoreEnvCtx_calls_popArg (symAddr : SymId → BitVec 64) (sc : SnStreamCfg)
    (vc : VaListCfg) (p : PopArgCallParam vc) :
    (printfCoreEnvCtx symAddr sc vc).calls symPopArg 2 (corePopArgV4Spec vc p) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ _ _ _ p))

theorem printfCoreEnvCtx_calls_fwritex (symAddr : SymId → BitVec 64) (sc : SnStreamCfg)
    (vc : VaListCfg) (srcAddr : BitVec 64) (dq : Dfrac) (td : Bool)
    (acc srcBytes : List (BitVec 8)) :
    (printfCoreEnvCtx symAddr sc vc).calls symFwritex 1
      (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ _ _ _ (srcAddr, dq, td, acc, srcBytes))))

/-- Reducible `wpBlockTerm` shorthand for any Pass-2 block of `zigPrintfCore_l2` under `progArch`. -/
abbrev CoreWpBlk (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (sc : SnStreamCfg) (vc : VaListCfg) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased printfCoreProg
      (printfCoreEnvCtx symAddr sc vc) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (printfCoreEnvCtx symAddr sc vc) { tlsBase := 0#64 }
    zigPrintfCore_l2 ab post post (fun o _ => onExit o) blk args

/-- Reducible `wpBlockTerm` shorthand for any Pass-1 (`f = 0`, zero-callee) block of `zigPrintfCore_l2`. -/
abbrev CorePass1WpBlk (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased printfCoreProg
      (printfCorePass1EnvCtx symAddr) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (printfCorePass1EnvCtx symAddr) { tlsBase := 0#64 }
    zigPrintfCore_l2 ab post post (fun o _ => onExit o) blk args

/-- Bundled `AbiCallOk` proofs for the 4 reachable callees of `printf_core` at `symAddr`. -/
structure PrintfCoreCallees (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaListCfg) where
  hFwritex : ∀ srcAddr dq td acc srcBytes,
    AbiCallOk onExit (symAddr symFwritex) ctx
      (zigFwritexSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
        srcAddr sc.fBufSize sc.bufCap sc.tail dq td acc srcBytes) .sysv
  hPopArg : ∀ (p : PopArgCallParam vc),
    AbiCallOk onExit (symAddr symPopArg) ctx
      (zigPopArgSpec p.argAddr vc.apAddr vc.grTop vc.stackBase vc.dq
        vc.gprSlots vc.stackSlots p.idx p.st p.hIdx) .sysv
  hPad : ∀ td acc c w l fl,
    AbiCallOk onExit (symAddr symPad) ctx
      (zigPadSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
        sc.fBufSize sc.bufCap sc.tail td acc c w l fl) .sysv
  hStrnlen : ∀ ptr maxlen dq xs rest,
    AbiCallOk onExit (symAddr symStrnlen) ctx
      (zigStrnlenSpec ptr maxlen dq xs rest) .sysv

private theorem extAddFam {α : Type _} {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId}
    {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {abiSpec : α → AbiSpec} {v4Spec : α → V4CallSpec SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) .sysv = some sig)
    (hStack : ∀ x, (abiSpec x).stackNeed ≤ stackOf sym)
    (hOk : ∀ x, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec x) .sysv)
    (hPre : ∀ x (rb : MachineRegs), (v4Spec x).pre (readCallConvArgs cc rb) ⊢ (abiSpec x).pre rb)
    (hPost : ∀ x (rb rb' : MachineRegs),
      (abiSpec x).post rb rb' ⊢ (v4Spec x).post (readCallConvArgs cc rb) (readCallConvRets cc rb')) :
    Arm64ExtSound onExit ctx (ext.withCallFam sym ccId v4Spec) stackOf .sysv :=
  arm64ExtSound_withCallFam hPrev hCc hSig (fun x =>
    fnSpecAt_of_abiCallOk_v4 hSig (hStack x) (hPre x) (hPost x) (hOk x))

/-- External-call soundness for `printfCoreEnvCtx` from `PrintfCoreCallees`. -/
theorem arm64ExtSound_printfCoreEnvCtx {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    (C : PrintfCoreCallees onExit ctx symAddr sc vc) :
    Arm64ExtSound onExit ctx (printfCoreEnvCtx symAddr sc vc) printfCoreStackOf .sysv := by
  unfold printfCoreEnvCtx
  refine extAddFam ?_ rfl rfl (fun _ => Nat.le_refl _)
    (fun p => C.hStrnlen p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine extAddFam ?_ rfl rfl (fun _ => Nat.le_refl _)
    (fun p => C.hPad p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine extAddFam ?_ rfl rfl (fun _ => Nat.le_refl _) (fun p => C.hPopArg p)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine extAddFam ?_ rfl rfl (fun _ => Nat.le_refl _)
    (fun p => C.hFwritex p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact arm64ExtSound_empty symAddr zigPrintfCore_ccTable _

private theorem printfCore_jumpTable_bytes :
    ∀ d ∈ zigPrintfCore_hints.jumpTablesExt,
      d.tblSym = symPrintfCoreTab ∧ d.tblAddend = 0 ∧
      List.flatMap AsmCore.leBytes16 d.entries = zigPrintfCoreTabAtom.bytes := by
  decide +kernel

private def expectedSymTarget : SymId → TargetRef × Int
  | 0   => (.atom zigCst16Off30AtomId 0, 0)         | 1   => (.atom zigCst16Off0AtomId 0, 0)
  | 2   => (.atom zigCst16Off10AtomId 0, 0)         | 3   => (.atom zigCst16Off20AtomId 0, 0)
  | 4   => (.sym "__fwritex" false, 0)              | 5   => (.atom zigStatesAtomId 0, 0)
  | 6   => (.atom zigPopArgAtomId 0, 0)             | 7   => (.atom zigPrintfCoreTabAtomId 0, 0)
  | 8   => (.atom zigLStrAtomId 0, 0)               | 9   => (.sym "__signbitl" false, 0)
  | 10  => (.atom zigFloatPrefixStrAtomId 0, 0)     | 11  => (.atom zigFloatPrefixStrAtomId 0, 1)
  | 12  => (.atom zigFloatPrefixStrAtomId 0, 3)     | 13  => (.sym "__fpclassifyl" false, 0)
  | 14  => (.sym "frexpl" false, 0)                 | 15  => (.sym "__floatsitf" false, 0)
  | 16  => (.sym "__multf3" false, 0)               | 17  => (.sym "__eqtf2" false, 0)
  | 18  => (.sym "__extenddftf2" false, 0)          | 19  => (.sym "__netf2" false, 0)
  | 20  => (.atom zigInfUpperStrAtomId 0, 0)        | 21  => (.atom zigNanUpperStrAtomId 0, 0)
  | 22  => (.atom zigInfLowerStrAtomId 0, 0)        | 23  => (.atom zigNanLowerStrAtomId 0, 0)
  | 24  => (.atom zigPadAtomId 0, 0)                | 25  => (.sym "wctomb" false, 0)
  | 26  => (.atom zigXdigitsAtomId 0, 0)            | 27  => (.sym "___errno_location" false, 0)
  | 28  => (.sym "strerror" false, 0)               | 29  => (.atom zigNullStrAtomId 0, 0)
  | 30  => (.sym "strnlen" false, 0)                | 31  => (.sym "__fixunstfsi" false, 0)
  | 32  => (.sym "__floatunsitf" false, 0)          | 33  => (.sym "__subtf3" false, 0)
  | 34  => (.sym "__addtf3" false, 0)               | 35  => (.atom zigLStrAtomId 0, 1)
  | 36  => (.sym "__fixtfsi" false, 0)              | 37  => (.sym "__divtf3" false, 0)
  | 38  => (.atom zigDotStrAtomId 0, 0)             | _   => (.sym "" false, 0)

private theorem resolveTarget_expectedSymTarget (pl : LinkPlacement) (s : Nat) (hs : s ≤ 38) :
    pl.resolveTarget (expectedSymTarget s).1 (expectedSymTarget s).2 = printfCoreSymAddr pl s := by
  match s, hs with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _
  | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ | 35, _ | 36, _
  | 37, _ | 38, _ =>
    simp [expectedSymTarget, printfCoreSymAddr, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase]
  | n + 39, h => omega

private theorem printfCore_callees_check :
    ∀ d ∈ zigPrintfCore_hints.callees,
      d.sym ≤ 38 ∧ d.flavor = .sysv ∧ printfCoreStackOf d.sym ≤ 384 ∧
      (d.target, d.addend) = expectedSymTarget d.sym ∧
      (match d.target with | .sym _ true => false | _ => true) = true := by
  decide

private theorem printfCore_syms_check :
    ∀ d ∈ zigPrintfCore_hints.syms,
      d.sym ≤ 38 ∧ (d.target, d.addend) = expectedSymTarget d.sym := by
  decide

private theorem printfCore_dataRefs_check :
    ∀ d ∈ zigPrintfCore_hints.dataRefs,
      d.sym ≤ 38 ∧ d.symAddend = 0 ∧ (d.target, d.addend) = expectedSymTarget d.sym := by
  decide

private theorem isUndefWeak_false_of_notWeak (pl : LinkPlacement) {t : TargetRef}
    (h : (match t with | .sym _ true => false | _ => true) = true) :
    pl.isUndefWeakTarget t = false := by
  cases t with
  | sym _ isW => cases isW <;> simp_all [LinkPlacement.isUndefWeakTarget]
  | _ => rfl

private theorem printfCore_lower_of_ext {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx}
    (hExt : Arm64ExtSound onExit ctx ext printfCoreStackOf .sysv)
    (hExtSym : ext.symAddr = printfCoreSymAddr pl)
    (hExtCc : ext.callConvs = zigPrintfCore_ccTable)
    (hCode : ctx ⊢ CodeAtomLoaded zigPrintfCoreAtom pl)
    (hTab : ctx ⊢ RODataAtomLoaded zigPrintfCoreTabAtom pl)
    (hVen : ∀ off, pl.veneerAt zigPrintfCoreAtom.id off = none) :
    Arm64ProgLinked onExit ctx printfCoreProg ext printfCoreStackOf .sysv := by
  refine (arm64ProgLinked_empty hExt).add (sym := symPrintfCore) (by rw [hExtCc]; rfl) ?_
  intro envCtx hSym _ _ hEnvCalls
  have hVen' : ctx ⊢ AtomVeneersLoaded zigPrintfCoreAtom pl :=
    Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers hVen)
  have hSymPl : envCtx.symAddr = printfCoreSymAddr pl := hSym.trans hExtSym
  have hEntry : ext.symAddr symPrintfCore = pl.atomAddr zigPrintfCoreAtom.id := by
    rw [hExtSym]; rfl
  rw [hEntry]
  refine zigPrintfCore_lowerSoundWith onExit pl ctx envCtx 384
    (fun d => printfCoreStackOf d.sym) hCode hVen'
    (fun d hd => (printfCore_callees_check d hd).2.2.1)
    (fun desc calleeCc sig spec hDesc hLookup hSig hCall => by
      obtain ⟨hLe, hFl, _, hTgt, hNW⟩ := printfCore_callees_check desc hDesc
      rw [hFl] at hSig
      have hFn := hEnvCalls desc.sym desc.ccId calleeCc sig spec (by rw [hExtCc]; exact hLookup) hSig hCall
      have hT1 : desc.target = (expectedSymTarget desc.sym).1 := congrArg Prod.fst hTgt
      have hT2 : desc.addend = (expectedSymTarget desc.sym).2 := congrArg Prod.snd hTgt
      rw [hT1, hT2, resolveTarget_expectedSymTarget pl desc.sym hLe, ← hExtSym]
      exact ⟨isUndefWeak_false_of_notWeak pl (hT1 ▸ hNW), hFn⟩)
    (fun desc hDesc => by
      obtain ⟨hLe, hTgt⟩ := printfCore_syms_check desc hDesc
      have hT1 : desc.target = (expectedSymTarget desc.sym).1 := congrArg Prod.fst hTgt
      have hT2 : desc.addend = (expectedSymTarget desc.sym).2 := congrArg Prod.snd hTgt
      rw [hSymPl, hT1, hT2, resolveTarget_expectedSymTarget pl desc.sym hLe])
    (fun desc hDesc => by
      obtain ⟨hLe, hAdd0, hTgt⟩ := printfCore_dataRefs_check desc hDesc
      have hT1 : desc.target = (expectedSymTarget desc.sym).1 := congrArg Prod.fst hTgt
      have hT2 : desc.addend = (expectedSymTarget desc.sym).2 := congrArg Prod.snd hTgt
      rw [hSymPl, hAdd0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        hT1, hT2, resolveTarget_expectedSymTarget pl desc.sym hLe])
    (fun d hd => by
      obtain ⟨hS, hA, hB⟩ := printfCore_jumpTable_bytes d hd
      rw [hSymPl, hS, hA, hB]
      have hZero : BitVec.ofInt 64 0 = 0#64 := rfl
      rw [hZero, BitVec.add_zero]
      have hFull := RODataAtomLoaded.to_ptsTo_slice (atom := zigPrintfCoreTabAtom) (pl := pl)
        (off := 0) (len := zigPrintfCoreTabAtom.size) rfl rfl (by decide)
      simp only [BitVec.add_zero, List.drop_zero,
        show zigPrintfCoreTabAtom.size = zigPrintfCoreTabAtom.bytes.length from rfl,
        List.take_length] at hFull
      exact Entails.trans hTab hFull)

/-- Link `printfCoreProg` against `printfCoreEnvCtx` for Pass 2. -/
theorem arm64ProgLinked_printfCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sc : SnStreamCfg} {vc : VaListCfg}
    (hCode : ctx ⊢ CodeAtomLoaded zigPrintfCoreAtom pl)
    (hTab : ctx ⊢ RODataAtomLoaded zigPrintfCoreTabAtom pl)
    (hVen : ∀ off, pl.veneerAt zigPrintfCoreAtom.id off = none)
    (C : PrintfCoreCallees onExit ctx (printfCoreSymAddr pl) sc vc) :
    Arm64ProgLinked onExit ctx printfCoreProg
      (printfCoreEnvCtx (printfCoreSymAddr pl) sc vc) printfCoreStackOf .sysv :=
  printfCore_lower_of_ext (arm64ExtSound_printfCoreEnvCtx C) rfl rfl hCode hTab hVen

/-- Link `printfCoreProg` against `printfCorePass1EnvCtx` for Pass 1 (`f = 0`, zero callees). -/
theorem arm64ProgLinked_printfCorePass1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigPrintfCoreAtom pl)
    (hTab : ctx ⊢ RODataAtomLoaded zigPrintfCoreTabAtom pl)
    (hVen : ∀ off, pl.veneerAt zigPrintfCoreAtom.id off = none) :
    Arm64ProgLinked onExit ctx printfCoreProg
      (printfCorePass1EnvCtx (printfCoreSymAddr pl)) printfCoreStackOf .sysv :=
  printfCore_lower_of_ext
    (arm64ExtSound_empty (printfCoreSymAddr pl) zigPrintfCore_ccTable _) rfl rfl hCode hTab hVen

/-! ## 4. Persistent `.rodata` Ownership (`printfCoreRodataMem`) -/

/-- Persistent read-only ownership of all 9 `.rodata` atoms read by reachable `printf_core` paths. -/
@[expose] def printfCoreRodataMem (symAddr : SymId → BitVec 64) : SepProp :=
  ptsToU128 (symAddr symCst16Off0) .discarded zigCst16Off0Val ∗
  ptsToU128 (symAddr symCst16Off10) .discarded zigCst16Off10Val ∗
  ptsToU128 (symAddr symCst16Off20) .discarded zigCst16Off20Val ∗
  ptsToU128 (symAddr symCst16Off30) .discarded zigCst16Off30Val ∗
  ptsTo (symAddr symStates) .discarded zigStatesAtom.bytes ∗
  ptsTo (symAddr symPrintfCoreTab) .discarded zigPrintfCoreTabAtom.bytes ∗
  ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗
  ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗
  ptsTo (symAddr symNullStr) .discarded (nullStrBytes ++ [0#8])

instance instSepPersistentPrintfCoreRodataMem (symAddr : SymId → BitVec 64) :
    SepPersistent (printfCoreRodataMem symAddr) := by
  unfold printfCoreRodataMem; infer_instance

/-- Extract `printfCoreRodataMem (printfCoreSymAddr pl)` from `ZigSnprintfCtx pl`. -/
theorem zigSnprintfCtx_to_printfCoreRodataMem (pl : LinkPlacement) :
    ZigSnprintfCtx pl ⊢ printfCoreRodataMem (printfCoreSymAddr pl) := by
  have hDup : ∀ {P Q : SepProp}, [SepPersistent P] → (P ⊢ Q) → (P ⊢ Q ∗ P) := by
    intro P Q _ h
    have h1 : P ⊢ P ∗ P := by rw [← pers_dup P]; exact Entails.refl _
    exact Entails.trans h1 (sepConj_mono h (Entails.refl _))
  have hTab : RODataAtomLoaded zigPrintfCoreTabAtom pl ⊢
      ptsTo (pl.atomAddr zigPrintfCoreTabAtomId) .discarded zigPrintfCoreTabAtom.bytes := by
    have h := RODataAtomLoaded.to_ptsTo_slice (atom := zigPrintfCoreTabAtom) (pl := pl)
      (off := 0) (len := zigPrintfCoreTabAtom.size) rfl rfl (by decide)
    simp only [BitVec.add_zero, List.drop_zero,
      show zigPrintfCoreTabAtom.size = zigPrintfCoreTabAtom.bytes.length from rfl,
      List.take_length] at h
    exact h
  unfold printfCoreRodataMem printfCoreSymAddr
  refine Entails.trans (hDup (Entails.trans (zigSnprintfCtx_cst16Off0 pl) (zigCst16Off0_ptsToU128 pl)))
    (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (hDup (Entails.trans (zigSnprintfCtx_cst16Off10 pl) (zigCst16Off10_ptsToU128 pl)))
    (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (hDup (Entails.trans (zigSnprintfCtx_cst16Off20 pl) (zigCst16Off20_ptsToU128 pl)))
    (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (hDup (Entails.trans (zigSnprintfCtx_cst16Off30 pl) (zigCst16Off30_ptsToU128 pl)))
    (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (hDup (Entails.trans (zigSnprintfCtx_states pl) (zigStates_ptsTo_full pl)))
    (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (hDup (Entails.trans (zigSnprintfCtx_printfCoreTab pl) hTab))
    (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (hDup (Entails.trans (zigSnprintfCtx_xdigits pl) (zigXdigits_ptsTo_full pl)))
    (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (hDup (Entails.trans (zigSnprintfCtx_lStr pl) (zigLStr_ptsTo_full pl)))
    (sepConj_mono (Entails.refl _) ?_)
  exact Entails.trans (zigSnprintfCtx_nullStr pl) (zigNullStrAtom_ptsTo pl)

/-- Recombine AArch64 `ADRP` page address and `:lo12:` offset into the exact symbol address. -/
theorem bv64_page_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (a &&& 0xfffffffffffff000#64).toNat = (a.toNat / 4096) * 4096 := by
    have hsh : a &&& 0xfffffffffffff000#64 = (a >>> 12) <<< 12 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
        decide_true, Bool.true_and]
      by_cases hlt : i < 12
      · have h0 : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert i hlt; decide
        simp [hlt, h0]
      · have h1 : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert i hi hlt; decide
        simp only [hlt, h1, Bool.and_true, decide_false]
        exact congrArg a.getLsbD (by omega)
    rw [hsh, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
  have h2 : (a &&& 0x0000000000000fff#64).toNat = a.toNat % 4096 := by
    have hm : (0x0000000000000fff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 12 - 1) := by decide
    rw [hm, BitVec.toNat_and]; simpa using Nat.and_two_pow_sub_one_eq_mod a.toNat 12
  rw [BitVec.toNat_add, h1, h2]
  have ha := a.isLt
  rw [show a.toNat / 4096 * 4096 + a.toNat % 4096 = a.toNat by omega]
  exact Nat.mod_eq_of_lt ha

/-! ## 5. `7840+8`-Byte Local Alloca Layout, Split/Reclaim, & Phase-Boundary States -/

theorem allocaRes_printfCore_eq (ab : AllocaId → BitVec 64) :
    allocaRes zigPrintfCore_l2.allocas ab =
      (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 7840 ∗
       ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp) := rfl

/-- Inactive / dead-float stack regions of `ab 0` and `ab 1`, carried untouched across all
    reachable non-float paths of `printf_core` and reclaimed on return. -/
@[expose] def CoreFrameDead (ab : AllocaId → BitVec 64) (nlArgAddr nlTypeAddr : BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 104 ∗ ptsToUninit (ab 0 + 108#64) 28 ∗
  ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
  ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
  ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
  ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
  ptsToUninit (ab 0 + 192#64) 4 ∗ ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
  ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
  ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
  ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
  ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
  ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
  ptsToUninit (ab 0 + 264#64) 4 ∗ ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
  ptsToUninit (ab 0 + 288#64) 72 ∗ ptsToUninit (ab 0 + 392#64) 7448 ∗
  ptsToUninit (ab 1) 8

/-- Static read-only portion of `printf_core`'s local stack frame after `b0` prologue, exposing
    the 4 active spill slots (`+208` = `z - 1`, `+224` = `z`, `+256` = `ap`, `+268` = `l10n = 0`)
    while keeping `fl` (`+104`, 4 B), `buf` (`+360`, 24 B), and `arg` (`+384`, 8 B) separate. -/
@[expose] def CoreFrameStatic (ab : AllocaId → BitVec 64)
    (apAddr nlArgAddr nlTypeAddr : BitVec 64) : SepProp :=
  ⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
  ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
  ptsToU64 (ab 0 + 256#64) .full apAddr ∗
  ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
  CoreFrameDead ab nlArgAddr nlTypeAddr

/-- Complete local stack frame invariant at `bLoop` (`fl`, `buf`, and `arg` all uninitialized). -/
@[expose] def CoreFrameLoop (ab : AllocaId → BitVec 64)
    (apAddr nlArgAddr nlTypeAddr : BitVec 64) : SepProp :=
  CoreFrameStatic ab apAddr nlArgAddr nlTypeAddr ∗
  ptsToUninit (ab 0 + 104#64) 4 ∗
  ptsToUninit (ab 0 + 360#64) 24 ∗
  ptsToUninit (ab 0 + 384#64) 8

private theorem carve_uninit_step {a1 a2 : BitVec 64} {m n k : Nat}
    (ha : a1 + BitVec.ofNat 64 m = a2) (hk : m + n = k) :
    ptsToUninit a1 k ⊢ ptsToUninit a1 m ∗ ptsToUninit a2 n :=
  spatial_ptsToUninit_carve_prefix rfl ha (by omega) (by omega)

/-- Split `ptsToUninit (ab 0) 7840` into the 24 exact slots written in `b0` / active paths. -/
theorem coreAlloca0_split (base : BitVec 64) :
    ptsToUninit base 7840 ⊢
      ptsToUninit base 104 ∗ ptsToUninit (base + 104#64) 4 ∗ ptsToUninit (base + 108#64) 28 ∗
      ptsToUninit (base + 136#64) 8 ∗ ptsToUninit (base + 144#64) 16 ∗ ptsToUninit (base + 160#64) 16 ∗
      ptsToUninit (base + 176#64) 16 ∗ ptsToUninit (base + 192#64) 4 ∗ ptsToUninit (base + 196#64) 4 ∗
      ptsToUninit (base + 200#64) 8 ∗ ptsToUninit (base + 208#64) 8 ∗ ptsToUninit (base + 216#64) 8 ∗
      ptsToUninit (base + 224#64) 8 ∗ ptsToUninit (base + 232#64) 8 ∗ ptsToUninit (base + 240#64) 8 ∗
      ptsToUninit (base + 248#64) 8 ∗ ptsToUninit (base + 256#64) 8 ∗ ptsToUninit (base + 264#64) 4 ∗
      ptsToUninit (base + 268#64) 4 ∗ ptsToUninit (base + 272#64) 16 ∗ ptsToUninit (base + 288#64) 72 ∗
      ptsToUninit (base + 360#64) 24 ∗ ptsToUninit (base + 384#64) 8 ∗ ptsToUninit (base + 392#64) 7448 := by
  have addA : ∀ (a b : Nat),
      (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
    intro a b; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine Entails.trans (carve_uninit_step (m := 104) (n := 7736) rfl rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 7732) (addA 104 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 28) (n := 7704) (addA 108 28) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 8) (n := 7696) (addA 136 8) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 16) (n := 7680) (addA 144 16) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 16) (n := 7664) (addA 160 16) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 16) (n := 7648) (addA 176 16) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 7644) (addA 192 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 7640) (addA 196 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 8) (n := 7632) (addA 200 8) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 8) (n := 7624) (addA 208 8) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 8) (n := 7616) (addA 216 8) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 8) (n := 7608) (addA 224 8) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 8) (n := 7600) (addA 232 8) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 8) (n := 7592) (addA 240 8) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 8) (n := 7584) (addA 248 8) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 8) (n := 7576) (addA 256 8) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 7572) (addA 264 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 7568) (addA 268 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 16) (n := 7552) (addA 272 16) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 72) (n := 7480) (addA 288 72) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 24) (n := 7456) (addA 360 24) rfl) (sepConj_mono (Entails.refl _) ?_)
  exact carve_uninit_step (m := 8) (n := 7448) (addA 384 8) rfl

private theorem ptsToU128_to_uninit (addr : BitVec 64) (v : BitVec 128) :
    ptsToU128 addr .full v ⊢ |==> ptsToUninit addr 16 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len (by simp [leBytes128])

/-- Reclaim `CoreFrameLoop` back into `|==> allocaRes zigPrintfCore_l2.allocas ab` on return. -/
theorem coreFrame_reclaim (ab : AllocaId → BitVec 64) (apAddr nlArgAddr nlTypeAddr : BitVec 64) :
    CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ⊢
      |==> allocaRes zigPrintfCore_l2.allocas ab := by
  unfold CoreFrameLoop CoreFrameStatic CoreFrameDead
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
    (ptsToUninit (ab 0) 104 ∗ ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 108#64) 28 ∗
     ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
     ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
     ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
     ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
     ptsToUninit (ab 0 + 192#64) 4 ∗ ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
     ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
     ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
     ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
     ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
     ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
     ptsToU64 (ab 0 + 256#64) .full apAddr ∗
     ptsToUninit (ab 0 + 264#64) 4 ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
     ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
     ptsToUninit (ab 0 + 288#64) 72 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
     ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 7448 ∗
     ptsToUninit (ab 1) 8)) ?_
  refine pure_sepConj_elim_left fun ⟨h0, h1⟩ => ?_
  have bp : ∀ {P1 P2 Q1 Q2 : SepProp},
      (P1 ⊢ |==> Q1) → (P2 ⊢ |==> Q2) → ((P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2)) :=
    fun ha hb => ProofLib.Arm64.V5.bupd_pair ha hb
  refine Entails.trans
    (bp (bupd_intro _) (bp (bupd_intro _) (bp (bupd_intro _)
      (bp (AtomSep.ptsToU64_to_uninit _ _) (bp (ptsToU128_to_uninit _ _) (bp (ptsToU128_to_uninit _ _)
      (bp (ptsToU128_to_uninit _ _) (bp (bupd_intro _) (bp (AtomSep.ptsToU32_to_uninit _ _)
      (bp (AtomSep.ptsToU64_to_uninit _ _) (bp (AtomSep.ptsToU64_to_uninit _ _) (bp (AtomSep.ptsToU64_to_uninit _ _)
      (bp (AtomSep.ptsToU64_to_uninit _ _) (bp (AtomSep.ptsToU64_to_uninit _ _) (bp (AtomSep.ptsToU64_to_uninit _ _)
      (bp (AtomSep.ptsToU64_to_uninit _ _) (bp (AtomSep.ptsToU64_to_uninit _ _) (bp (bupd_intro _)
      (bp (AtomSep.ptsToU32_to_uninit _ _) (bp (ptsToU128_to_uninit _ _) (bp (bupd_intro _)
      (bp (bupd_intro _) (bp (bupd_intro _) (bp (bupd_intro _) (bupd_intro _)))))))))))))))))))))))))
    (bupd_mono ?_)
  have j : ∀ {a1 a2 : BitVec 64} {m n : Nat} {P : SepProp},
      a1 + BitVec.ofNat 64 m = a2 →
      (ptsToUninit a1 m ∗ ptsToUninit a2 n ∗ P) ⊢ (ptsToUninit a1 (m + n) ∗ P) := fun ha =>
    Entails.trans (by sep_perm : _ ⊢ (ptsToUninit _ _ ∗ ptsToUninit _ _) ∗ _)
      (sepConj_mono (AtomSep.ptsToUninit_coalesce_entails ha) (Entails.refl _))
  refine Entails.trans (j (m := 104) (n := 4) rfl) ?_
  refine Entails.trans (j (m := 108) (n := 28) rfl) ?_
  refine Entails.trans (j (m := 136) (n := 8) rfl) ?_
  refine Entails.trans (j (m := 144) (n := 16) rfl) ?_
  refine Entails.trans (j (m := 160) (n := 16) rfl) ?_
  refine Entails.trans (j (m := 176) (n := 16) rfl) ?_
  refine Entails.trans (j (m := 192) (n := 4) rfl) ?_
  refine Entails.trans (j (m := 196) (n := 4) rfl) ?_
  refine Entails.trans (j (m := 200) (n := 8) rfl) ?_
  refine Entails.trans (j (m := 208) (n := 8) rfl) ?_
  refine Entails.trans (j (m := 216) (n := 8) rfl) ?_
  refine Entails.trans (j (m := 224) (n := 8) rfl) ?_
  refine Entails.trans (j (m := 232) (n := 8) rfl) ?_
  refine Entails.trans (j (m := 240) (n := 8) rfl) ?_
  refine Entails.trans (j (m := 248) (n := 8) rfl) ?_
  refine Entails.trans (j (m := 256) (n := 8) rfl) ?_
  refine Entails.trans (j (m := 264) (n := 4) rfl) ?_
  refine Entails.trans (j (m := 268) (n := 4) rfl) ?_
  refine Entails.trans (j (m := 272) (n := 16) rfl) ?_
  refine Entails.trans (j (m := 288) (n := 72) rfl) ?_
  refine Entails.trans (j (m := 360) (n := 24) rfl) ?_
  refine Entails.trans (j (m := 384) (n := 8) rfl) ?_
  refine Entails.trans (j (m := 392) (n := 7448) rfl) ?_
  rw [allocaRes_printfCore_eq]
  refine pure_sepConj_intro_left h0 (sepConj_mono (Entails.refl _) ?_)
  exact pure_sepConj_intro_left h1 (by sep_perm)

/-- Downgrade the digit/char suffix written into `buf` (`[ab 0 + 360 .. ab 0 + 384)`) back to
    `ptsToUninit (ab 0 + 360#64) 24`. -/
theorem coreBuf_downgrade (base : BitVec 64) (bs : List (BitVec 8)) (hle : bs.length ≤ 24) :
    (ptsToUninit (base + 360#64) (24 - bs.length) ∗
     ptsTo (base + BitVec.ofNat 64 (384 - bs.length)) .full bs) ⊢
      |==> ptsToUninit (base + 360#64) 24 := by
  have hDown : ptsTo (base + BitVec.ofNat 64 (384 - bs.length)) .full bs ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 (384 - bs.length)) bs.length :=
    AtomSep.stackFrame_ptsTo_to_uninit_len rfl
  refine Entails.trans (sepConj_mono (Entails.refl _) hDown)
    (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  have hAddr : (base + 360#64) + BitVec.ofNat 64 (24 - bs.length) =
      base + BitVec.ofNat 64 (384 - bs.length) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hm := AtomSep.ptsToUninit_coalesce_entails (m := 24 - bs.length) (n := bs.length) hAddr
  rwa [Nat.sub_add_cancel hle] at hm

/-- Downgrade `arg` (`[ab 0 + 384 .. ab 0 + 392)`) back to `ptsToUninit (ab 0 + 384#64) 8`. -/
theorem coreArg_downgrade (base v : BitVec 64) :
    ptsToU64 (base + 384#64) .full v ⊢ |==> ptsToUninit (base + 384#64) 8 :=
  AtomSep.ptsToU64_to_uninit (base + 384#64) v

/-! ## 6. Exact Phase-Boundary Argument Lists & Invariants for Wave 2B -/

/-- Exact 7-value argument list for `bLoop` (`b1`, `off=0x00cc`). -/
@[expose] def coreLoopArgs (cnt : Nat) (fAddr sPtr : BitVec 64) (l : Nat)
    (fp : BitVec 64) (v8 : BitVec 128) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 (BitVec.ofNat 64 l), Val.int .w64 fp, Val.v128 v8]

/-- Exact 13-value argument list for `bDispatch` (`b90`, `off=0x0510`, right after `pop_arg`). -/
@[expose] def coreDispatchArgs (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem sStart : BitVec 64) (fl : BitVec 32) (ps : Nat) (xp : Bool)
    (w : Nat) (p : BitVec 32) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 sStart,
   Val.int .w64 (fl.zeroExtend 64), Val.int .w64 (BitVec.ofNat 64 ps),
   Val.int .w64 (if xp then 1#64 else 0#64), Val.int .w64 (BitVec.ofNat 64 w),
   Val.int .w64 (p.zeroExtend 64)]

/-- Exact 14-value argument list for `bNumEpilogue` (`b215`, `off=0x0e9c`). -/
@[expose] def coreNumEpilogueArgs (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem nzVal bodyPtr : BitVec 64) (flNorm : FmtFlags) (xp : Bool)
    (prefixPtr : BitVec 64) (pl w : Nat) (pVal : BitVec 32) : List Val :=
  [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
   Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 nzVal, Val.int .w64 bodyPtr,
   Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if xp then 1#64 else 0#64),
   Val.int .w64 prefixPtr, Val.int .w64 (BitVec.ofNat 64 pl), Val.int .w64 (BitVec.ofNat 64 w),
   Val.int .w64 (pVal.zeroExtend 64)]

/-- Exact 11-value argument list for `bEmitPrefixLStr` (`b185`, `off=0x0c30`, `%c` / `%s`). -/
@[expose] def coreEmitLStrArgs (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem endPtr bodyPtr : BitVec 64) (pl w p : Nat) : List Val :=
  [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
   Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 endPtr, Val.int .w64 bodyPtr,
   Val.int .w64 (BitVec.ofNat 64 pl), Val.int .w64 (BitVec.ofNat 64 w),
   Val.int .w64 (BitVec.ofNat 64 p)]

/-- Exact 12-value argument list for `bEmitEpilogue` (`b220`, `off=0x0ef0`). -/
@[expose] def coreEmitEpilogueArgs (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem endPtr bodyPtr prefixPtr : BitVec 64) (pl w p : Nat) : List Val :=
  [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
   Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 endPtr, Val.int .w64 bodyPtr,
   Val.int .w64 prefixPtr, Val.int .w64 (BitVec.ofNat 64 pl), Val.int .w64 (BitVec.ofNat 64 w),
   Val.int .w64 (BitVec.ofNat 64 p)]

/-- Pure precision computed by `bNumEpilogue` (`b215..b219`) before entering `bEmitEpilogue`. -/
@[expose] def numEpiloguePrec (nz : Bool) (pVal : BitVec 32) (bodyLen : Nat) : Nat :=
  if !nz ∧ pVal = 0#32 then 0
  else if pVal.msb then bodyLen + (if nz then 0 else 1)
  else max pVal.toNat (bodyLen + (if nz then 0 else 1))

/-- Loop invariant spatial state at `bLoop` (`b1`) for Pass 2. -/
@[expose] def CoreLoopState (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaListCfg)
    (ab : AllocaId → BitVec 64) (fmtAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac)
    (allFmtZ : List (BitVec 8)) (acc : List (BitVec 8)) (idx : Nat)
    (allMems : List FmtArgMem) : SepProp :=
  printfCoreRodataMem symAddr ∗
  CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
  ptsTo fmtAddr fmtDq allFmtZ ∗
  sc.fileOwn true acc ∗
  vc.own idx ∗
  fmtArgsMem allMems

end

end VerifiedLibraries.Musl.Snprintf.Zig
