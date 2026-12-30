/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.F128.Basic
public import VerifiedLibraries.Musl.Proofs.F128.ConvInt
public import VerifiedLibraries.Musl.Proofs.F128.Extend
public import VerifiedLibraries.Musl.Proofs.F128.AddSub
public import VerifiedLibraries.Musl.Proofs.F128.Mul
public import VerifiedLibraries.Musl.Proofs.F128.Div
public import VerifiedLibraries.Musl.Proofs.F128.Cmp
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigAtoms
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigDefs
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigRodataLemmas
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEnv
public import VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import ProofLib.Core.BV.Solve
import ProofLib.Core.Pure.Bytes

/-!
# Shared ProofLib V5 Foundation for Floating-Point `fmt_fp` in Zig/Musl `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEnv`)

Defines the shared Tier-0 (`MidProg`) environment, FP-capable `va_list` configuration (`VaFpCfg`),
all 14 `F128` / `frexpl` + `pop_arg` V4/V5 callee contracts (`PrintfCoreF128Callees`,
`PrintfCoreFpCallees`, `printfCoreFpEnvCtx`, `arm64ExtSound_printfCoreFpEnvCtx`,
`arm64ProgLinked_printfCoreFp`, `CoreFpWpBlk`), `Arm64EnvCtx` monotonicity lifting existing
non-float `CoreWpBlk` proofs into `CoreFpWpBlk`, persistent `.rodata` ownership
(`printfCoreFpRodataMem`), exact decimal-float phase `BlockId`s, `ptsToU32Array` & `BigBufOwn`
spatial array abstractions over `big[1844]` (`ab 0 + 464`), and exact split/reclaim lemmas between
`CoreFrameDead` and `(FloatPrologueConst, FloatFrameActive)`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.F128
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

public section

/-! ## 1. Float `SymId`s, Phase `BlockId`s, Stack Map, & `ab 1` / `e2` Layout -/

/-- Interned float-path `SymId`s matching `zigPrintfCore_hints.{dataRefs,syms,callees}`. -/
@[expose] def symSignbitl      : SymId := 9
@[expose] def symFloatPrefix0  : SymId := 10
@[expose] def symFloatPrefix1  : SymId := 11
@[expose] def symFloatPrefix3  : SymId := 12
@[expose] def symFpclassifyl   : SymId := 13
@[expose] def symFrexpl        : SymId := 14
@[expose] def symFloatsitf     : SymId := 15
@[expose] def symMultf3        : SymId := 16
@[expose] def symEqtf2         : SymId := 17
@[expose] def symExtenddftf2   : SymId := 18
@[expose] def symNetf2         : SymId := 19
@[expose] def symInfUpper      : SymId := 20
@[expose] def symNanUpper      : SymId := 21
@[expose] def symInfLower      : SymId := 22
@[expose] def symNanLower      : SymId := 23
@[expose] def symFixunstfsi    : SymId := 31
@[expose] def symFloatunsitf   : SymId := 32
@[expose] def symSubtf3        : SymId := 33
@[expose] def symAddtf3        : SymId := 34
@[expose] def symFixtfsi       : SymId := 36
@[expose] def symDivtf3        : SymId := 37
@[expose] def symDotStr        : SymId := 38

/-- Decimal-float phase entry and boundary `BlockId`s in `zigPrintfCore_l2`. -/
@[expose] def bFloatEntry        : BlockId := 102  -- off=0x05d4: %a/%e/%f/%g entry (p overflow guard)
@[expose] def bFloatInfNan       : BlockId := 114  -- off=0x0714: inf/nan emission path
@[expose] def bFloatDecFork      : BlockId := 112  -- off=0x06c4: finite nonzero (t|32)=='a' fork
@[expose] def bFloatZero         : BlockId := 119  -- off=0x07d4: y==0 (t|32)=='a' fork
@[expose] def bFloatExtract      : BlockId := 167  -- off=0x0a68: init r=a=z=big+(e2<0 ? 0 : 1728)
@[expose] def bFloatExtractLoop  : BlockId := 168  -- off=0x0a80: do { *z=y; y=1e9*(y-*z++); } while(y)
@[expose] def bFloatAfterExtract : BlockId := 169  -- off=0x0ad8: spill r off, branch e2<=0 vs e2>0
@[expose] def bFloatShl          : BlockId := 170  -- off=0x0ae4: while (e2 > 0) left-shift setup
@[expose] def bFloatShrEntry     : BlockId := 188  -- off=0x0c70: e2<=0 join from bFloatAfterExtract
@[expose] def bFloatShrCheck     : BlockId := 189  -- off=0x0c8c: e2 < 0 ? right-shift : bFloatE
@[expose] def bFloatE            : BlockId := 198  -- off=0x0d50: compute decimal exponent e
@[expose] def bFloatRoundCheck   : BlockId := 204  -- off=0x0d94: check if rounding is needed (j > p)
@[expose] def bFloatRoundEntry   : BlockId := 205  -- off=0x0dcc: rounding index d & 10^j setup
@[expose] def bFloatAfterRound   : BlockId := 287  -- off=0x14f8: post-rounding join
@[expose] def bFloatStrip        : BlockId := 288  -- off=0x14fc: strip trailing zero limbs (z > a)
@[expose] def bFloatEmitSetup    : BlockId := 316  -- off=0x16e4: space pad, prefix fwritex, zero pad
@[expose] def bFloatEmitF        : BlockId := 319  -- off=0x1748: %f/%F limb emission
@[expose] def bFloatEmitE        : BlockId := 349  -- off=0x1900: %e/%E limb emission
@[expose] def bFloatEmitEnd      : BlockId := 374  -- off=0x1a88: trailing pad, return to bLoop
@[expose] def bFloatOverflow     : BlockId := 378  -- off=0x1adc: EOVERFLOW (-1) exit

/-- Per-symbol stack requirements for `printf_core` and all integer + F128/frexpl callees.
    Every callee fits within `384` bytes (`pad`), leaving `zigPrintfCoreStackNeed = 8336` unchanged. -/
@[expose] def printfCoreFpStackOf : SymId → Nat
  | 4   => 80    -- __fwritex
  | 6   => 64    -- pop_arg (max across int=32, dbl=64, ldbl=32)
  | 9   => 16    -- __signbitl
  | 13  => 16    -- __fpclassifyl
  | 14  => 128   -- frexpl (80 + 48 __unordtf2)
  | 15  => 32    -- __floatsitf
  | 16  => 256   -- __multf3
  | 17  => 48    -- __eqtf2
  | 18  => 32    -- __extenddftf2
  | 19  => 48    -- __netf2
  | 24  => 384   -- pad
  | 30  => 16    -- strnlen
  | 31  => 32    -- __fixunstfsi
  | 32  => 32    -- __floatunsitf
  | 33  => 144   -- __subtf3
  | 34  => 160   -- __addtf3
  | 36  => 32    -- __fixtfsi
  | 37  => 320   -- __divtf3
  | 100 => zigPrintfCoreStackNeed
  | _   => 0

private def expectedFpSymTarget : SymId → TargetRef × Int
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

/-- Every callee descriptor in `zigPrintfCore_hints` has stack need `≤ 384`, so
    `zigPrintfCoreStackNeed = 8336` covers all float and integer callees unchanged. -/
theorem printfCoreFp_callees_check :
    ∀ d ∈ zigPrintfCore_hints.callees, printfCoreFpStackOf d.sym ≤ 384 := by
  decide

private theorem fp_callees_full_check :
    ∀ d ∈ zigPrintfCore_hints.callees,
      d.sym ≤ 38 ∧ d.flavor = .sysv ∧ printfCoreFpStackOf d.sym ≤ 384 ∧
      (d.target, d.addend) = expectedFpSymTarget d.sym ∧
      (match d.target with | .sym _ true => false | _ => true) = true := by
  decide

/-- Under `printfCoreAbPred ab`, `ab 1` (`-104`) sits exactly `7848` bytes above `ab 0` (`-7952`). -/
theorem printfCoreAbPred_ab1_eq {ab : AllocaId → BitVec 64} (h : printfCoreAbPred ab) :
    ab 1 = ab 0 + 7848#64 := by
  rcases h with ⟨sp0, _, rfl⟩
  have h0 : frameChunksAb sp0 zigPrintfCore_hints.frameSize zigPrintfCore_hints.chunks 0 =
      sp0 + BitVec.ofInt 64 (-7952) := rfl
  have h1 : frameChunksAb sp0 zigPrintfCore_hints.frameSize zigPrintfCore_hints.chunks 1 =
      sp0 + BitVec.ofInt 64 (-104) := rfl
  rw [h0, h1, BitVec.add_assoc]
  congr 1

/-- `fp - 4` (`(ab 0 + 7856) - 4`) equals `ab 1 + 4`, the `int e2` slot passed to `frexpl`. -/
theorem printfCoreAbPred_e2_addr {ab : AllocaId → BitVec 64} (h : printfCoreAbPred ab) :
    (ab 0 + 7856#64) - 4#64 = ab 1 + 4#64 := by
  rw [printfCoreAbPred_ab1_eq h]; bv_omega

/-- `fp + (-4)` (`(ab 0 + 7856) + 0xfffffffffffffffc`) equals `ab 1 + 4`. -/
theorem printfCoreAbPred_e2_addr_add {ab : AllocaId → BitVec 64} (h : printfCoreAbPred ab) :
    (ab 0 + 7856#64) + 18446744073709551612#64 = ab 1 + 4#64 := by
  rw [printfCoreAbPred_ab1_eq h]; bv_omega

/-! ## 2. `VaFpCfg`, `PrintfCoreF128Callees`, & `PrintfCoreFpCallees` -/

/-- Fixed FP-capable AAPCS64 `va_list` backing parameters across one `printf_core` invocation. -/
structure VaFpCfg where
  apAddr     : BitVec 64
  dq         : Dfrac
  grTop      : BitVec 64
  vrTop      : BitVec 64
  stackBase  : BitVec 64
  gprSlots   : List (BitVec 64)
  vrSlots    : List (BitVec 128)
  stackSlots : List (BitVec 64)

@[expose] def VaFpCfg.own (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat) : SepProp :=
  VaFpOwn vc.apAddr vc.dq vc.grTop vc.vrTop vc.stackBase vc.gprSlots vc.vrSlots vc.stackSlots
    grIdx vrIdx stkIdx

/-- Parameter bundle for an integer/pointer `pop_arg(argAddr, st, ap)` call on `VaFpCfg`. -/
structure PopArgFpIntParam (vc : VaFpCfg) where
  argAddr : BitVec 64
  grIdx   : Nat
  vrIdx   : Nat
  stkIdx  : Nat
  st      : BitVec 32
  hHas    : VaFpHasInt vc.gprSlots vc.stackSlots grIdx stkIdx

/-- Parameter bundle for a `double` `pop_arg(argAddr, 25, ap)` call on `VaFpCfg`. -/
structure PopArgDblParam (vc : VaFpCfg) where
  argAddr : BitVec 64
  grIdx   : Nat
  vrIdx   : Nat
  stkIdx  : Nat
  hHas    : VaFpHasDbl vc.vrSlots vc.stackSlots vrIdx stkIdx

/-- Parameter bundle for a `long double` `pop_arg(argAddr, 26, ap)` call on `VaFpCfg`. -/
structure PopArgLdblParam (vc : VaFpCfg) where
  argAddr : BitVec 64
  grIdx   : Nat
  vrIdx   : Nat
  stkIdx  : Nat
  hHas    : VaFpHasLdbl vc.stackBase vc.vrSlots vc.stackSlots vrIdx stkIdx

/-- Bundled `AbiCallOk` proofs for all 14 `F128` / `frexpl` callees invoked by `printf_core`. -/
structure PrintfCoreF128Callees (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (symAddr : SymId → BitVec 64) where
  hSignbitl    : AbiCallOk onExit (symAddr symSignbitl) ctx signbitlSpec .sysv
  hFpclassifyl : AbiCallOk onExit (symAddr symFpclassifyl) ctx fpclassifylSpec .sysv
  hFrexpl      : ∀ ePtr oldE,
    AbiCallOk onExit (symAddr symFrexpl) ctx (frexplSpec ePtr oldE 48) .sysv
  hFloatsitf   : AbiCallOk onExit (symAddr symFloatsitf) ctx floatsitfSpec .sysv
  hMultf3      : AbiCallOk onExit (symAddr symMultf3) ctx multf3CarryOkSpec .sysv
  hEqtf2       : AbiCallOk onExit (symAddr symEqtf2) ctx cmptf2Spec .sysv
  hExtenddftf2 : AbiCallOk onExit (symAddr symExtenddftf2) ctx extenddftf2Spec .sysv
  hNetf2       : AbiCallOk onExit (symAddr symNetf2) ctx cmptf2Spec .sysv
  hFixunstfsi  : AbiCallOk onExit (symAddr symFixunstfsi) ctx fixunstfsiSpec .sysv
  hFloatunsitf : AbiCallOk onExit (symAddr symFloatunsitf) ctx floatunsitfSpec .sysv
  hSubtf3      : AbiCallOk onExit (symAddr symSubtf3) ctx subtf3Spec .sysv
  hAddtf3      : AbiCallOk onExit (symAddr symAddtf3) ctx addtf3Spec .sysv
  hFixtfsi     : AbiCallOk onExit (symAddr symFixtfsi) ctx fixtfsiSpec .sysv
  hDivtf3      : AbiCallOk onExit (symAddr symDivtf3) ctx divtf3Spec .sysv

/-- Bundled `AbiCallOk` proofs for all integer, string, `pop_arg` (int/dbl/ldbl), and `F128`
    callees of `printf_core` at `symAddr`. -/
structure PrintfCoreFpCallees (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) where
  hFwritex : ∀ srcAddr dq td acc srcBytes,
    AbiCallOk onExit (symAddr symFwritex) ctx
      (zigFwritexSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
        srcAddr sc.fBufSize sc.bufCap sc.tail dq td acc srcBytes) .sysv
  hPopArgInt : ∀ (p : PopArgFpIntParam vc),
    AbiCallOk onExit (symAddr symPopArg) ctx
      (zigPopArgFpIntSpec p.argAddr vc.apAddr vc.grTop vc.vrTop vc.stackBase vc.dq
        vc.gprSlots vc.vrSlots vc.stackSlots p.grIdx p.vrIdx p.stkIdx p.st p.hHas) .sysv
  hPopArgDbl : ∀ (p : PopArgDblParam vc),
    AbiCallOk onExit (symAddr symPopArg) ctx
      (zigPopArgDblSpec p.argAddr vc.apAddr vc.grTop vc.vrTop vc.stackBase vc.dq
        vc.gprSlots vc.vrSlots vc.stackSlots p.grIdx p.vrIdx p.stkIdx p.hHas) .sysv
  hPopArgLdbl : ∀ (p : PopArgLdblParam vc),
    AbiCallOk onExit (symAddr symPopArg) ctx
      (zigPopArgLdblSpec p.argAddr vc.apAddr vc.grTop vc.vrTop vc.stackBase vc.dq
        vc.gprSlots vc.vrSlots vc.stackSlots p.grIdx p.vrIdx p.stkIdx p.hHas) .sysv
  hPad : ∀ td acc c w l fl,
    AbiCallOk onExit (symAddr symPad) ctx
      (zigPadSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
        sc.fBufSize sc.bufCap sc.tail td acc c w l fl) .sysv
  hStrnlen : ∀ ptr maxlen dq xs rest,
    AbiCallOk onExit (symAddr symStrnlen) ctx
      (zigStrnlenSpec ptr maxlen dq xs rest) .sysv
  f128 : PrintfCoreF128Callees onExit ctx symAddr

/-! ## 3. V4/V5 Callee Specs, `printfCoreFpEnvCtx`, `CoreFpWpBlk`, & Linking -/

/-- V4/V5 callee contract for integer/pointer `pop_arg(arg, st, ap)` on `VaFpCfg` (`sym=6, cc=2`). -/
@[expose] def corePopArgFpIntV4Spec (vc : VaFpCfg) (p : PopArgFpIntParam vc) :
    V4CallSpec SepProp where
  cc := 2
  pre
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
      ⌜x0 = p.argAddr ∧ x1.truncate 32 = p.st ∧ x2 = vc.apAddr ∧
        9 ≤ p.st.toNat ∧ p.st.toNat ≤ 24⌝ ∗
      ptsToUninit p.argAddr 8 ∗ vc.own p.grIdx p.vrIdx p.stkIdx
    | _ => ⌜False⌝
  post
    | [.int .w64 _, .int .w64 _, .int .w64 _], [] =>
      ptsToU64 p.argAddr .full (popArgNarrow p.st (vaFpIntVal vc.gprSlots vc.stackSlots p.grIdx p.stkIdx p.hHas)) ∗
      vc.own (vaFpNextIntGrIdx vc.gprSlots.length p.grIdx) p.vrIdx
        (vaFpNextIntStkIdx vc.gprSlots.length p.grIdx p.stkIdx)
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `double` `pop_arg(arg, 25, ap)` on `VaFpCfg` (`sym=6, cc=2`). -/
@[expose] def corePopArgDblV4Spec (vc : VaFpCfg) (p : PopArgDblParam vc) :
    V4CallSpec SepProp where
  cc := 2
  pre
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
      ⌜x0 = p.argAddr ∧ x1.truncate 32 = 25#32 ∧ x2 = vc.apAddr⌝ ∗
      ptsToUninit p.argAddr 16 ∗ vc.own p.grIdx p.vrIdx p.stkIdx
    | _ => ⌜False⌝
  post
    | [.int .w64 _, .int .w64 _, .int .w64 _], [] =>
      ptsToU128 p.argAddr .full (f64ToF128 (vaFpDblVal vc.vrSlots vc.stackSlots p.vrIdx p.stkIdx p.hHas)) ∗
      vc.own p.grIdx (vaFpNextDblVrIdx vc.vrSlots.length p.vrIdx)
        (vaFpNextDblStkIdx vc.vrSlots.length p.vrIdx p.stkIdx)
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `long double` `pop_arg(arg, 26, ap)` on `VaFpCfg` (`sym=6, cc=2`). -/
@[expose] def corePopArgLdblV4Spec (vc : VaFpCfg) (p : PopArgLdblParam vc) :
    V4CallSpec SepProp where
  cc := 2
  pre
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
      ⌜x0 = p.argAddr ∧ x1.truncate 32 = 26#32 ∧ x2 = vc.apAddr⌝ ∗
      ptsToUninit p.argAddr 16 ∗ vc.own p.grIdx p.vrIdx p.stkIdx
    | _ => ⌜False⌝
  post
    | [.int .w64 _, .int .w64 _, .int .w64 _], [] =>
      ptsToU128 p.argAddr .full (vaFpLdblVal vc.stackBase vc.vrSlots vc.stackSlots p.vrIdx p.stkIdx p.hHas) ∗
      vc.own p.grIdx (vaFpNextLdblVrIdx vc.vrSlots.length p.vrIdx)
        (vaFpNextLdblStkIdx vc.vrSlots.length p.vrIdx p.stkIdx)
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__signbitl(v0)` (`sym=9, cc=3`). -/
@[expose] def coreSignbitlV4Spec : V4CallSpec SepProp where
  cc := 3
  pre | [.v128 _] => emp | _ => ⌜False⌝
  post
    | [.v128 v0], [.int .w64 r0] => ⌜r0 = if f128Sign v0 then 1#64 else 0#64⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__fpclassifyl(v0)` (`sym=13, cc=3`). -/
@[expose] def coreFpclassifylV4Spec : V4CallSpec SepProp where
  cc := 3
  pre | [.v128 _] => emp | _ => ⌜False⌝
  post
    | [.v128 v0], [.int .w64 r0] => ⌜r0 = f128Classify v0⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `frexpl(x0=ePtr, v0=y)` (`sym=14, cc=4`, argLocs `[x0, v0]`). -/
@[expose] def coreFrexplV4Spec (p : BitVec 64 × BitVec 32) : V4CallSpec SepProp where
  cc := 4
  pre
    | [.int .w64 x0, .v128 _] => ⌜x0 = p.1⌝ ∗ ptsToU32 p.1 .full p.2
    | _ => ⌜False⌝
  post
    | [.int .w64 _, .v128 v0], [.v128 r0] =>
      ptsToU32 p.1 .full (frexplModel v0).2 ∗ ⌜r0 = (frexplModel v0).1⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__floatsitf(x0)` (`sym=15, cc=5`). -/
@[expose] def coreFloatsitfV4Spec : V4CallSpec SepProp where
  cc := 5
  pre | [.int .w64 _] => emp | _ => ⌜False⌝
  post
    | [.int .w64 x0], [.v128 r0] => ⌜r0 = f128OfInt32 (x0.truncate 32)⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__multf3(v0, v1)` (`sym=16, cc=6`, `Multf3CarryOk`-guarded). -/
@[expose] def coreMultf3V4Spec : V4CallSpec SepProp where
  cc := 6
  pre | [.v128 v0, .v128 v1] => ⌜Multf3CarryOk v0 v1⌝ | _ => ⌜False⌝
  post
    | [.v128 v0, .v128 v1], [.v128 r0] => ⌜F128ResultEq (f128Mul v0 v1) r0⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__eqtf2` / `__netf2` (`sym=17/19, cc=7`). -/
@[expose] def coreCmptf2V4Spec : V4CallSpec SepProp where
  cc := 7
  pre | [.v128 _, .v128 _] => emp | _ => ⌜False⌝
  post
    | [.v128 v0, .v128 v1], [.int .w64 r0] => ⌜r0 = (f128CmpLe v0 v1).zeroExtend 64⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__extenddftf2(v0)` (`sym=18, cc=8`). -/
@[expose] def coreExtenddftf2V4Spec : V4CallSpec SepProp where
  cc := 8
  pre | [.v128 _] => emp | _ => ⌜False⌝
  post
    | [.v128 v0], [.v128 r0] => ⌜r0 = f64ToF128 (v0.truncate 64)⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__fixunstfsi(v0)` (`sym=31, cc=3`). -/
@[expose] def coreFixunstfsiV4Spec : V4CallSpec SepProp where
  cc := 3
  pre | [.v128 _] => emp | _ => ⌜False⌝
  post
    | [.v128 v0], [.int .w64 r0] => ⌜r0 = (f128ToUInt32 v0).zeroExtend 64⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__floatunsitf(x0)` (`sym=32, cc=5`). -/
@[expose] def coreFloatunsitfV4Spec : V4CallSpec SepProp where
  cc := 5
  pre | [.int .w64 _] => emp | _ => ⌜False⌝
  post
    | [.int .w64 x0], [.v128 r0] => ⌜r0 = f128OfUInt32 (x0.truncate 32)⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__subtf3(v0, v1)` (`sym=33, cc=6`). -/
@[expose] def coreSubtf3V4Spec : V4CallSpec SepProp where
  cc := 6
  pre | [.v128 _, .v128 _] => emp | _ => ⌜False⌝
  post
    | [.v128 v0, .v128 v1], [.v128 r0] => ⌜F128ResultEq (f128Sub v0 v1) r0⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__addtf3(v0, v1)` (`sym=34, cc=6`). -/
@[expose] def coreAddtf3V4Spec : V4CallSpec SepProp where
  cc := 6
  pre | [.v128 _, .v128 _] => emp | _ => ⌜False⌝
  post
    | [.v128 v0, .v128 v1], [.v128 r0] => ⌜F128ResultEq (f128Add v0 v1) r0⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__fixtfsi(v0)` (`sym=36, cc=3`). -/
@[expose] def coreFixtfsiV4Spec : V4CallSpec SepProp where
  cc := 3
  pre | [.v128 _] => emp | _ => ⌜False⌝
  post
    | [.v128 v0], [.int .w64 r0] => ⌜r0 = (f128ToInt32 v0).zeroExtend 64⌝
    | _, _ => ⌜False⌝

/-- V4/V5 callee contract for `__divtf3(v0, v1)` (`sym=37, cc=6`). -/
@[expose] def coreDivtf3V4Spec : V4CallSpec SepProp where
  cc := 6
  pre | [.v128 _, .v128 _] => emp | _ => ⌜False⌝
  post
    | [.v128 v0, .v128 v1], [.v128 r0] =>
      ⌜F128DivNoUnderflow v0 v1 → F128ResultEq (f128Div v0 v1) r0⌝
    | _, _ => ⌜False⌝

/-- Shared V5 `Arm64EnvCtx` for FP-capable Pass 2 of `printf_core`, wiring `__fwritex`,
    `pop_arg` (int/dbl/ldbl), `pad`, `strnlen`, and all 14 `F128` / `frexpl` callees. -/
@[expose] def printfCoreFpEnvCtx (symAddr : SymId → BitVec 64)
    (sc : SnStreamCfg) (vc : VaFpCfg) : Arm64EnvCtx :=
  ((((((((((((((((((((Arm64EnvCtx.empty symAddr zigPrintfCore_ccTable)
    |>.withCallFam symFwritex 1 (coreFwritexV4Spec sc))
    |>.withCallFam symPopArg 2 (corePopArgFpIntV4Spec vc))
    |>.withCallFam symPopArg 2 (corePopArgDblV4Spec vc))
    |>.withCallFam symPopArg 2 (corePopArgLdblV4Spec vc))
    |>.withCallFam symPad 9 (corePadV4Spec sc))
    |>.withCallFam symStrnlen 10 coreStrnlenV4Spec)
    |>.withCall symSignbitl 3 coreSignbitlV4Spec)
    |>.withCall symFpclassifyl 3 coreFpclassifylV4Spec)
    |>.withCallFam symFrexpl 4 coreFrexplV4Spec)
    |>.withCall symFloatsitf 5 coreFloatsitfV4Spec)
    |>.withCall symMultf3 6 coreMultf3V4Spec)
    |>.withCall symEqtf2 7 coreCmptf2V4Spec)
    |>.withCall symExtenddftf2 8 coreExtenddftf2V4Spec)
    |>.withCall symNetf2 7 coreCmptf2V4Spec)
    |>.withCall symFixunstfsi 3 coreFixunstfsiV4Spec)
    |>.withCall symFloatunsitf 5 coreFloatunsitfV4Spec)
    |>.withCall symSubtf3 6 coreSubtf3V4Spec)
    |>.withCall symAddtf3 6 coreAddtf3V4Spec)
    |>.withCall symFixtfsi 3 coreFixtfsiV4Spec)
    |>.withCall symDivtf3 6 coreDivtf3V4Spec

/-- Reducible `wpBlockTerm` shorthand for any FP-capable Pass-2 block of `zigPrintfCore_l2`. -/
abbrev CoreFpWpBlk (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (sc : SnStreamCfg) (vc : VaFpCfg) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased printfCoreProg
      (printfCoreFpEnvCtx symAddr sc vc) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (printfCoreFpEnvCtx symAddr sc vc) { tlsBase := 0#64 }
    zigPrintfCore_l2 ab post post (fun o _ => onExit o) blk args

/-! ### Direct `printfCoreFpEnvCtx` Call Lookup Lemmas (1-line `prog_ext_call!`) -/

theorem printfCoreFpEnvCtx_calls_divtf3 (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symDivtf3 6 coreDivtf3V4Spec := by
  unfold printfCoreFpEnvCtx; exact Arm64EnvCtx.withCall_self _ _ _ _

theorem printfCoreFpEnvCtx_calls_fixtfsi (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symFixtfsi 3 coreFixtfsiV4Spec := by
  unfold printfCoreFpEnvCtx; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

theorem printfCoreFpEnvCtx_calls_addtf3 (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symAddtf3 6 coreAddtf3V4Spec := by
  unfold printfCoreFpEnvCtx; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

theorem printfCoreFpEnvCtx_calls_subtf3 (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symSubtf3 6 coreSubtf3V4Spec := by
  unfold printfCoreFpEnvCtx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))

theorem printfCoreFpEnvCtx_calls_floatunsitf (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symFloatunsitf 5 coreFloatunsitfV4Spec := by
  unfold printfCoreFpEnvCtx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))

theorem printfCoreFpEnvCtx_calls_fixunstfsi (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symFixunstfsi 3 coreFixunstfsiV4Spec := by
  unfold printfCoreFpEnvCtx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))

theorem printfCoreFpEnvCtx_calls_netf2 (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symNetf2 7 coreCmptf2V4Spec := by
  unfold printfCoreFpEnvCtx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))

theorem printfCoreFpEnvCtx_calls_extenddftf2 (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symExtenddftf2 8 coreExtenddftf2V4Spec := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))

theorem printfCoreFpEnvCtx_calls_eqtf2 (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symEqtf2 7 coreCmptf2V4Spec := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))

theorem printfCoreFpEnvCtx_calls_multf3 (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symMultf3 6 coreMultf3V4Spec := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))

theorem printfCoreFpEnvCtx_calls_floatsitf (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symFloatsitf 5 coreFloatsitfV4Spec := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))

theorem printfCoreFpEnvCtx_calls_frexpl (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg)
    (ePtr : BitVec 64) (oldE : BitVec 32) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symFrexpl 4 (coreFrexplV4Spec (ePtr, oldE)) := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, rfl, (ePtr, oldE), rfl⟩)))))))))))

theorem printfCoreFpEnvCtx_calls_fpclassifyl (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symFpclassifyl 3 coreFpclassifylV4Spec := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))

theorem printfCoreFpEnvCtx_calls_signbitl (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symSignbitl 3 coreSignbitlV4Spec := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))

theorem printfCoreFpEnvCtx_calls_strnlen (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg)
    (ptr maxlen : BitVec 64) (dq : Dfrac) (xs rest : List (BitVec 8)) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symStrnlen 10
      (coreStrnlenV4Spec (ptr, maxlen, dq, xs, rest)) := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, rfl, (ptr, maxlen, dq, xs, rest), rfl⟩))))))))))))))

theorem printfCoreFpEnvCtx_calls_pad (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg)
    (td : Bool) (acc : List (BitVec 8)) (c : BitVec 8) (w l fl : BitVec 32) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symPad 9
      (corePadV4Spec sc (td, acc, c, w, l, fl)) := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, rfl, (td, acc, c, w, l, fl), rfl⟩)))))))))))))))

theorem printfCoreFpEnvCtx_calls_popArgLdbl (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg)
    (p : PopArgLdblParam vc) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symPopArg 2 (corePopArgLdblV4Spec vc p) := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, rfl, p, rfl⟩))))))))))))))))

theorem printfCoreFpEnvCtx_calls_popArgDbl (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg)
    (p : PopArgDblParam vc) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symPopArg 2 (corePopArgDblV4Spec vc p) := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, rfl, p, rfl⟩)))))))))))))))))

theorem printfCoreFpEnvCtx_calls_popArgInt (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg)
    (p : PopArgFpIntParam vc) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symPopArg 2 (corePopArgFpIntV4Spec vc p) := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, rfl, p, rfl⟩))))))))))))))))))

theorem printfCoreFpEnvCtx_calls_fwritex (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg)
    (srcAddr : BitVec 64) (dq : Dfrac) (td : Bool) (acc srcBytes : List (BitVec 8)) :
    (printfCoreFpEnvCtx symAddr sc vc).calls symFwritex 1
      (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)) := by
  unfold printfCoreFpEnvCtx
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, rfl, (srcAddr, dq, td, acc, srcBytes), rfl⟩)))))))))))))))))))

private theorem fpExtAdd {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {sig : CallSig} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) .sysv = some sig)
    (hStack : abiSpec.stackNeed ≤ stackOf sym)
    (hOk : AbiCallOk onExit (ext.symAddr sym) ctx abiSpec .sysv)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId v4Spec) stackOf .sysv :=
  arm64ExtSound_withCall hPrev hCc hSig
    (fnSpecAt_of_abiCallOk_v4 hSig hStack hPre hPost hOk)

private theorem fpExtAddFam {α : Type _} {onExit : ProcessOutcome → Prop} {ctx : SepProp}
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

/-- External-call soundness for `printfCoreFpEnvCtx` from `PrintfCoreFpCallees`. -/
theorem arm64ExtSound_printfCoreFpEnvCtx {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    (C : PrintfCoreFpCallees onExit ctx symAddr sc vc) :
    Arm64ExtSound onExit ctx (printfCoreFpEnvCtx symAddr sc vc) printfCoreFpStackOf .sysv := by
  unfold printfCoreFpEnvCtx
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hDivtf3 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hFixtfsi (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hAddtf3 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hSubtf3 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hFloatunsitf (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hFixunstfsi (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hNetf2 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hExtenddftf2 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hEqtf2 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hMultf3 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hFloatsitf (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAddFam ?_ rfl rfl (fun _ => Nat.le_refl _) (fun p => C.f128.hFrexpl p.1 p.2)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hFpclassifyl (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAdd ?_ rfl rfl (Nat.le_refl _) C.f128.hSignbitl (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine fpExtAddFam ?_ rfl rfl (fun _ => Nat.le_refl _)
    (fun p => C.hStrnlen p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine fpExtAddFam ?_ rfl rfl (fun _ => Nat.le_refl _)
    (fun p => C.hPad p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine fpExtAddFam ?_ rfl rfl (fun _ => by change zigPopArgStackNeed ≤ 64; decide)
    (fun p => C.hPopArgLdbl p)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine fpExtAddFam ?_ rfl rfl (fun _ => Nat.le_refl _) (fun p => C.hPopArgDbl p)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine fpExtAddFam ?_ rfl rfl (fun _ => by change zigPopArgStackNeed ≤ 64; decide)
    (fun p => C.hPopArgInt p)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine fpExtAddFam ?_ rfl rfl (fun _ => Nat.le_refl _)
    (fun p => C.hFwritex p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact arm64ExtSound_empty symAddr zigPrintfCore_ccTable _

private theorem fp_jumpTable_bytes :
    ∀ d ∈ zigPrintfCore_hints.jumpTablesExt,
      d.tblSym = symPrintfCoreTab ∧ d.tblAddend = 0 ∧
      List.flatMap AsmCore.leBytes16 d.entries = zigPrintfCoreTabAtom.bytes := by
  decide +kernel

private theorem fp_syms_check :
    ∀ d ∈ zigPrintfCore_hints.syms,
      d.sym ≤ 38 ∧ (d.target, d.addend) = expectedFpSymTarget d.sym := by
  decide

private theorem fp_dataRefs_check :
    ∀ d ∈ zigPrintfCore_hints.dataRefs,
      d.sym ≤ 38 ∧ d.symAddend = 0 ∧ (d.target, d.addend) = expectedFpSymTarget d.sym := by
  decide

private theorem resolveTarget_expectedFpSymTarget (pl : LinkPlacement) (s : Nat) (hs : s ≤ 38) :
    pl.resolveTarget (expectedFpSymTarget s).1 (expectedFpSymTarget s).2 = printfCoreSymAddr pl s := by
  match s, hs with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _
  | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ | 35, _ | 36, _
  | 37, _ | 38, _ =>
    simp [expectedFpSymTarget, printfCoreSymAddr, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase]
  | n + 39, h => omega

private theorem fp_isUndefWeak_false (pl : LinkPlacement) {t : TargetRef}
    (h : (match t with | .sym _ true => false | _ => true) = true) :
    pl.isUndefWeakTarget t = false := by
  cases t with
  | sym _ isW => cases isW <;> simp_all [LinkPlacement.isUndefWeakTarget]
  | _ => rfl

/-- Link `printfCoreProg` against `printfCoreFpEnvCtx` (`printfCoreFpStackOf`, `stackNeed = 8336`). -/
theorem arm64ProgLinked_printfCoreFp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sc : SnStreamCfg} {vc : VaFpCfg}
    (hCode : ctx ⊢ CodeAtomLoaded zigPrintfCoreAtom pl)
    (hTab : ctx ⊢ RODataAtomLoaded zigPrintfCoreTabAtom pl)
    (hVen : ∀ off, pl.veneerAt zigPrintfCoreAtom.id off = none)
    (C : PrintfCoreFpCallees onExit ctx (printfCoreSymAddr pl) sc vc) :
    Arm64ProgLinked onExit ctx printfCoreProg
      (printfCoreFpEnvCtx (printfCoreSymAddr pl) sc vc) printfCoreFpStackOf .sysv := by
  refine (arm64ProgLinked_empty (arm64ExtSound_printfCoreFpEnvCtx C)).add
    (sym := symPrintfCore) rfl ?_
  intro envCtx hSym _ _ hEnvCalls
  have hVen' : ctx ⊢ AtomVeneersLoaded zigPrintfCoreAtom pl :=
    Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers hVen)
  change ctx ⊢ _ at hCode
  refine zigPrintfCore_lowerSoundWith onExit pl ctx envCtx 384
    (fun d => printfCoreFpStackOf d.sym) hCode hVen'
    (fun d hd => printfCoreFp_callees_check d hd)
    (fun desc calleeCc sig spec hDesc hLookup hSig hCall => by
      obtain ⟨hLe, hFl, _, hTgt, hNW⟩ := fp_callees_full_check desc hDesc
      rw [hFl] at hSig
      have hFn := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLookup hSig hCall
      have hT1 : desc.target = (expectedFpSymTarget desc.sym).1 := congrArg Prod.fst hTgt
      have hT2 : desc.addend = (expectedFpSymTarget desc.sym).2 := congrArg Prod.snd hTgt
      rw [hT1, hT2, resolveTarget_expectedFpSymTarget pl desc.sym hLe]
      exact ⟨fp_isUndefWeak_false pl (hT1 ▸ hNW), hFn⟩)
    (fun desc hDesc => by
      obtain ⟨hLe, hTgt⟩ := fp_syms_check desc hDesc
      have hT1 : desc.target = (expectedFpSymTarget desc.sym).1 := congrArg Prod.fst hTgt
      have hT2 : desc.addend = (expectedFpSymTarget desc.sym).2 := congrArg Prod.snd hTgt
      rw [hSym, hT1, hT2, resolveTarget_expectedFpSymTarget pl desc.sym hLe]; rfl)
    (fun desc hDesc => by
      obtain ⟨hLe, hAdd0, hTgt⟩ := fp_dataRefs_check desc hDesc
      have hT1 : desc.target = (expectedFpSymTarget desc.sym).1 := congrArg Prod.fst hTgt
      have hT2 : desc.addend = (expectedFpSymTarget desc.sym).2 := congrArg Prod.snd hTgt
      rw [hSym, hAdd0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        hT1, hT2, resolveTarget_expectedFpSymTarget pl desc.sym hLe]; rfl)
    (fun d hd => by
      obtain ⟨hS, hA, hB⟩ := fp_jumpTable_bytes d hd
      rw [hSym, hS, hA, hB]
      have hZero : BitVec.ofInt 64 0 = 0#64 := rfl
      rw [hZero, BitVec.add_zero]
      have hFull := RODataAtomLoaded.to_ptsTo_slice (atom := zigPrintfCoreTabAtom) (pl := pl)
        (off := 0) (len := zigPrintfCoreTabAtom.size) rfl rfl (by decide)
      simp only [BitVec.add_zero, List.drop_zero,
        show zigPrintfCoreTabAtom.size = zigPrintfCoreTabAtom.bytes.length from rfl,
        List.take_length] at hFull
      exact Entails.trans hTab hFull)

/-! ## 4. `Arm64EnvCtx` Monotonicity & Persistent Float `.rodata` Ownership -/

private theorem sepCallSpec_mono_sep {P₁ P₂ : V4CallSpec SepProp → Prop}
    (hP : ∀ s, P₁ s → P₂ s) (args : List Val) {k₁ k₂ : List Val → SepProp}
    (hk : ∀ r, k₁ r ⊢ k₂ r) :
    (∃ₛ spec : V4CallSpec SepProp, ⌜P₁ spec⌝ ∗ spec.pre args ∗ ∀ₛ rets, spec.post args rets -∗ k₁ rets) ⊢
    (∃ₛ spec : V4CallSpec SepProp, ⌜P₂ spec⌝ ∗ spec.pre args ∗ ∀ₛ rets, spec.post args rets -∗ k₂ rets) := by
  refine sepExists_elim fun spec => Entails.trans ?_ (sepExists_intro _ spec)
  refine pure_sepConj_elim_left fun hSpec => pure_sepConj_intro_left (hP spec hSpec) ?_
  refine sepConj_mono (Entails.refl _) (sepForall_intro fun rets => ?_)
  refine Entails.trans (sepForall_elim _ rets) (sepImp_intro ?_)
  exact Entails.trans (sepImp_mp _ _) (hk rets)

private theorem wpProgCall_envCtx_mono (P : MidProg) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    {ext₁ ext₂ : Arm64EnvCtx}
    (hSym : ext₁.symAddr = ext₂.symAddr)
    (hCalls : ∀ s cc spec, ext₁.calls s cc spec → ext₂.calls s cc spec)
    (hInd : ∀ tgt cc spec, ext₁.callsInd tgt cc spec → ext₂.callsInd tgt cc spec) :
    CallHandlerLe AtomSep.IPM.instIpmLogicAtomSep
      (wpProgCall arm64V4Arch .erased P ext₁ cfg onExit)
      (wpProgCall arm64V4Arch .erased P ext₂ cfg onExit) := by
  refine wpProgCall_ind arm64V4Arch .erased P ext₁ cfg onExit
    (wpProgCall arm64V4Arch .erased P ext₂ cfg onExit) ?_
  intro sym cc args k
  refine Entails.trans ?_ (wpProgCall_unfold arm64V4Arch .erased P ext₂ cfg onExit sym cc args k)
  unfold wpProgCallStep
  refine uninitBupd_mono AtomSep.IPM.instIpmLogicAtomSep ?_
  cases P.fns sym with
  | some mf =>
    refine sepConj_mono (Entails.refl _) (sepForall_intro fun ab => ?_)
    refine Entails.trans (sepForall_elim _ ab) ?_
    refine sepImp_intro (Entails.trans (sepImp_mp _ _) ?_)
    refine sepImp_intro (Entails.trans (sepImp_mp _ _) ?_)
    refine uninitBupd_mono AtomSep.IPM.instIpmLogicAtomSep ?_
    have hRemap := wpFnTerm_remapSyms
      (midArch arm64V4Arch (wpProgCall arm64V4Arch .erased P ext₂ cfg onExit)) .erased
      id id ext₁ ext₂ cfg mf.fn ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep mf.fn.allocas ab ∗ k rets))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep mf.fn.allocas ab ∗ k rets))
      onExit (fun s => congrFun hSym.symm s) (fun _ _ _ h => h) hInd args
    rw [remapV4Fn_id] at hRemap
    exact hRemap
  | none =>
    exact sepCallSpec_mono_sep (hCalls sym cc) args (fun _ => Entails.refl _)

private theorem wpOp_envCtx_mono (P : MidProg) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    {ext₁ ext₂ : Arm64EnvCtx}
    (hSym : ext₁.symAddr = ext₂.symAddr)
    (hCalls : ∀ s cc spec, ext₁.calls s cc spec → ext₂.calls s cc spec)
    (hInd : ∀ tgt cc spec, ext₁.callsInd tgt cc spec → ext₂.callsInd tgt cc spec)
    (op : Op) (env : List Val) {k₁ k₂ : List Val → SepProp}
    (hk : ∀ env', k₁ env' ⊢ k₂ env') :
    wpOp (progArch arm64V4Arch .erased P ext₁ cfg onExit) .erased ext₁ cfg ab onExit op env k₁ ⊢
    wpOp (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ cfg ab onExit op env k₂ := by
  have hCallLe := wpProgCall_envCtx_mono P cfg onExit hSym hCalls hInd
  have hSame : ∀ o,
      wpOp (progArch arm64V4Arch .erased P ext₁ cfg onExit) .erased ext₁ cfg ab onExit o env k₁ =
      wpOp (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ cfg ab onExit o env k₁ →
      wpOp (progArch arm64V4Arch .erased P ext₁ cfg onExit) .erased ext₁ cfg ab onExit o env k₁ ⊢
      wpOp (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ cfg ab onExit o env k₂ :=
    fun o h => by
      rw [h]
      exact wpOp_mono (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ cfg ab
        (fun _ _ h => h) o env hk
  cases op with
  | pure pop args =>
    dsimp only [wpOp, progArch, midArch]
    change (match pop with
      | .bin bop w =>
        if bop.isDiv then
          arm64V4Arch.stepLeak .erased _ (k₁ (evalCorePureOp ext₁.symAddr ab cfg.tlsBase pop (envGetList env args) :: env))
        else k₁ (evalCorePureOp ext₁.symAddr ab cfg.tlsBase pop (envGetList env args) :: env)
      | _ => k₁ (evalCorePureOp ext₁.symAddr ab cfg.tlsBase pop (envGetList env args) :: env)) ⊢ _
    rw [hSym]
    cases pop with
    | bin bop w =>
      dsimp only []
      split
      · exact arm64V4Arch.stepLeak_mono .erased _ (hk _)
      · exact hk _
    | _ => exact hk _
  | call sym cc args =>
    dsimp only [wpOp, progArch, midArch, arm64V4Arch]
    exact sepCallSpec_mono_sep
      (fun spec h vs => Entails.trans (h vs) (hCallLe sym cc vs (spec.post vs)))
      _ (fun _ => hk _)
  | callInd target cc args =>
    dsimp only [wpOp, progArch, midArch]
    exact arm64V4Arch.stepLeak_mono .erased _
      (bupd_mono (sepCallSpec_mono_sep (hInd _ cc) _ (fun _ => hk _)))
  | _ => exact hSame _ rfl

private theorem wpOps_envCtx_mono (P : MidProg) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    {ext₁ ext₂ : Arm64EnvCtx}
    (hSym : ext₁.symAddr = ext₂.symAddr)
    (hCalls : ∀ s cc spec, ext₁.calls s cc spec → ext₂.calls s cc spec)
    (hInd : ∀ tgt cc spec, ext₁.callsInd tgt cc spec → ext₂.callsInd tgt cc spec)
    (ops : List Op) (env : List Val) {k₁ k₂ : List Val → SepProp}
    (hk : ∀ env', k₁ env' ⊢ k₂ env') :
    wpOps (progArch arm64V4Arch .erased P ext₁ cfg onExit) .erased ext₁ cfg ab onExit ops env k₁ ⊢
    wpOps (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ cfg ab onExit ops env k₂ := by
  induction ops generalizing env with
  | nil => exact hk env
  | cons op rest ih =>
    exact wpOp_envCtx_mono P cfg ab onExit hSym hCalls hInd op env ih

private theorem wpTerm_envCtx_mono (P : MidProg) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    {ext₁ ext₂ : Arm64EnvCtx}
    (hSym : ext₁.symAddr = ext₂.symAddr)
    (hCalls : ∀ s cc spec, ext₁.calls s cc spec → ext₂.calls s cc spec)
    (hInd : ∀ tgt cc spec, ext₁.callsInd tgt cc spec → ext₂.callsInd tgt cc spec)
    (blkId : BlockId) {jump₁ jump₂ : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp}
    (hJump : ∀ b vs, jump₁ b vs ⊢ jump₂ b vs) (t : Term) (env : List Val) :
    wpTerm (progArch arm64V4Arch .erased P ext₁ cfg onExit) .erased ext₁ blkId jump₁ post tailPost t env ⊢
    wpTerm (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ blkId jump₂ post tailPost t env := by
  have hCallLe := wpProgCall_envCtx_mono P cfg onExit hSym hCalls hInd
  have hSame : ∀ t',
      wpTerm (progArch arm64V4Arch .erased P ext₁ cfg onExit) .erased ext₁ blkId jump₁ post tailPost t' env =
      wpTerm (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ blkId jump₁ post tailPost t' env →
      wpTerm (progArch arm64V4Arch .erased P ext₁ cfg onExit) .erased ext₁ blkId jump₁ post tailPost t' env ⊢
      wpTerm (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ blkId jump₂ post tailPost t' env :=
    fun t' h => by
      rw [h]
      exact wpTerm_mono (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ blkId
        hJump (fun _ => Entails.refl _) (fun _ => Entails.refl _) t' env
  cases t with
  | tailCall sym cc args =>
    dsimp only [wpTerm, progArch, midArch, arm64V4Arch]
    exact sepCallSpec_mono_sep
      (fun spec h vs => Entails.trans (h vs) (hCallLe sym cc vs (spec.post vs)))
      _ (fun _ => Entails.refl _)
  | tailCallInd target cc args =>
    dsimp only [wpTerm, progArch, midArch]
    exact arm64V4Arch.stepLeak_mono .erased _
      (bupd_mono (sepCallSpec_mono_sep (hInd _ cc) _ (fun _ => Entails.refl _)))
  | _ => exact hSame _ rfl

/-- General `Arm64EnvCtx` monotonicity for erased `wpBlockTerm` over `progArch`. -/
theorem wpBlockTerm_envCtx_mono (P : MidProg) (cfg : Arm64CallCfg) (fn : V4Fn)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    {ext₁ ext₂ : Arm64EnvCtx}
    (hSym : ext₁.symAddr = ext₂.symAddr)
    (hCalls : ∀ s cc spec, ext₁.calls s cc spec → ext₂.calls s cc spec)
    (hInd : ∀ tgt cc spec, ext₁.callsInd tgt cc spec → ext₂.callsInd tgt cc spec)
    (blk : BlockId) (args : List Val) :
    wpBlockTerm (progArch arm64V4Arch .erased P ext₁ cfg onExit) .erased ext₁ cfg fn ab post tailPost onExit blk args ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ cfg fn ab post tailPost onExit blk args := by
  refine wpBlockTerm_ind (progArch arm64V4Arch .erased P ext₁ cfg onExit) .erased ext₁ cfg fn ab
    post tailPost onExit
    (wpBlockTerm (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ cfg fn ab post tailPost onExit)
    ?_ blk args
  intro b vs
  refine Entails.trans ?_
    (wpBlockTerm_unfold (progArch arm64V4Arch .erased P ext₂ cfg onExit) .erased ext₂ cfg fn ab post tailPost onExit b vs)
  unfold wpBlockStep
  cases fn.blocks[b]? with
  | none => exact Entails.refl _
  | some blkDef =>
    refine arm64V4Arch.stepLeak_mono .erased (.blockEntry b) ?_
    exact wpOps_envCtx_mono P cfg ab onExit hSym hCalls hInd blkDef.ops vs.reverse fun env' =>
      wpTerm_envCtx_mono P cfg onExit hSym hCalls hInd b (fun _ _ => Entails.refl _) blkDef.term env'

/-- Empty `VaListCfg` whose `PopArgCallParam` is uninhabited, allowing zero-cost lifting of all
    non-`pop_arg` `CoreWpBlk` proofs (`ZigCore{Int,HexOct,CharStr,Epilogue}`) into `CoreFpWpBlk`. -/
@[expose] def vaListCfgEmpty : VaListCfg where
  apAddr := 0#64; dq := .full; grTop := 0#64; stackBase := 0#64
  gprSlots := []; stackSlots := []

/-- Lift any `CoreWpBlk` proof instantiated at `vaListCfgEmpty` directly into `CoreFpWpBlk`. -/
theorem coreFpWpBlk_of_coreWpBlk_empty
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {blk : BlockId} {args : List Val} :
    CoreWpBlk onExit symAddr sc vaListCfgEmpty ab post blk args ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post blk args := by
  refine wpBlockTerm_envCtx_mono printfCoreProg { tlsBase := 0#64 } zigPrintfCore_l2 ab post post
    (fun o _ => onExit o)
    (ext₁ := printfCoreEnvCtx symAddr sc vaListCfgEmpty)
    (ext₂ := printfCoreFpEnvCtx symAddr sc vc) rfl ?_ (fun _ _ _ h => h) blk args
  intro s cc spec h
  unfold printfCoreEnvCtx at h
  rcases h with ⟨rfl, rfl, p, rfl⟩ | h
  · exact printfCoreFpEnvCtx_calls_strnlen symAddr sc vc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  rcases h with ⟨rfl, rfl, p, rfl⟩ | h
  · exact printfCoreFpEnvCtx_calls_pad symAddr sc vc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  rcases h with ⟨rfl, rfl, p, rfl⟩ | h
  · exfalso; have := p.hIdx; simp [vaListCfgEmpty, VaListCfg.allSlots] at this
  rcases h with ⟨rfl, rfl, p, rfl⟩ | h
  · exact printfCoreFpEnvCtx_calls_fwritex symAddr sc vc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  exact False.elim h

/-- Lift any `CorePass1WpBlk` proof directly into `CoreFpWpBlk`. -/
theorem coreFpWpBlk_of_corePass1WpBlk
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {blk : BlockId} {args : List Val} :
    CorePass1WpBlk onExit symAddr ab post blk args ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post blk args :=
  wpBlockTerm_envCtx_mono printfCoreProg { tlsBase := 0#64 } zigPrintfCore_l2 ab post post
    (fun o _ => onExit o)
    (ext₁ := printfCorePass1EnvCtx symAddr)
    (ext₂ := printfCoreFpEnvCtx symAddr sc vc) rfl
    (fun _ _ _ h => False.elim h) (fun _ _ _ h => h) blk args

/-- Combined persistent `.rodata` ownership for all integer and float paths of `printf_core`,
    indexed abstractly by `symAddr` (including `sym 11 = sym 10 + 1` and `sym 12 = sym 10 + 3`). -/
@[expose] def printfCoreFpRodataMem (symAddr : SymId → BitVec 64) : SepProp :=
  ⌜symAddr symFloatPrefix1 = symAddr symFloatPrefix0 + 1#64 ∧
    symAddr symFloatPrefix3 = symAddr symFloatPrefix0 + 3#64⌝ ∗
  printfCoreRodataMem symAddr ∗
  ptsTo (symAddr symFloatPrefix0) .discarded zigFloatPrefixStrAtom.bytes ∗
  ptsTo (symAddr symInfLower) .discarded zigInfLowerStrAtom.bytes ∗
  ptsTo (symAddr symInfUpper) .discarded zigInfUpperStrAtom.bytes ∗
  ptsTo (symAddr symNanLower) .discarded zigNanLowerStrAtom.bytes ∗
  ptsTo (symAddr symNanUpper) .discarded zigNanUpperStrAtom.bytes ∗
  ptsTo (symAddr symDotStr) .discarded zigDotStrAtom.bytes

instance instSepPersistentPrintfCoreFpRodataMem (symAddr : SymId → BitVec 64) :
    SepPersistent (printfCoreFpRodataMem symAddr) := by
  unfold printfCoreFpRodataMem; infer_instance

/-- Extract persistent `printfCoreFpRodataMem (printfCoreSymAddr pl)` from
    `ZigSnprintfCtx pl ∗ ZigSnprintfFloatRodataCtx pl`. -/
theorem printfCoreFpRodataMem_of_ctx (pl : LinkPlacement) :
    (ZigSnprintfCtx pl ∗ ZigSnprintfFloatRodataCtx pl) ⊢
      printfCoreFpRodataMem (printfCoreSymAddr pl) := by
  unfold printfCoreFpRodataMem
  refine pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
  refine sepConj_mono (zigSnprintfCtx_to_printfCoreRodataMem pl) ?_
  have h := printfCoreFloatRodataMem_of_ctx pl
  unfold printfCoreFloatRodataMem at h
  exact Entails.trans h (by sep_perm)

/-! ## 5. `ptsToU32Array` Spatial `u32` Array Helpers -/

/-- Contiguous little-endian `u32` array ownership at `base` with fraction `dq`. -/
@[expose] def ptsToU32Array (base : BitVec 64) (dq : Dfrac) : List (BitVec 32) → SepProp
  | [] => emp
  | w :: ws => ptsToU32 base dq w ∗ ptsToU32Array (base + 4#64) dq ws

@[simp] theorem ptsToU32Array_nil (base : BitVec 64) (dq : Dfrac) :
    ptsToU32Array base dq [] = emp := rfl

@[simp] theorem ptsToU32Array_cons (base : BitVec 64) (dq : Dfrac) (w : BitVec 32)
    (ws : List (BitVec 32)) :
    ptsToU32Array base dq (w :: ws) = (ptsToU32 base dq w ∗ ptsToU32Array (base + 4#64) dq ws) := rfl

theorem ptsToU32Array_singleton (base : BitVec 64) (dq : Dfrac) (w : BitVec 32) :
    ptsToU32Array base dq [w] = ptsToU32 base dq w := by
  simp [ptsToU32Array, sepConj_emp]

private theorem bv64_add_mul4_step (base : BitVec 64) (n : Nat) :
    (base + 4#64) + BitVec.ofNat 64 (4 * n) = base + BitVec.ofNat 64 (4 * (n + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_add_mul4_add (base : BitVec 64) (m n : Nat) :
    (base + BitVec.ofNat 64 (4 * m)) + BitVec.ofNat 64 (4 * n) =
      base + BitVec.ofNat 64 (4 * (m + n)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_add]
  rw [← Nat.add_mod]

theorem ptsToU32Array_append (base : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 32)) :
    ptsToU32Array base dq (xs ++ ys) =
      (ptsToU32Array base dq xs ∗ ptsToU32Array (base + BitVec.ofNat 64 (4 * xs.length)) dq ys) := by
  induction xs generalizing base with
  | nil => simp [ptsToU32Array, emp_sepConj]
  | cons w ws ih =>
    simp only [List.cons_append, ptsToU32Array, List.length_cons]
    rw [ih (base + 4#64), bv64_add_mul4_step, sepConj_assoc]

theorem ptsToU32Array_snoc (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 32)) (w : BitVec 32) :
    ptsToU32Array base dq (xs ++ [w]) =
      (ptsToU32Array base dq xs ∗ ptsToU32 (base + BitVec.ofNat 64 (4 * xs.length)) dq w) := by
  rw [ptsToU32Array_append, ptsToU32Array_singleton]

theorem ptsToU32Array_split_at (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 32))
    (k : Nat) (hk : k ≤ xs.length) :
    ptsToU32Array base dq xs =
      (ptsToU32Array base dq (xs.take k) ∗
       ptsToU32Array (base + BitVec.ofNat 64 (4 * k)) dq (xs.drop k)) := by
  have h := ptsToU32Array_append base dq (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at h
  exact h

theorem ptsToU32Array_split_elem (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 32))
    (i : Nat) (hi : i < xs.length) :
    ptsToU32Array base dq xs =
      (ptsToU32Array base dq (xs.take i) ∗
       ptsToU32 (base + BitVec.ofNat 64 (4 * i)) dq (xs[i]'hi) ∗
       ptsToU32Array (base + BitVec.ofNat 64 (4 * (i + 1))) dq (xs.drop (i + 1))) := by
  rw [ptsToU32Array_split_at base dq xs i (Nat.le_of_lt hi)]
  have hDrop : xs.drop i = (xs[i]'hi) :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hDrop, ptsToU32Array_cons, bv64_add_mul4_add base i 1]

private theorem list_set_eq_take_cons_drop {α : Type _} (xs : List α) (i : Nat) (w : α)
    (hi : i < xs.length) :
    xs.set i w = xs.take i ++ w :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.set, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih k (by simpa using hi))

/-- Focus element `i` of `ptsToU32Array`, returning a write-back wand updating `xs.set i w`. -/
theorem ptsToU32Array_focus (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 32))
    (i : Nat) (hi : i < xs.length) :
    ptsToU32Array base dq xs ⊢
      ptsToU32 (base + BitVec.ofNat 64 (4 * i)) dq (xs[i]'hi) ∗
      (∀ₛ w : BitVec 32,
        ptsToU32 (base + BitVec.ofNat 64 (4 * i)) dq w -∗
        ptsToU32Array base dq (xs.set i w)) := by
  rw [ptsToU32Array_split_elem base dq xs i hi]
  refine Entails.trans (by sep_perm :
      (ptsToU32Array base dq (xs.take i) ∗
       ptsToU32 (base + BitVec.ofNat 64 (4 * i)) dq (xs[i]'hi) ∗
       ptsToU32Array (base + BitVec.ofNat 64 (4 * (i + 1))) dq (xs.drop (i + 1))) ⊢
      ptsToU32 (base + BitVec.ofNat 64 (4 * i)) dq (xs[i]'hi) ∗
      (ptsToU32Array base dq (xs.take i) ∗
       ptsToU32Array (base + BitVec.ofNat 64 (4 * (i + 1))) dq (xs.drop (i + 1)))) ?_
  refine sepConj_mono (Entails.refl _) (sepForall_intro fun w => sepImp_intro ?_)
  rw [list_set_eq_take_cons_drop xs i w hi, ptsToU32Array_append, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hi), ptsToU32Array_cons, bv64_add_mul4_add base i 1]
  sep_perm

/-- Downgrade a full-ownership `ptsToU32Array` to `|==> ptsToUninit base (4 * xs.length)`. -/
theorem ptsToU32Array_to_uninit (base : BitVec 64) (xs : List (BitVec 32)) :
    ptsToU32Array base .full xs ⊢ |==> ptsToUninit base (4 * xs.length) := by
  induction xs generalizing base with
  | nil =>
    simp only [ptsToU32Array_nil, List.length_nil, Nat.mul_zero, AtomSep.ptsToUninit_zero]
    exact bupd_intro _
  | cons w ws ih =>
    simp only [ptsToU32Array_cons, List.length_cons]
    refine Entails.trans
      (ProofLib.Arm64.V5.bupd_pair (AtomSep.ptsToU32_to_uninit base w) (ih (base + 4#64)))
      (bupd_mono ?_)
    have hm := AtomSep.ptsToUninit_coalesce_entails (addr1 := base) (addr2 := base + 4#64)
      (m := 4) (n := 4 * ws.length) rfl
    rwa [show 4 + 4 * ws.length = 4 * (ws.length + 1) by omega] at hm

/-- Convert `ptsToUninit base 0` into an empty `ptsToU32Array base .full []`. -/
theorem ptsToU32Array_of_uninit_zero (base : BitVec 64) :
    ptsToUninit base 0 ⊢ ptsToU32Array base .full [] := by
  rw [AtomSep.ptsToUninit_zero, ptsToU32Array_nil]; exact Entails.refl _

/-- Carve the leading 4-byte `u32` slot from `ptsToUninit base (4 * n)` (`1 ≤ n`). -/
theorem ptsToUninit_carve_u32_head (base : BitVec 64) {n : Nat} (hn : 1 ≤ n) :
    ptsToUninit base (4 * n) ⊢
      ptsToUninit base 4 ∗ ptsToUninit (base + 4#64) (4 * (n - 1)) :=
  spatial_ptsToUninit_carve_prefix rfl rfl (by omega) (by omega)

/-- Carve the trailing 4-byte `u32` slot from `ptsToUninit base (4 * n)` (`1 ≤ n`). -/
theorem ptsToUninit_carve_u32_tail (base : BitVec 64) {n : Nat} (hn : 1 ≤ n) :
    ptsToUninit base (4 * n) ⊢
      ptsToUninit base (4 * (n - 1)) ∗ ptsToUninit (base + BitVec.ofNat 64 (4 * (n - 1))) 4 :=
  spatial_ptsToUninit_carve_prefix rfl rfl (by omega) (by omega)

/-! ## 6. Spatial `BigBufOwn` Abstraction over `big[1844]` (`7376` Bytes at `ab 0 + 464`) -/

/-- Exact ownership of musl `fmt_fp`'s `uint32_t big[1844]` buffer (`7376` bytes at `bigBase`):
    - `[0 .. min aIdx rIdx)`: uninitialized prefix
    - `[min aIdx rIdx .. aIdx)`: zeroed prefix (`0#32`) for `%f` rounding when `d < a`
    - `[aIdx .. zIdx)`: active base-`10^9` limbs (`limbs.length = zIdx - aIdx`)
    - If `zIdx = aIdx ∧ aIdx < 1844`: slot `aIdx` holds `0#32` (for `%e` on `±0.0`) and
      `[aIdx + 1 .. 1844)` is uninitialized; otherwise `[zIdx .. 1844)` is uninitialized. -/
@[expose] def BigBufOwn (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) : SepProp :=
  let lo := min aIdx rIdx
  ⌜rIdx ≤ 1844 ∧ aIdx ≤ zIdx ∧ zIdx ≤ 1844 ∧ limbs.length = zIdx - aIdx⌝ ∗
  ptsToUninit bigBase (4 * lo) ∗
  ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * lo)) .full (List.replicate (aIdx - lo) 0#32) ∗
  ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full limbs ∗
  (if zIdx = aIdx ∧ aIdx < 1844 then
    ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full 0#32 ∗
    ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx + 1))) (4 * (1844 - (aIdx + 1)))
   else
    ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx)))

private theorem sep_pull2 {A B C D : SepProp} : (A ∗ B ∗ C ∗ D) ⊢ (B ∗ (A ∗ C ∗ D)) := by sep_perm
private theorem sep_pull3 {A B C D : SepProp} : (A ∗ B ∗ C ∗ D) ⊢ (C ∗ (A ∗ B ∗ D)) := by sep_perm
private theorem sep_pull4 {A B C D : SepProp} : (A ∗ B ∗ C ∗ D) ⊢ (D ∗ (A ∗ B ∗ C)) := by sep_perm
private theorem sep_pull4a {A B C D E : SepProp} : (A ∗ B ∗ C ∗ D ∗ E) ⊢ (D ∗ (A ∗ B ∗ C ∗ E)) := by sep_perm
private theorem sep_pull3a {A B C D E : SepProp} : (A ∗ B ∗ (C ∗ D) ∗ E) ⊢ (C ∗ (A ∗ B ∗ D ∗ E)) := by sep_perm
private theorem sep_pull3b {A B C D E : SepProp} : (A ∗ B ∗ (C ∗ D) ∗ E) ⊢ (D ∗ (A ∗ B ∗ C ∗ E)) := by sep_perm
private theorem sep_pull2b4 {A B C D E : SepProp} : (A ∗ (B ∗ C) ∗ D ∗ E) ⊢ ((C ∗ E) ∗ (A ∗ B ∗ D)) := by sep_perm
private theorem sep_bupd_pull {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h (Entails.refl R)) (bupd_frame_r _ _)

/-- Split `ptsToUninit bigBase 7376` around the initial write slot `initIdx < 1844` (used at
    `initIdx = 0` for `e2 < 0` and `initIdx = 1728` for `e2 ≥ 0`). -/
theorem bigBufOwn_init_split (bigBase : BitVec 64) (initIdx : Nat) (hLt : initIdx < 1844) :
    ptsToUninit bigBase 7376 ⊢
      ptsToUninit bigBase (4 * initIdx) ∗
      ptsToUninit (bigBase + BitVec.ofNat 64 (4 * initIdx)) 4 ∗
      ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (initIdx + 1))) (4 * (1844 - (initIdx + 1))) := by
  refine Entails.trans
    (spatial_ptsToUninit_carve_prefix (baseL := bigBase) (len := 4 * initIdx)
      (remCap := 4 * (1844 - initIdx)) rfl rfl (by omega) (by omega))
    (sepConj_mono (Entails.refl _) ?_)
  have hTail := ptsToUninit_carve_u32_head (bigBase + BitVec.ofNat 64 (4 * initIdx))
    (n := 1844 - initIdx) (by omega)
  have hA : (bigBase + BitVec.ofNat 64 (4 * initIdx)) + 4#64 =
      bigBase + BitVec.ofNat 64 (4 * (initIdx + 1)) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_mul4_add]
  rw [hA, show 1844 - initIdx - 1 = 1844 - (initIdx + 1) by omega] at hTail
  exact hTail

/-- Pack the first limb write at `initIdx < 1844` into `BigBufOwn bigBase initIdx initIdx (initIdx + 1) [w]`. -/
theorem bigBufOwn_init (bigBase : BitVec 64) (initIdx : Nat) (w : BitVec 32)
    (hLt : initIdx < 1844) :
    (ptsToUninit bigBase (4 * initIdx) ∗
     ptsToU32 (bigBase + BitVec.ofNat 64 (4 * initIdx)) .full w ∗
     ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (initIdx + 1))) (4 * (1844 - (initIdx + 1)))) ⊢
    BigBufOwn bigBase initIdx initIdx (initIdx + 1) [w] := by
  unfold BigBufOwn
  have hNe : ¬ (initIdx + 1 = initIdx ∧ initIdx < 1844) := by omega
  simp only [Nat.min_self, Nat.sub_self, List.replicate_zero, ptsToU32Array_nil,
    ptsToU32Array_singleton, hNe, ↓reduceIte]
  refine pure_sepConj_intro_left ⟨by omega, by omega, by omega, by simp⟩ ?_
  sep_perm

/-- Pack a zeroed slot at `initIdx < 1844` into empty `BigBufOwn bigBase initIdx initIdx initIdx []`. -/
theorem bigBufOwn_init_empty (bigBase : BitVec 64) (initIdx : Nat) (hLt : initIdx < 1844) :
    (ptsToUninit bigBase (4 * initIdx) ∗
     ptsToU32 (bigBase + BitVec.ofNat 64 (4 * initIdx)) .full 0#32 ∗
     ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (initIdx + 1))) (4 * (1844 - (initIdx + 1)))) ⊢
    BigBufOwn bigBase initIdx initIdx initIdx [] := by
  unfold BigBufOwn
  simp only [Nat.min_self, Nat.sub_self, List.replicate_zero, ptsToU32Array_nil,
    hLt, and_self, ↓reduceIte]
  refine pure_sepConj_intro_left ⟨by omega, by omega, by omega, by simp⟩ ?_
  sep_perm

/-- Focus active limb `k < limbs.length` (at index `aIdx + k`) with a write-back wand. -/
theorem bigBufOwn_focus_limb (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) (k : Nat) (hk : k < limbs.length) :
    BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full (limbs[k]'hk) ∗
      (∀ₛ w : BitVec 32,
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full w -∗
        BigBufOwn bigBase rIdx aIdx zIdx (limbs.set k w)) := by
  unfold BigBufOwn
  refine pure_sepConj_elim_left fun ⟨hr, ha, hz, hlen⟩ => ?_
  have hF := ptsToU32Array_focus (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full limbs k hk
  rw [bv64_add_mul4_add] at hF
  refine Entails.trans sep_pull3 ?_
  refine Entails.trans (sepConj_mono hF (Entails.refl _)) ?_
  rw [sepConj_assoc]
  refine sepConj_mono (Entails.refl _) (sepForall_intro fun w => sepImp_intro ?_)
  refine Entails.trans (by sep_perm :
      ((∀ₛ w', ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full w' -∗
          ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full (limbs.set k w')) ∗ _) ∗
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full w ⊢
      ((∀ₛ w', ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full w' -∗
          ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full (limbs.set k w')) ∗
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full w) ∗ _) ?_
  refine Entails.trans
    (sepConj_mono (Entails.trans (sepConj_mono (sepForall_elim _ w) (Entails.refl _))
      (sepImp_mp _ _)) (Entails.refl _)) ?_
  refine pure_sepConj_intro_left ⟨hr, ha, hz, by simp [hlen]⟩ ?_
  sep_perm

/-- Read a zero limb `0#32` from the zeroed prefix `[min aIdx rIdx .. aIdx)`. -/
theorem bigBufOwn_focus_zero_prefix (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) (i : Nat) (hLo : min aIdx rIdx ≤ i) (hHi : i < aIdx) :
    BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full 0#32 ∗
      (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full 0#32 -∗
        BigBufOwn bigBase rIdx aIdx zIdx limbs) := by
  unfold BigBufOwn
  refine pure_sepConj_elim_left fun hP => ?_
  let lo := min aIdx rIdx
  let k := i - lo
  have hk : k < (List.replicate (aIdx - lo) 0#32).length := by simp [k, lo]; omega
  have hF := ptsToU32Array_focus (bigBase + BitVec.ofNat 64 (4 * lo)) .full
    (List.replicate (aIdx - lo) 0#32) k hk
  have hIdx : lo + k = i := by omega
  have hElem : (List.replicate (aIdx - lo) 0#32)[k]'hk = 0#32 := by simp
  have hSet : (List.replicate (aIdx - lo) 0#32).set k 0#32 = List.replicate (aIdx - lo) 0#32 := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    by_cases heq : j = k <;> simp [heq]
  rw [bv64_add_mul4_add, hIdx, hElem] at hF
  refine Entails.trans sep_pull2 ?_
  refine Entails.trans (sepConj_mono hF (Entails.refl _)) ?_
  rw [sepConj_assoc]
  refine sepConj_mono (Entails.refl _) (sepImp_intro ?_)
  refine Entails.trans (by sep_perm :
      ((∀ₛ w', ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full w' -∗
          ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * lo)) .full
            ((List.replicate (aIdx - lo) 0#32).set k w')) ∗ _) ∗
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full 0#32 ⊢
      ((∀ₛ w', ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full w' -∗
          ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * lo)) .full
            ((List.replicate (aIdx - lo) 0#32).set k w')) ∗
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full 0#32) ∗ _) ?_
  refine Entails.trans
    (sepConj_mono (Entails.trans (sepConj_mono (sepForall_elim _ 0#32) (Entails.refl _))
      (sepImp_mp _ _)) (Entails.refl _)) ?_
  rw [hSet]
  refine pure_sepConj_intro_left hP ?_
  sep_perm

/-- Read the sentinel `0#32` at slot `aIdx` when `zIdx = aIdx ∧ aIdx < 1844` (`%e` on `±0.0`). -/
theorem bigBufOwn_read_zero_at_empty (bigBase : BitVec 64) (rIdx aIdx : Nat)
    (hLt : aIdx < 1844) :
    BigBufOwn bigBase rIdx aIdx aIdx [] ⊢
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full 0#32 ∗
      (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full 0#32 -∗
        BigBufOwn bigBase rIdx aIdx aIdx []) := by
  unfold BigBufOwn
  simp only [hLt, and_self, ↓reduceIte]
  refine pure_sepConj_elim_left fun hP => ?_
  refine Entails.trans sep_pull4a ?_
  refine sepConj_mono (Entails.refl _) (sepImp_intro ?_)
  refine pure_sepConj_intro_left hP ?_
  sep_perm

/-- Append one limb at `zIdx` (`z++`) when `aIdx < zIdx < 1844` (no `|==>` needed). -/
theorem bigBufOwn_push_back_ne (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) (hNe : aIdx < zIdx) (hLt : zIdx < 1844) :
    BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢
      ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) 4 ∗
      (∀ₛ w : BitVec 32,
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * zIdx)) .full w -∗
        BigBufOwn bigBase rIdx aIdx (zIdx + 1) (limbs ++ [w])) := by
  unfold BigBufOwn
  have h1 : ¬ (zIdx = aIdx ∧ aIdx < 1844) := by omega
  have h2 : ¬ (zIdx + 1 = aIdx ∧ aIdx < 1844) := by omega
  simp only [h1, h2, ↓reduceIte]
  refine pure_sepConj_elim_left fun ⟨hr, ha, hz, hlen⟩ => ?_
  have hCarve := ptsToUninit_carve_u32_head (bigBase + BitVec.ofNat 64 (4 * zIdx))
    (n := 1844 - zIdx) (by omega)
  have hA : (bigBase + BitVec.ofNat 64 (4 * zIdx)) + 4#64 =
      bigBase + BitVec.ofNat 64 (4 * (zIdx + 1)) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_mul4_add]
  rw [hA, show 1844 - zIdx - 1 = 1844 - (zIdx + 1) by omega] at hCarve
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) hCarve))) ?_
  refine Entails.trans sep_pull4a ?_
  refine sepConj_mono (Entails.refl _) (sepForall_intro fun w => sepImp_intro ?_)
  refine pure_sepConj_intro_left ⟨hr, by omega, by omega, by simp [hlen]; omega⟩ ?_
  rw [ptsToU32Array_snoc, bv64_add_mul4_add, show aIdx + limbs.length = zIdx by omega]
  sep_perm

/-- General `z++` push-back (`zIdx < 1844`, handling both `zIdx = aIdx` and `aIdx < zIdx`). -/
theorem bigBufOwn_push_back (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) (hLt : zIdx < 1844) :
    BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢
      |==> (ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) 4 ∗
        (∀ₛ w : BitVec 32,
          ptsToU32 (bigBase + BitVec.ofNat 64 (4 * zIdx)) .full w -∗
          BigBufOwn bigBase rIdx aIdx (zIdx + 1) (limbs ++ [w]))) := by
  by_cases heq : zIdx = aIdx
  · subst heq
    unfold BigBufOwn
    have h2 : ¬ (zIdx + 1 = zIdx) := by omega
    simp only [hLt, and_self, h2, false_and, ↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨hr, ha, hz, hlen⟩ => ?_
    have hNil : limbs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hNil
    have hDown := AtomSep.ptsToU32_to_uninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) 0#32
    refine Entails.trans sep_pull4a ?_
    refine Entails.trans (sep_bupd_pull hDown) (bupd_mono ?_)
    refine sepConj_mono (Entails.refl _) (sepForall_intro fun w => sepImp_intro ?_)
    refine pure_sepConj_intro_left ⟨hr, by omega, by omega, by simp⟩ ?_
    simp only [List.nil_append, ptsToU32Array_singleton, ptsToU32Array_nil]
    sep_perm
  · unfold BigBufOwn
    refine pure_sepConj_elim_left fun ⟨hr, ha, hz, hlen⟩ => ?_
    have hLtA : aIdx < zIdx := by omega
    refine Entails.trans ?_ (bupd_intro _)
    have hBack := bigBufOwn_push_back_ne bigBase rIdx aIdx zIdx limbs hLtA hLt
    unfold BigBufOwn at hBack
    exact Entails.trans (pure_sepConj_intro_left ⟨hr, ha, hz, hlen⟩ (Entails.refl _)) hBack

/-- Prepend one limb at `aIdx - 1` (`--a`) when `0 < aIdx ≤ rIdx` and `aIdx < zIdx` (no `|==>`). -/
theorem bigBufOwn_push_front_lt (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) (hPos : 0 < aIdx) (hLeR : aIdx ≤ rIdx) (hLtZ : aIdx < zIdx) :
    BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢
      ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) 4 ∗
      (∀ₛ w : BitVec 32,
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) .full w -∗
        BigBufOwn bigBase rIdx (aIdx - 1) zIdx (w :: limbs)) := by
  unfold BigBufOwn
  have h1 : ¬ (zIdx = aIdx ∧ aIdx < 1844) := by omega
  have h2 : ¬ (zIdx = aIdx - 1 ∧ aIdx - 1 < 1844) := by omega
  have hMin1 : min aIdx rIdx = aIdx := Nat.min_eq_left hLeR
  have hMin2 : min (aIdx - 1) rIdx = aIdx - 1 := Nat.min_eq_left (by omega)
  simp only [h1, h2, hMin1, hMin2, Nat.sub_self, List.replicate_zero, ptsToU32Array_nil, ↓reduceIte]
  refine pure_sepConj_elim_left fun ⟨hr, ha, hz, hlen⟩ => ?_
  have hCarve := ptsToUninit_carve_u32_tail bigBase (n := aIdx) (by omega)
  refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm :
      ((ptsToUninit bigBase (4 * (aIdx - 1)) ∗ ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) 4) ∗ _) ⊢
      ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) 4 ∗ (ptsToUninit bigBase (4 * (aIdx - 1)) ∗ _)) ?_
  refine sepConj_mono (Entails.refl _) (sepForall_intro fun w => sepImp_intro ?_)
  refine pure_sepConj_intro_left ⟨hr, by omega, hz, by simp [hlen]; omega⟩ ?_
  have hStep : (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) + 4#64 =
      bigBase + BitVec.ofNat 64 (4 * aIdx) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_mul4_add,
      show aIdx - 1 + 1 = aIdx by omega]
  simp only [ptsToU32Array_cons, hStep]
  sep_perm

/-- General `--a` push-front (`0 < aIdx`), handling `aIdx ≤ rIdx`, `rIdx < aIdx`, and `zIdx = aIdx`. -/
theorem bigBufOwn_push_front (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) (hPos : 0 < aIdx) :
    BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢
      |==> (ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) 4 ∗
        (∀ₛ w : BitVec 32,
          ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) .full w -∗
          BigBufOwn bigBase rIdx (aIdx - 1) zIdx (w :: limbs))) := by
  unfold BigBufOwn
  refine pure_sepConj_elim_left fun ⟨hr, ha, hz, hlen⟩ => ?_
  have hTail :
      (if zIdx = aIdx ∧ aIdx < 1844 then
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full 0#32 ∗
        ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx + 1))) (4 * (1844 - (aIdx + 1)))
       else
        ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx))) ⊢
      |==> ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx)) := by
    split
    · rename_i h
      obtain ⟨rfl, hLt⟩ := h
      refine Entails.trans (sep_bupd_pull (AtomSep.ptsToU32_to_uninit _ _)) (bupd_mono ?_)
      have hA : (bigBase + BitVec.ofNat 64 (4 * zIdx)) + 4#64 =
          bigBase + BitVec.ofNat 64 (4 * (zIdx + 1)) := by
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_mul4_add]
      have hm := AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4 * (1844 - (zIdx + 1))) hA
      rwa [show 4 + 4 * (1844 - (zIdx + 1)) = 4 * (1844 - zIdx) by omega] at hm
    · exact bupd_intro _
  have h2 : ¬ (zIdx = aIdx - 1 ∧ aIdx - 1 < 1844) := by omega
  have hStep : (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) + 4#64 =
      bigBase + BitVec.ofNat 64 (4 * aIdx) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_mul4_add,
      show aIdx - 1 + 1 = aIdx by omega]
  by_cases hLeR : aIdx ≤ rIdx
  · have hMin1 : min aIdx rIdx = aIdx := Nat.min_eq_left hLeR
    have hMin2 : min (aIdx - 1) rIdx = aIdx - 1 := Nat.min_eq_left (by omega)
    simp only [hMin1, hMin2, Nat.sub_self, List.replicate_zero, ptsToU32Array_nil, h2, ↓reduceIte]
    have hCarve := ptsToUninit_carve_u32_tail bigBase (n := aIdx) (by omega)
    refine Entails.trans sep_pull4 ?_
    refine Entails.trans (sep_bupd_pull hTail) (bupd_mono ?_)
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hCarve (Entails.refl _))) ?_
    refine Entails.trans (by sep_perm :
        _ ∗ ((ptsToUninit bigBase (4 * (aIdx - 1)) ∗ ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) 4) ∗ _) ⊢
        ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) 4 ∗ _) ?_
    refine sepConj_mono (Entails.refl _) (sepForall_intro fun w => sepImp_intro ?_)
    refine pure_sepConj_intro_left ⟨hr, by omega, hz, by simp [hlen]; omega⟩ ?_
    simp only [ptsToU32Array_cons, hStep]
    sep_perm
  · have hMin1 : min aIdx rIdx = rIdx := Nat.min_eq_right (by omega)
    have hMin2 : min (aIdx - 1) rIdx = rIdx := Nat.min_eq_right (by omega)
    simp only [hMin1, hMin2, h2, ↓reduceIte]
    have hRep : List.replicate (aIdx - rIdx) 0#32 = List.replicate (aIdx - 1 - rIdx) 0#32 ++ [0#32] := by
      rw [← List.replicate_succ', show aIdx - 1 - rIdx + 1 = aIdx - rIdx by omega]
    rw [hRep, ptsToU32Array_snoc, List.length_replicate, bv64_add_mul4_add,
      show rIdx + (aIdx - 1 - rIdx) = aIdx - 1 by omega]
    have hDown := AtomSep.ptsToU32_to_uninit (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) 0#32
    refine Entails.trans sep_pull2b4 ?_
    refine Entails.trans (sep_bupd_pull (ProofLib.Arm64.V5.bupd_pair hDown hTail)) (bupd_mono ?_)
    rw [sepConj_assoc]
    refine sepConj_mono (Entails.refl _) (sepForall_intro fun w => sepImp_intro ?_)
    refine pure_sepConj_intro_left ⟨hr, by omega, hz, by simp [hlen]; omega⟩ ?_
    simp only [ptsToU32Array_cons, hStep]
    sep_perm

/-- Advance `a++` when the leading limb is `0#32` and `rest ≠ []` (`aIdx + 1 < zIdx`), preserving
    the zeroed prefix `[min (aIdx + 1) rIdx .. aIdx + 1)` when `rIdx ≤ aIdx`. -/
theorem bigBufOwn_pop_front_zero (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (rest : List (BitVec 32)) (hRest : rest ≠ []) :
    BigBufOwn bigBase rIdx aIdx zIdx (0#32 :: rest) ⊢
      |==> BigBufOwn bigBase rIdx (aIdx + 1) zIdx rest := by
  unfold BigBufOwn
  refine pure_sepConj_elim_left fun ⟨hr, ha, hz, hlen⟩ => ?_
  have hRestPos : 0 < rest.length := List.length_pos_iff.mpr hRest
  simp only [List.length_cons] at hlen
  have h1 : ¬ (zIdx = aIdx ∧ aIdx < 1844) := by omega
  have h2 : ¬ (zIdx = aIdx + 1 ∧ aIdx + 1 < 1844) := by omega
  simp only [h1, h2, ↓reduceIte, ptsToU32Array_cons]
  have hStep : (bigBase + BitVec.ofNat 64 (4 * aIdx)) + 4#64 =
      bigBase + BitVec.ofNat 64 (4 * (aIdx + 1)) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_mul4_add]
  rw [hStep]
  by_cases hLtR : aIdx < rIdx
  · have hMin1 : min aIdx rIdx = aIdx := Nat.min_eq_left (by omega)
    have hMin2 : min (aIdx + 1) rIdx = aIdx + 1 := Nat.min_eq_left (by omega)
    simp only [hMin1, hMin2, Nat.sub_self, List.replicate_zero, ptsToU32Array_nil]
    have hDown := AtomSep.ptsToU32_to_uninit (bigBase + BitVec.ofNat 64 (4 * aIdx)) 0#32
    refine Entails.trans sep_pull3a ?_
    refine Entails.trans (sep_bupd_pull hDown) (bupd_mono ?_)
    refine pure_sepConj_intro_left ⟨hr, by omega, hz, by omega⟩ ?_
    have hm := AtomSep.ptsToUninit_coalesce_entails (addr1 := bigBase)
      (addr2 := bigBase + BitVec.ofNat 64 (4 * aIdx)) (m := 4 * aIdx) (n := 4) rfl
    rw [show 4 * aIdx + 4 = 4 * (aIdx + 1) by omega] at hm
    refine Entails.trans (by sep_perm :
        ptsToUninit (bigBase + BitVec.ofNat 64 (4 * aIdx)) 4 ∗ (ptsToUninit bigBase (4 * aIdx) ∗ _) ⊢
        (ptsToUninit bigBase (4 * aIdx) ∗ ptsToUninit (bigBase + BitVec.ofNat 64 (4 * aIdx)) 4) ∗ _) ?_
    exact sepConj_mono hm (by sep_perm)
  · have hMin1 : min aIdx rIdx = rIdx := Nat.min_eq_right (by omega)
    have hMin2 : min (aIdx + 1) rIdx = rIdx := Nat.min_eq_right (by omega)
    simp only [hMin1, hMin2]
    refine Entails.trans ?_ (bupd_intro _)
    refine pure_sepConj_intro_left ⟨hr, by omega, hz, by omega⟩ ?_
    have hRep : List.replicate (aIdx + 1 - rIdx) 0#32 = List.replicate (aIdx - rIdx) 0#32 ++ [0#32] := by
      rw [← List.replicate_succ', show aIdx - rIdx + 1 = aIdx + 1 - rIdx by omega]
    rw [hRep, ptsToU32Array_snoc, List.length_replicate, bv64_add_mul4_add,
      show rIdx + (aIdx - rIdx) = aIdx by omega]
    sep_perm

/-- Pop a trailing `0#32` limb (`z--`), handling both `rest = []` (leaving the `0#32` sentinel at
    `aIdx`) and `rest ≠ []`. -/
theorem bigBufOwn_pop_back_zero (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (rest : List (BitVec 32)) :
    BigBufOwn bigBase rIdx aIdx zIdx (rest ++ [0#32]) ⊢
      |==> BigBufOwn bigBase rIdx aIdx (zIdx - 1) rest := by
  unfold BigBufOwn
  refine pure_sepConj_elim_left fun ⟨hr, ha, hz, hlen⟩ => ?_
  simp only [List.length_append, List.length_singleton] at hlen
  have h1 : ¬ (zIdx = aIdx ∧ aIdx < 1844) := by omega
  simp only [h1, ↓reduceIte]
  rw [ptsToU32Array_snoc, bv64_add_mul4_add, show aIdx + rest.length = zIdx - 1 by omega]
  cases rest with
  | nil =>
    simp only [List.length_nil, Nat.zero_add] at hlen
    have hZ : zIdx - 1 = aIdx := by omega
    have hZ1 : aIdx + 1 = zIdx := by omega
    have hLt : aIdx < 1844 := by omega
    simp only [hZ, hLt, and_self, ↓reduceIte, hZ1]
    refine Entails.trans ?_ (bupd_intro _)
    refine pure_sepConj_intro_left ⟨hr, by omega, by omega, by simp⟩ ?_
    sep_perm
  | cons x xs =>
    have h2 : ¬ (zIdx - 1 = aIdx ∧ aIdx < 1844) := by simp at hlen; omega
    simp only [h2, ↓reduceIte]
    have hDown := AtomSep.ptsToU32_to_uninit (bigBase + BitVec.ofNat 64 (4 * (zIdx - 1))) 0#32
    refine Entails.trans sep_pull3b ?_
    refine Entails.trans (sep_bupd_pull hDown) (bupd_mono ?_)
    refine pure_sepConj_intro_left ⟨hr, by omega, by omega, by simp at hlen ⊢; omega⟩ ?_
    have hA : (bigBase + BitVec.ofNat 64 (4 * (zIdx - 1))) + 4#64 =
        bigBase + BitVec.ofNat 64 (4 * zIdx) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_mul4_add,
        show zIdx - 1 + 1 = zIdx by omega]
    have hm := AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4 * (1844 - zIdx)) hA
    rw [show 4 + 4 * (1844 - zIdx) = 4 * (1844 - (zIdx - 1)) by omega] at hm
    refine Entails.trans (by sep_perm :
        ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (zIdx - 1))) 4 ∗
          (ptsToUninit bigBase (4 * min aIdx rIdx) ∗
           ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * min aIdx rIdx)) .full (List.replicate (aIdx - min aIdx rIdx) 0#32) ∗
           ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full (x :: xs) ∗
           ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx))) ⊢
        ptsToUninit bigBase (4 * min aIdx rIdx) ∗
        ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * min aIdx rIdx)) .full (List.replicate (aIdx - min aIdx rIdx) 0#32) ∗
        ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full (x :: xs) ∗
        (ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (zIdx - 1))) 4 ∗
         ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx)))) ?_
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) hm))

/-- Pop any trailing limb (`z--`) when `rest ≠ []`. -/
theorem bigBufOwn_pop_back (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (rest : List (BitVec 32)) (w : BitVec 32) (hRest : rest ≠ []) :
    BigBufOwn bigBase rIdx aIdx zIdx (rest ++ [w]) ⊢
      |==> BigBufOwn bigBase rIdx aIdx (zIdx - 1) rest := by
  unfold BigBufOwn
  refine pure_sepConj_elim_left fun ⟨hr, ha, hz, hlen⟩ => ?_
  have hRestPos : 0 < rest.length := List.length_pos_iff.mpr hRest
  simp only [List.length_append, List.length_singleton] at hlen
  have h1 : ¬ (zIdx = aIdx ∧ aIdx < 1844) := by omega
  have h2 : ¬ (zIdx - 1 = aIdx ∧ aIdx < 1844) := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [ptsToU32Array_snoc, bv64_add_mul4_add, show aIdx + rest.length = zIdx - 1 by omega]
  have hDown := AtomSep.ptsToU32_to_uninit (bigBase + BitVec.ofNat 64 (4 * (zIdx - 1))) w
  refine Entails.trans sep_pull3b ?_
  refine Entails.trans (sep_bupd_pull hDown) (bupd_mono ?_)
  refine pure_sepConj_intro_left ⟨hr, by omega, by omega, by omega⟩ ?_
  have hA : (bigBase + BitVec.ofNat 64 (4 * (zIdx - 1))) + 4#64 =
      bigBase + BitVec.ofNat 64 (4 * zIdx) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_mul4_add,
      show zIdx - 1 + 1 = zIdx by omega]
  have hm := AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4 * (1844 - zIdx)) hA
  rw [show 4 + 4 * (1844 - zIdx) = 4 * (1844 - (zIdx - 1)) by omega] at hm
  refine Entails.trans (by sep_perm :
      ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (zIdx - 1))) 4 ∗
        (ptsToUninit bigBase (4 * min aIdx rIdx) ∗
         ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * min aIdx rIdx)) .full (List.replicate (aIdx - min aIdx rIdx) 0#32) ∗
         ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full rest ∗
         ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx))) ⊢
      ptsToUninit bigBase (4 * min aIdx rIdx) ∗
      ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * min aIdx rIdx)) .full (List.replicate (aIdx - min aIdx rIdx) 0#32) ∗
      ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full rest ∗
      (ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (zIdx - 1))) 4 ∗
       ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx)))) ?_
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) hm))

/-- Truncate active limbs to `zNew` (`aIdx < zNew ≤ zIdx`), reclaiming `[zNew .. zIdx)`. -/
theorem bigBufOwn_truncate (bigBase : BitVec 64) (rIdx aIdx zIdx zNew : Nat)
    (limbs : List (BitVec 32)) (hLo : aIdx < zNew) (hHi : zNew ≤ zIdx) :
    BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢
      |==> BigBufOwn bigBase rIdx aIdx zNew (limbs.take (zNew - aIdx)) := by
  unfold BigBufOwn
  refine pure_sepConj_elim_left fun ⟨hr, ha, hz, hlen⟩ => ?_
  have h1 : ¬ (zIdx = aIdx ∧ aIdx < 1844) := by omega
  have h2 : ¬ (zNew = aIdx ∧ aIdx < 1844) := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [ptsToU32Array_split_at (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full limbs (zNew - aIdx) (by omega),
    bv64_add_mul4_add, show aIdx + (zNew - aIdx) = zNew by omega]
  have hDown := ptsToU32Array_to_uninit (bigBase + BitVec.ofNat 64 (4 * zNew)) (limbs.drop (zNew - aIdx))
  rw [List.length_drop, hlen, show zIdx - aIdx - (zNew - aIdx) = zIdx - zNew by omega] at hDown
  refine Entails.trans sep_pull3b ?_
  refine Entails.trans (sep_bupd_pull hDown) (bupd_mono ?_)
  refine pure_sepConj_intro_left ⟨hr, by omega, by omega, by simp [List.length_take, hlen]; omega⟩ ?_
  have hA : (bigBase + BitVec.ofNat 64 (4 * zNew)) + BitVec.ofNat 64 (4 * (zIdx - zNew)) =
      bigBase + BitVec.ofNat 64 (4 * zIdx) := by
    rw [bv64_add_mul4_add, show zNew + (zIdx - zNew) = zIdx by omega]
  have hm := AtomSep.ptsToUninit_coalesce_entails (m := 4 * (zIdx - zNew)) (n := 4 * (1844 - zIdx)) hA
  rw [show 4 * (zIdx - zNew) + 4 * (1844 - zIdx) = 4 * (1844 - zNew) by omega] at hm
  refine Entails.trans (by sep_perm :
      ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zNew)) (4 * (zIdx - zNew)) ∗
        (ptsToUninit bigBase (4 * min aIdx rIdx) ∗
         ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * min aIdx rIdx)) .full (List.replicate (aIdx - min aIdx rIdx) 0#32) ∗
         ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full (limbs.take (zNew - aIdx)) ∗
         ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx))) ⊢
      ptsToUninit bigBase (4 * min aIdx rIdx) ∗
      ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * min aIdx rIdx)) .full (List.replicate (aIdx - min aIdx rIdx) 0#32) ∗
      ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full (limbs.take (zNew - aIdx)) ∗
      (ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zNew)) (4 * (zIdx - zNew)) ∗
       ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx)))) ?_
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) hm))

/-- Reclaim `BigBufOwn` back into `|==> ptsToUninit bigBase 7376`. -/
theorem bigBufOwn_reclaim (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) :
    BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢ |==> ptsToUninit bigBase 7376 := by
  unfold BigBufOwn
  refine pure_sepConj_elim_left fun ⟨hr, ha, hz, hlen⟩ => ?_
  let lo := min aIdx rIdx
  have hLoLeA : lo ≤ aIdx := Nat.min_le_left _ _
  have hRep := ptsToU32Array_to_uninit (bigBase + BitVec.ofNat 64 (4 * lo)) (List.replicate (aIdx - lo) 0#32)
  rw [List.length_replicate] at hRep
  have hLimbs := ptsToU32Array_to_uninit (bigBase + BitVec.ofNat 64 (4 * aIdx)) limbs
  rw [hlen] at hLimbs
  have hTail :
      (if zIdx = aIdx ∧ aIdx < 1844 then
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full 0#32 ∗
        ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx + 1))) (4 * (1844 - (aIdx + 1)))
       else
        ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx))) ⊢
      |==> ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx)) := by
    split
    · rename_i h
      obtain ⟨rfl, hLt⟩ := h
      refine Entails.trans (sep_bupd_pull (AtomSep.ptsToU32_to_uninit _ _)) (bupd_mono ?_)
      have hA : (bigBase + BitVec.ofNat 64 (4 * zIdx)) + 4#64 =
          bigBase + BitVec.ofNat 64 (4 * (zIdx + 1)) := by
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_mul4_add]
      have hm := AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4 * (1844 - (zIdx + 1))) hA
      rwa [show 4 + 4 * (1844 - (zIdx + 1)) = 4 * (1844 - zIdx) by omega] at hm
    · exact bupd_intro _
  refine Entails.trans
    (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
      (ProofLib.Arm64.V5.bupd_pair hRep (ProofLib.Arm64.V5.bupd_pair hLimbs hTail)))
    (bupd_mono ?_)
  have hm3 : (ptsToUninit (bigBase + BitVec.ofNat 64 (4 * aIdx)) (4 * (zIdx - aIdx)) ∗
              ptsToUninit (bigBase + BitVec.ofNat 64 (4 * zIdx)) (4 * (1844 - zIdx))) ⊢
             ptsToUninit (bigBase + BitVec.ofNat 64 (4 * aIdx)) (4 * (1844 - aIdx)) := by
    have hA : (bigBase + BitVec.ofNat 64 (4 * aIdx)) + BitVec.ofNat 64 (4 * (zIdx - aIdx)) =
        bigBase + BitVec.ofNat 64 (4 * zIdx) := by
      rw [bv64_add_mul4_add, show aIdx + (zIdx - aIdx) = zIdx by omega]
    have hm := AtomSep.ptsToUninit_coalesce_entails (m := 4 * (zIdx - aIdx)) (n := 4 * (1844 - zIdx)) hA
    rwa [show 4 * (zIdx - aIdx) + 4 * (1844 - zIdx) = 4 * (1844 - aIdx) by omega] at hm
  have hm2 : (ptsToUninit (bigBase + BitVec.ofNat 64 (4 * lo)) (4 * (aIdx - lo)) ∗
              ptsToUninit (bigBase + BitVec.ofNat 64 (4 * aIdx)) (4 * (1844 - aIdx))) ⊢
             ptsToUninit (bigBase + BitVec.ofNat 64 (4 * lo)) (4 * (1844 - lo)) := by
    have hA : (bigBase + BitVec.ofNat 64 (4 * lo)) + BitVec.ofNat 64 (4 * (aIdx - lo)) =
        bigBase + BitVec.ofNat 64 (4 * aIdx) := by
      rw [bv64_add_mul4_add, show lo + (aIdx - lo) = aIdx by omega]
    have hm := AtomSep.ptsToUninit_coalesce_entails (m := 4 * (aIdx - lo)) (n := 4 * (1844 - aIdx)) hA
    rwa [show 4 * (aIdx - lo) + 4 * (1844 - aIdx) = 4 * (1844 - lo) by omega] at hm
  have hm1 : (ptsToUninit bigBase (4 * lo) ∗
              ptsToUninit (bigBase + BitVec.ofNat 64 (4 * lo)) (4 * (1844 - lo))) ⊢
             ptsToUninit bigBase 7376 := by
    have hm := AtomSep.ptsToUninit_coalesce_entails (addr1 := bigBase)
      (addr2 := bigBase + BitVec.ofNat 64 (4 * lo)) (m := 4 * lo) (n := 4 * (1844 - lo)) rfl
    rwa [show 4 * lo + 4 * (1844 - lo) = 7376 by omega] at hm
  exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hm3))
    (Entails.trans (sepConj_mono (Entails.refl _) hm2) hm1)

/-! ## 7. Float Frame Split & Reclaim (`FloatPrologueConst`, `FloatFrameActive`) -/

/-- Read-only prologue constants and untouched padding inside `CoreFrameDead` that `fmt_fp` reads
    without mutating (`+136..+288`: `big - 0x10000`, `cst16Off{30,20,10,0}`, `10^9`, `buf`/`ebuf`
    end pointers, `nlTypeAddr`, `nlArgAddr`). -/
@[expose] def FloatPrologueConst (ab : AllocaId → BitVec 64)
    (nlArgAddr nlTypeAddr : BitVec 64) : SepProp :=
  ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
  ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
  ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
  ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
  ptsToUninit (ab 0 + 192#64) 4 ∗
  ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
  ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
  ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
  ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
  ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
  ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
  ptsToUninit (ab 0 + 264#64) 4 ∗
  ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val

/-- Mutable float scratch regions carved cleanly from `CoreFrameDead`:
    - `[ab 0 + 0 .. 104)`: float spill slots (`+0..+96`)
    - `[ab 0 + 108 .. 136)`: float spill slots (`+108`, `+112..128`)
    - `[ab 0 + 288 .. 360)`: `y` spill (`+288..304`) & sign-flip/hex scratch (`+304..352`)
    - `[ab 0 + 392 .. 400)`: high 8 bytes of 16-byte `arg` (`+384..400`)
    - `[ab 0 + 400 .. 464)`: `ebuf` / digit `buf` (`64` bytes covering `+426`, `+427`, `+435`, `+436`)
    - `[ab 0 + 464 .. 7840)`: `big[1844]` (`7376` bytes)
    - `[ab 1 .. ab 1 + 4)` & `[ab 1 + 4 .. ab 1 + 8)`: unused 4B + `int e2` (`fp - 4`) -/
@[expose] def FloatFrameActive (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 104 ∗
  ptsToUninit (ab 0 + 108#64) 28 ∗
  ptsToUninit (ab 0 + 288#64) 72 ∗
  ptsToUninit (ab 0 + 392#64) 8 ∗
  ptsToUninit (ab 0 + 400#64) 64 ∗
  ptsToUninit (ab 0 + 464#64) 7376 ∗
  ptsToUninit (ab 1) 4 ∗
  ptsToUninit (ab 1 + 4#64) 4

/-- Exact split of `CoreFrameDead` into `FloatPrologueConst ∗ FloatFrameActive`. -/
theorem coreFrameDead_split_float (ab : AllocaId → BitVec 64) (nlArgAddr nlTypeAddr : BitVec 64) :
    CoreFrameDead ab nlArgAddr nlTypeAddr ⊢
      FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ FloatFrameActive ab := by
  unfold CoreFrameDead FloatPrologueConst FloatFrameActive
  have h7448 : ptsToUninit (ab 0 + 392#64) 7448 ⊢
      ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 64 ∗
      ptsToUninit (ab 0 + 464#64) 7376 := by
    have h1 : ptsToUninit (ab 0 + 392#64) 7448 ⊢
        ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 7440 :=
      spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
    have h2 : ptsToUninit (ab 0 + 400#64) 7440 ⊢
        ptsToUninit (ab 0 + 400#64) 64 ∗ ptsToUninit (ab 0 + 464#64) 7376 :=
      spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
    exact Entails.trans h1 (sepConj_mono (Entails.refl _) h2)
  have hAb1 : ptsToUninit (ab 1) 8 ⊢ ptsToUninit (ab 1) 4 ∗ ptsToUninit (ab 1 + 4#64) 4 :=
    spatial_ptsToUninit_carve_prefix rfl rfl (by omega) (by omega)
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 392#64) 7448 ∗ ptsToUninit (ab 1) 8) ∗ _) ?_
  refine Entails.trans (sepConj_mono (sepConj_mono h7448 hAb1) (Entails.refl _)) ?_
  sep_perm

/-- Exact inverse of `coreFrameDead_split_float`: reassemble `FloatPrologueConst ∗ FloatFrameActive`
    back into `CoreFrameDead`. -/
theorem coreFrameDead_reclaim_float (ab : AllocaId → BitVec 64) (nlArgAddr nlTypeAddr : BitVec 64) :
    (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ FloatFrameActive ab) ⊢
      CoreFrameDead ab nlArgAddr nlTypeAddr := by
  unfold CoreFrameDead FloatPrologueConst FloatFrameActive
  have h7440 : (ptsToUninit (ab 0 + 400#64) 64 ∗ ptsToUninit (ab 0 + 464#64) 7376) ⊢
      ptsToUninit (ab 0 + 400#64) 7440 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 64) (n := 7376) (by bv_omega)
  have h7448 : (ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 7440) ⊢
      ptsToUninit (ab 0 + 392#64) 7448 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 7440) (by bv_omega)
  have hAb1 : (ptsToUninit (ab 1) 4 ∗ ptsToUninit (ab 1 + 4#64) 4) ⊢
      ptsToUninit (ab 1) 8 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4) rfl
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 392#64) 8 ∗ (ptsToUninit (ab 0 + 400#64) 64 ∗ ptsToUninit (ab 0 + 464#64) 7376)) ∗
          (ptsToUninit (ab 1) 4 ∗ ptsToUninit (ab 1 + 4#64) 4) ∗ _) ?_
  refine Entails.trans
    (sepConj_mono (Entails.trans (sepConj_mono (Entails.refl _) h7440) h7448)
      (sepConj_mono hAb1 (Entails.refl _))) ?_
  sep_perm

/-- Join `arg[0..8)` (from `CoreFrameLoop`) and `arg[8..16)` (from `FloatFrameActive`) into the
    16-byte uninitialized `arg` union slot expected by `pop_arg` for `double`/`long double`. -/
theorem coreArg16_join (base : BitVec 64) :
    (ptsToUninit (base + 384#64) 8 ∗ ptsToUninit (base + 392#64) 8) ⊢
      ptsToUninit (base + 384#64) 16 :=
  AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 8) (by bv_omega)

/-- Split `ptsToUninit (base + 384#64) 16` back into `arg[0..8)` and `arg[8..16)`. -/
theorem coreArg16_split (base : BitVec 64) :
    ptsToUninit (base + 384#64) 16 ⊢
      ptsToUninit (base + 384#64) 8 ∗ ptsToUninit (base + 392#64) 8 :=
  spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)

/-- Downgrade `ptsToU128 (base + 384#64) .full y` back into `|==> (arg[0..8) ∗ arg[8..16))`. -/
theorem coreArg16_downgrade (base : BitVec 64) (y : BitVec 128) :
    ptsToU128 (base + 384#64) .full y ⊢
      |==> (ptsToUninit (base + 384#64) 8 ∗ ptsToUninit (base + 392#64) 8) :=
  Entails.trans (AtomSep.stackFrame_ptsTo_to_uninit_len (by simp [leBytes128]))
    (bupd_mono (coreArg16_split base))

end

end VerifiedLibraries.Musl.Snprintf.Zig
