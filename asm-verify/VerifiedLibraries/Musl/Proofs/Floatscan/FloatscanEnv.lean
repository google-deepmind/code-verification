/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Musl.Proofs.Floatscan.Defs
public import VerifiedLibraries.Musl.Proofs.Floatscan.Atoms
public import VerifiedLibraries.Musl.Proofs.Floatscan.RodataAtoms
public import VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Array
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared ProofLib V5 Environment & Phase Contracts for `__floatscan`

Shared Tier-0 (`MidProg`) context, `SymId` / `BlockId` constants, external callee table
(`floatscanEnvCtx`, `FloatscanCallees`, `arm64ExtSound_floatscanEnvCtx`), `.rodata` helpers
(`floatscanRodataMem`), `8272`-byte local alloca split/reclaim lemmas, and phase-boundary
invariants for the 3-phase parallel proof of musl's `__floatscan` (`292` blocks = `188 + 65 + 39`):

- **Phase 1 (`DecfloatParse.lean`, `188` blocks)**: `bEntry` (`0`, `0x0000`) through
  `__floatscan` dispatch, `hexfloat` tail-call (`bHexfloatTail` = `28`), direct returns (`bRet` = `105`),
  `decfloat` digit parsing, `scanexp`, fast paths, and `decfloatPadPartial` → `bStripZeros` (`187`).
- **Phase 2 (`DecfloatScale.lean`, `65` blocks, `b187..b251`)**: zero-call pure ring-buffer
  scaling (`decfloatStripZeros`, `decfloatAlign9`, `decfloatShiftLeft`, `decfloatShiftRight`),
  accessing only `ab 0 + 12` (`bits`), `ab 0 + 72..8264` (`x[2048]`), and `.rodata` `p10s`
  → `bAssemble4` (`254`, `0x0ee0`).
- **Phase 3 (`DecfloatRound.lean`, `39` blocks, `b252..b290`)**: `bAssemble4` (`254`, `0x0ee0`)
  through `bAssemble4Body` (`255`), 4-limb assembly, denormal clamping, bias/`fmodl` rounding,
  tail adjustment, `ERANGE` detection, stack reclaim, and `scalbnl` tail-call (`bScalbnlTail` = `290`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

public section

/-! ## 1. Interned `SymId`s, Canonical Addresses, Stack Table, & Phase `BlockId`s -/

@[expose] def symShgetc : SymId := 0
@[expose] def symHexfloat : SymId := 1
@[expose] def symFloatsitf : SymId := 2
@[expose] def symExtendsftf2 : SymId := 3
@[expose] def symErrnoLocation : SymId := 4
@[expose] def symShlim : SymId := 5
@[expose] def symScanexp : SymId := 6
@[expose] def symFloatunsitf : SymId := 7
@[expose] def symMultf3 : SymId := 8
@[expose] def symCst16LdblMax : SymId := 9
@[expose] def symExtenddftf2 : SymId := 10
@[expose] def symCst16LdblMin : SymId := 11
@[expose] def symP10s : SymId := 12
@[expose] def symDivtf3 : SymId := 13
@[expose] def symCst16OneE9 : SymId := 14
@[expose] def symAddtf3 : SymId := 15
@[expose] def symScalbn : SymId := 16
@[expose] def symCopysignl : SymId := 17
@[expose] def symFmodl : SymId := 18
@[expose] def symSubtf3 : SymId := 19
@[expose] def symCst16Zero : SymId := 20
@[expose] def symNetf2 : SymId := 21
@[expose] def symCst16One : SymId := 22
@[expose] def symFabsl : SymId := 23
@[expose] def symCst16Eps : SymId := 24
@[expose] def symGetf2 : SymId := 25
@[expose] def symEqtf2 : SymId := 26
@[expose] def symScalbnl : SymId := 27

/-- Entry block of `__floatscan` (`off=0x0000`, `params = [x0=f, x1=prec, x2=pok]`). -/
@[expose] def bEntry : BlockId := 0
/-- Tail-call block to `hexfloat` (`off=0x01ac`, `sym=1, cc=2`). -/
@[expose] def bHexfloatTail : BlockId := 28
/-- Shared return block (`off=0x05dc`, `ret [v0]`). -/
@[expose] def bRet : BlockId := 105
/-- Phase 1 → Phase 2 boundary: `decfloatStripZeros` setup (`off=0x0ad0`, `params = [x25=rp, x28=k]`). -/
@[expose] def bStripZeros : BlockId := 187
/-- Unreachable `a == z` empty-ring entry to Phase 3 (`off=0x0eb0`). -/
@[expose] def bAssemblePad : BlockId := 252
/-- Unreachable `a == z` empty-ring trampoline to `bAssemble4` (`off=0x0edc`). -/
@[expose] def bAssembleNoPadTramp : BlockId := 253
/-- Phase 2 → Phase 3 normal entry (`a ≠ z`, `off=0x0ee0`, `params = [x22=e2, x23=x[a], x26=z, x28=bits, x27=a]`). -/
@[expose] def bAssemble4 : BlockId := 254
/-- First limb assembly block (`off=0x0eec`, `params = [x22=e2, x23=x[a], x26=z, x28=bits, x27=a, v1=0.0L]`). -/
@[expose] def bAssemble4Body : BlockId := 255
/-- Phase 3 exit block: tail-call to `scalbnl` (`off=0x125c`, `sym=27, cc=9`, `params = [x22=e2, v0=y]`). -/
@[expose] def bScalbnlTail : BlockId := 290

/-- Canonical `SymId → BitVec 64` address map for `floatscanCanonAtom` under `pl`. -/
@[expose] def floatscanCanonSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0  => pl.symAddr "__shgetc"          | 1  => pl.atomAddr hexfloatCanonId
  | 2  => pl.symAddr "__floatsitf"       | 3  => pl.symAddr "__extendsftf2"
  | 4  => pl.symAddr "___errno_location" | 5  => pl.symAddr "__shlim"
  | 6  => pl.atomAddr scanexpCanonId     | 7  => pl.symAddr "__floatunsitf"
  | 8  => pl.symAddr "__multf3"          | 9  => pl.atomAddr cst16LdblMaxCanonId
  | 10 => pl.symAddr "__extenddftf2"     | 11 => pl.atomAddr cst16LdblMinCanonId
  | 12 => pl.atomAddr decfloatP10sCanonId | 13 => pl.symAddr "__divtf3"
  | 14 => pl.atomAddr cst16OneE9CanonId  | 15 => pl.symAddr "__addtf3"
  | 16 => pl.symAddr "scalbn"            | 17 => pl.symAddr "copysignl"
  | 18 => pl.symAddr "fmodl"             | 19 => pl.symAddr "__subtf3"
  | 20 => pl.atomAddr cst16ZeroCanonId   | 21 => pl.symAddr "__netf2"
  | 22 => pl.atomAddr cst16OneCanonId    | 23 => pl.symAddr "fabsl"
  | 24 => pl.atomAddr cst16EpsCanonId    | 25 => pl.symAddr "__getf2"
  | 26 => pl.symAddr "__eqtf2"           | 27 => pl.symAddr "scalbnl"
  | _  => 0#64

/-- Per-callee stack requirements matching `Defs.floatscanStackNeed`. -/
@[expose] def floatscanStackOf (hexfloatStack : Nat := hexfloatStackNeed)
    (scanexpStack : Nat := scanexpStackNeed) (fmodlStack : Nat := 624)
    (scalbnlStack : Nat := 336) : SymId → Nat
  | 0  => 0             | 1  => hexfloatStack | 2  => 32   | 3  => 32
  | 4  => 0             | 5  => shlimStackNeed | 6  => scanexpStack | 7  => 32
  | 8  => 256           | 10 => 32            | 13 => 320  | 15 => 160
  | 16 => 0             | 17 => 48            | 18 => fmodlStack | 19 => 144
  | 21 => 48            | 23 => 32            | 25 => 48   | 26 => 48
  | 27 => scalbnlStack  | _  => 0

/-! ## 2. V4 Callee Contracts (`fs*V4Spec`), `floatscanEnvCtx`, & `FloatscanWpBlk` -/

@[expose] def fsShgetcV4Spec : V4CallSpec SepProp := ⟨1, fun _ => ⌜False⌝, fun _ _ => ⌜False⌝⟩

@[expose] def fsFloatsitfV4Spec : V4CallSpec SepProp where
  cc := 3
  pre | [Val.int .w64 _] => emp | _ => ⌜False⌝
  post | [Val.int .w64 x0], [Val.v128 r] => ⌜r = f128OfInt32 (x0.truncate 32)⌝ | _, _ => ⌜False⌝

@[expose] def fsExtendsftf2V4Spec : V4CallSpec SepProp where
  cc := 4
  pre | [Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.v128 v0], [Val.v128 r] => ⌜r = f32ToF128 (v0.truncate 32)⌝ | _, _ => ⌜False⌝

@[expose] def fsErrnoLocationV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 5
  pre | [] => tpidrOwn .discarded tp | _ => ⌜False⌝
  post | [], [Val.int .w64 r] => tpidrOwn .discarded tp ∗ ⌜r = tp - 0xa4#64⌝ | _, _ => ⌜False⌝

@[expose] def fsFloatunsitfV4Spec : V4CallSpec SepProp where
  cc := 3
  pre | [Val.int .w64 _] => emp | _ => ⌜False⌝
  post | [Val.int .w64 x0], [Val.v128 r] => ⌜r = f128OfUInt32 (x0.truncate 32)⌝ | _, _ => ⌜False⌝

@[expose] def fsMultf3V4Spec : V4CallSpec SepProp where
  cc := 8
  pre | [Val.v128 _, Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.v128 a, Val.v128 b], [Val.v128 r] => ⌜FsMulDomain a b → F128ResultEq (f128Mul a b) r⌝
       | _, _ => ⌜False⌝

@[expose] def fsExtenddftf2V4Spec : V4CallSpec SepProp where
  cc := 4
  pre | [Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.v128 v0], [Val.v128 r] => ⌜r = f64ToF128 (v0.truncate 64)⌝ | _, _ => ⌜False⌝

@[expose] def fsDivtf3V4Spec : V4CallSpec SepProp where
  cc := 8
  pre | [Val.v128 _, Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.v128 a, Val.v128 b], [Val.v128 r] => ⌜FsDivNoUnderflow a b → F128ResultEq (f128Div a b) r⌝
       | _, _ => ⌜False⌝

@[expose] def fsAddtf3V4Spec : V4CallSpec SepProp where
  cc := 8
  pre | [Val.v128 _, Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.v128 a, Val.v128 b], [Val.v128 r] => ⌜F128ResultEq (f128Add a b) r⌝ | _, _ => ⌜False⌝

@[expose] def fsScalbnV4Spec : V4CallSpec SepProp where
  cc := 9
  pre | [Val.int .w64 _, Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.int .w64 n, Val.v128 v0], [Val.v128 r] =>
         ⌜r.truncate 64 = scalbnF64Model (v0.truncate 64) (n.truncate 32)⌝
       | _, _ => ⌜False⌝

@[expose] def fsCopysignlV4Spec : V4CallSpec SepProp where
  cc := 8
  pre | [Val.v128 _, Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.v128 a, Val.v128 b], [Val.v128 r] => ⌜r = f128Copysign a b⌝ | _, _ => ⌜False⌝

@[expose] def fsFmodlV4Spec : V4CallSpec SepProp where
  cc := 8
  pre | [Val.v128 _, Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.v128 a, Val.v128 b], [Val.v128 r] => ⌜F128FmodRel a b r⌝ | _, _ => ⌜False⌝

@[expose] def fsSubtf3V4Spec : V4CallSpec SepProp where
  cc := 8
  pre | [Val.v128 _, Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.v128 a, Val.v128 b], [Val.v128 r] => ⌜F128ResultEq (f128Sub a b) r⌝ | _, _ => ⌜False⌝

@[expose] def fsCmpLeV4Spec : V4CallSpec SepProp where
  cc := 10
  pre | [Val.v128 _, Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.v128 a, Val.v128 b], [Val.int .w64 r] => ⌜r = (f128CmpLe a b).zeroExtend 64⌝
       | _, _ => ⌜False⌝

@[expose] def fsFabslV4Spec : V4CallSpec SepProp where
  cc := 4
  pre | [Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.v128 a], [Val.v128 r] => ⌜r = f128Abs a⌝ | _, _ => ⌜False⌝

@[expose] def fsCmpGeV4Spec : V4CallSpec SepProp where
  cc := 10
  pre | [Val.v128 _, Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.v128 a, Val.v128 b], [Val.int .w64 r] => ⌜r = (f128CmpGe a b).zeroExtend 64⌝
       | _, _ => ⌜False⌝

@[expose] def fsScalbnlV4Spec : V4CallSpec SepProp where
  cc := 9
  pre | [Val.int .w64 _, Val.v128 _] => emp | _ => ⌜False⌝
  post | [Val.int .w64 n, Val.v128 y], [Val.v128 r] =>
         ⌜F128ResultEq (scalbnlModelStd y (n.truncate 32)) r⌝
       | _, _ => ⌜False⌝

@[expose] def fsShlimV4Spec (fPtr : BitVec 64) (p : BitVec 64 × BitVec 64 × BitVec 64) :
    V4CallSpec SepProp where
  cc := 6
  pre | [Val.int .w64 x0, Val.int .w64 _] => ⌜x0 = fPtr⌝ ∗ shFilePreShlim fPtr p.1 p.2.1 p.2.2
      | _ => ⌜False⌝
  post | [Val.int .w64 _, Val.int .w64 lim], [] =>
         let shend' := if lim ≠ 0#64 ∧ BitVec.slt lim (p.2.1 - p.1) then p.1 + lim else p.2.1
         shFileMem fPtr p.1 p.2.1 p.2.2 shend' lim (p.2.2 - p.1)
       | _, _ => ⌜False⌝

@[expose] def fsScanexpV4Spec (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (p : Nat × BitVec 64) (dq : Dfrac := .discarded) : V4CallSpec SepProp where
  cc := 7
  pre | [Val.int .w64 x0, Val.int .w64 _] =>
        ⌜x0 = fPtr ∧ ShStringValid bufPtr bs p.1⌝ ∗
        shFileMem fPtr (bufPtr + BitVec.ofNat 64 p.1) 0xffffffffffffffff#64
          bufPtr 0xffffffffffffffff#64 0#64 p.2 ∗ ptsTo bufPtr dq bs
      | _ => ⌜False⌝
  post | [Val.int .w64 _, Val.int .w64 pok], [Val.int .w64 r0] =>
         let res := scanexpPure (bs.drop p.1) (pok.truncate 32)
         ⌜r0 = res.1 ∧ p.1 + res.2 < bs.length⌝ ∗
         shFileMem fPtr (bufPtr + BitVec.ofNat 64 (p.1 + res.2)) 0xffffffffffffffff#64
           bufPtr 0xffffffffffffffff#64 0#64 p.2 ∗ ptsTo bufPtr dq bs
       | _, _ => ⌜False⌝

@[expose] def fsScanexpV4SpecOpt (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    Option Dfrac → Nat × BitVec 64 → V4CallSpec SepProp
  | some dq, p => fsScanexpV4Spec fPtr bufPtr bs p dq
  | none, _ => ⟨7, fun _ => ⌜False⌝, fun _ _ => ⌜False⌝⟩

@[expose] def fsHexfloatV4Spec (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (p : Nat × BitVec 64 × BitVec 32) (dq : Dfrac := .discarded) : V4CallSpec SepProp where
  cc := 2
  pre | [Val.int .w64 x0, Val.int .w64 x1, Val.int .w64 x2, Val.int .w64 x3, Val.int .w64 _] =>
        ⌜x0 = fPtr ∧ 2 ≤ p.1 ∧ ShStringValid bufPtr bs p.1 ∧
          HexfloatArgsValid (x1.truncate 32) (x2.truncate 32) (x3.truncate 32)⌝ ∗
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full p.2.2 ∗
        shFileMem fPtr (bufPtr + BitVec.ofNat 64 p.1) 0xffffffffffffffff#64
          bufPtr 0xffffffffffffffff#64 0#64 p.2.1 ∗ ptsTo bufPtr dq bs
      | _ => ⌜False⌝
  post | [Val.int .w64 _, Val.int .w64 x1, Val.int .w64 x2, Val.int .w64 x3, Val.int .w64 x4],
         [Val.v128 rv] =>
         let res := hexfloatPure muslF128Ops (bs.drop p.1)
           (x1.truncate 32) (x2.truncate 32) (x3.truncate 32) (x4.truncate 32)
         let rpos' := bufPtr + BitVec.ofNat 64 (p.1 - 2 + res.consumed)
         let shcnt' := if res.didResetShlim then bufPtr - rpos' else p.2.1
         ⌜rv = res.retVal ∧ p.1 - 2 + res.consumed < bs.length⌝ ∗
         tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD p.2.2) ∗
         shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
         ptsTo bufPtr dq bs
       | _, _ => ⌜False⌝

@[expose] def fsHexfloatCallPred (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (cc : CallConvId) (spec : V4CallSpec SepProp) :
    Option Dfrac → Prop
  | some dq =>
      cc = 2 ∧ ∃ p, spec =
        V4CallSpec.withTailAlloca floatscan_l2.allocas ab (fsHexfloatV4Spec fPtr bufPtr tp bs p dq)
  | none => False

/-- Non-tail V5 `Arm64EnvCtx` for the 19 non-tail callees of `__floatscan` (`__shgetc` plus the 18
    non-tail reachable callees; excludes the two `.localAlloca`-reclaiming tail callees `hexfloat`
    and `scalbnl`). -/
@[expose] def floatscanEnvCtxNonTail (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (bufDq : Option Dfrac := none) : Arm64EnvCtx :=
  (((((((((((((((((((Arm64EnvCtx.empty symAddr floatscan_ccTable)
    |>.withCall symShgetc 1 fsShgetcV4Spec)
    |>.withCall symFloatsitf 3 fsFloatsitfV4Spec)
    |>.withCall symExtendsftf2 4 fsExtendsftf2V4Spec)
    |>.withCall symErrnoLocation 5 (fsErrnoLocationV4Spec tp))
    |>.withCallFam symShlim 6 (fsShlimV4Spec fPtr))
    |>.withCallFam symScanexp 7 (fsScanexpV4SpecOpt fPtr bufPtr bs bufDq))
    |>.withCall symFloatunsitf 3 fsFloatunsitfV4Spec)
    |>.withCall symMultf3 8 fsMultf3V4Spec)
    |>.withCall symExtenddftf2 4 fsExtenddftf2V4Spec)
    |>.withCall symDivtf3 8 fsDivtf3V4Spec)
    |>.withCall symAddtf3 8 fsAddtf3V4Spec)
    |>.withCall symScalbn 9 fsScalbnV4Spec)
    |>.withCall symCopysignl 8 fsCopysignlV4Spec)
    |>.withCall symFmodl 8 fsFmodlV4Spec)
    |>.withCall symSubtf3 8 fsSubtf3V4Spec)
    |>.withCall symNetf2 10 fsCmpLeV4Spec)
    |>.withCall symFabsl 4 fsFabslV4Spec)
    |>.withCall symGetf2 10 fsCmpGeV4Spec)
    |>.withCall symEqtf2 10 fsCmpLeV4Spec

/-- Shared V5 `Arm64EnvCtx` for all 3 phases of `__floatscan`:
    - Tail-called callees (`symHexfloat`, `symScalbnl`) are wrapped with
      `V4CallSpec.withTailAlloca floatscan_l2.allocas ab` (consuming `|==> allocaRes` before
      tail-calling so `TailAllocaBridge` reclaims the `8272`-byte local stack frame).
    - Non-tail callees are closed under `wpProgCall ... MidProg.empty (floatscanEnvCtxNonTail ...)`
      so `|==>` and `ptsToUninit` elimination work directly at non-tail `Op.call` sites. -/
@[expose] def floatscanEnvCtx (onExit : ProcessOutcome → Prop)
    (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (bufDq : Option Dfrac := none) : Arm64EnvCtx where
  symAddr := symAddr
  callConvs := floatscan_ccTable
  calls sym cc spec :=
    if sym == symHexfloat then
      fsHexfloatCallPred fPtr bufPtr tp bs ab cc spec bufDq
    else if sym == symScalbnl then
      cc = 9 ∧ spec = V4CallSpec.withTailAlloca floatscan_l2.allocas ab fsScalbnlV4Spec
    else
      ∀ args, spec.pre args ⊢
        wpProgCall arm64V4Arch .erased MidProg.empty
          (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs bufDq)
          { tlsBase := 0#64 } (fun o _ => onExit o) sym cc args (spec.post args)
  callsInd := fun _ _ _ => False

/-- Direct `arm64V4Arch` block-WP context for `floatscan_l2`. -/
structure FloatscanBlockCtx where
  ext : Arm64EnvCtx
  cfg : Arm64CallCfg
  onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop
  fn : V4Fn
  ab : AllocaId → BitVec 64
  post : List Val → SepProp
  tailPost : List Val → SepProp

/-- Reducible `wpBlockTerm` projection for `FloatscanBlockCtx`. -/
abbrev FloatscanBlockCtx.wpBlk (c : FloatscanBlockCtx) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased c.ext c.cfg c.fn c.ab c.post c.tailPost c.onExit blk args

/-- Reducible `FloatscanBlockCtx` for `floatscan_l2` over `floatscanEnvCtx`. -/
abbrev floatscanMidCtx (onExit : ProcessOutcome → Prop)
    (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tailPost : List Val → SepProp := post)
    (bufDq : Option Dfrac := none) : FloatscanBlockCtx where
  ext := floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := floatscan_l2
  ab := ab
  post := post
  tailPost := tailPost

/-- Reducible `wpBlockTerm` shorthand for any block of `floatscan_l2`. -/
abbrev FloatscanWpBlk (onExit : ProcessOutcome → Prop)
    (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blk : BlockId) (args : List Val)
    (tailPost : List Val → SepProp := post)
    (bufDq : Option Dfrac := none) : SepProp :=
  (floatscanMidCtx onExit symAddr fPtr bufPtr tp bs ab post tailPost bufDq).wpBlk blk args

theorem floatscanEnvCtx_of_nonTail {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {bufDq : Option Dfrac} {sym : SymId} {cc : CallConvId}
    {spec : V4CallSpec SepProp}
    (hNotHex : (sym == symHexfloat) = false := by decide)
    (hNotScalbnl : (sym == symScalbnl) = false := by decide)
    (hCall : (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs bufDq).calls sym cc spec) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq).calls sym cc spec := by
  dsimp only [floatscanEnvCtx]
  rw [hNotHex, hNotScalbnl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro args
  exact wpProgCall_ext (A := arm64V4Arch) (lm := .erased) (P := MidProg.empty)
    (ext := floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs bufDq) (cfg := { tlsBase := 0#64 })
    (onExit := fun o _ => onExit o) (F := emp) rfl hCall
    (by change spec.pre args ⊢ spec.pre args ∗ emp; sep_perm)
    (fun _ => by change spec.post args _ ∗ emp ⊢ spec.post args _; sep_perm)

theorem floatscanEnvCtx_calls_hexfloat {onExit : ProcessOutcome → Prop}
    (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (pos : Nat) (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (dq : Dfrac := .discarded) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab (some dq)).calls symHexfloat 2
      (V4CallSpec.withTailAlloca floatscan_l2.allocas ab
        (fsHexfloatV4Spec fPtr bufPtr tp bs (pos, shcnt, oldErrno) dq)) :=
  ⟨rfl, (pos, shcnt, oldErrno), rfl⟩

theorem floatscanEnvCtx_calls_shlim {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {bufDq : Option Dfrac} (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (rpos rend buf : BitVec 64) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq).calls symShlim 6
      (fsShlimV4Spec fPtr (rpos, rend, buf)) :=
  floatscanEnvCtx_of_nonTail (hCall := by
    unfold floatscanEnvCtxNonTail
    repeat apply Arm64EnvCtx.withCall_prev
    apply Arm64EnvCtx.withCallFam_prev
    exact Arm64EnvCtx.withCallFam_self _ _ _ _ (rpos, rend, buf))

theorem floatscanEnvCtx_calls_scanexp {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    (dq : Dfrac := .discarded) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab (some dq)).calls symScanexp 7
      (fsScanexpV4Spec fPtr bufPtr bs (pos, shcnt) dq) :=
  floatscanEnvCtx_of_nonTail (hCall := by
    unfold floatscanEnvCtxNonTail
    repeat apply Arm64EnvCtx.withCall_prev
    exact Arm64EnvCtx.withCallFam_self _ _ _ _ (pos, shcnt))

theorem floatscanEnvCtx_calls_scalbnl {onExit : ProcessOutcome → Prop}
    {bufDq : Option Dfrac} (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (ab : AllocaId → BitVec 64) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq).calls symScalbnl 9
      (V4CallSpec.withTailAlloca floatscan_l2.allocas ab fsScalbnlV4Spec) :=
  ⟨rfl, rfl⟩

theorem fs_wpOps_call
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets, (spec.post (envGetList env argVars) rets ∗ F) ⊢
        wpOps arm64V4Arch .erased ext cfg ab onExit rest (rets.reverse ++ env) k) :
    Pre ⊢ wpOps arm64V4Arch .erased ext cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine Entails.trans hPre ?_
  change (spec.pre (envGetList env argVars) ∗ F) ⊢
    ∃ₛ sp, ⌜ext.calls sym cc sp⌝ ∗ sp.pre (envGetList env argVars) ∗
      ∀ₛ rets, sp.post (envGetList env argVars) rets -∗
        wpOps arm64V4Arch .erased ext cfg ab onExit rest (rets.reverse ++ env) k
  refine Entails.trans ?_ (sepExists_intro _ spec)
  refine pure_sepConj_intro_left hExt ?_
  refine sepConj_mono_right _ (sepForall_intro fun rets => sepImp_intro ?_)
  rw [sepConj_comm]
  exact hCont rets

theorem fs_wpOps_call_emp
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp} {Pre : SepProp}
    (hExt : ext.calls sym cc spec)
    (hEmp : spec.pre (envGetList env argVars) = emp)
    (hCont : ∀ rets, (spec.post (envGetList env argVars) rets ∗ Pre) ⊢
        wpOps arm64V4Arch .erased ext cfg ab onExit rest (rets.reverse ++ env) k) :
    Pre ⊢ wpOps arm64V4Arch .erased ext cfg ab onExit (.call sym cc argVars :: rest) env k :=
  fs_wpOps_call hExt
    (Entails.trans (by sep_perm : Pre ⊢ emp ∗ Pre) (by rw [hEmp]; exact Entails.refl _)) hCont

theorem fs_wpTerm_tailCall
    {ext : Arm64EnvCtx} {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {sym : SymId} {cc : CallConvId}
    {argVars : List VarId} {env : List Val} {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    Pre ⊢ wpTerm arm64V4Arch .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine Entails.trans hPre ?_
  change (spec.pre (envGetList env argVars) ∗ F) ⊢
    ∃ₛ sp, ⌜ext.calls sym cc sp⌝ ∗ sp.pre (envGetList env argVars) ∗
      ∀ₛ rets, sp.post (envGetList env argVars) rets -∗ tailPost rets
  refine Entails.trans ?_ (sepExists_intro _ spec)
  refine pure_sepConj_intro_left hExt ?_
  refine sepConj_mono_right _ (sepForall_intro fun rets => sepImp_intro ?_)
  rw [sepConj_comm]
  exact hCont rets

private theorem fs_wpOps_call_iff_progCall
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab ab' : AllocaId → BitVec 64}
    {bufDq : Option Dfrac}
    {cfg : Arm64CallCfg} {onExit' : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    (hNotHex : (sym == symHexfloat) = false) (hNotScalbnl : (sym == symScalbnl) = false) :
    let ext := floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq
    let kCont := fun rets : List Val => wpOps arm64V4Arch .erased ext cfg ab' onExit' rest (rets.reverse ++ env) k
    (wpOps arm64V4Arch .erased ext cfg ab' onExit' (.call sym cc argVars :: rest) env k ⊢
      wpProgCall arm64V4Arch .erased MidProg.empty
        (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs bufDq)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym cc (envGetList env argVars) kCont) ∧
    (wpProgCall arm64V4Arch .erased MidProg.empty
        (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs bufDq)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym cc (envGetList env argVars) kCont ⊢
      wpOps arm64V4Arch .erased ext cfg ab' onExit' (.call sym cc argVars :: rest) env k) := by
  intro ext kCont
  constructor
  · change (∃ₛ sp, ⌜ext.calls sym cc sp⌝ ∗ sp.pre (envGetList env argVars) ∗
        ∀ₛ rets, sp.post (envGetList env argVars) rets -∗ kCont rets) ⊢ _
    refine sepExists_elim fun sp => pure_sepConj_elim_left fun hSp => ?_
    dsimp only [ext, floatscanEnvCtx] at hSp
    rw [hNotHex, hNotScalbnl] at hSp
    simp only [Bool.false_eq_true, ↓reduceIte] at hSp
    refine Entails.trans (sepConj_mono (hSp (envGetList env argVars)) (Entails.refl _)) ?_
    refine Entails.trans (wpProgCall_frame_r (R := ∀ₛ rets, sp.post (envGetList env argVars) rets -∗ kCont rets)) ?_
    refine wpProgCall_mono_sep fun rets => ?_
    exact Entails.trans (sepConj_mono_right _ (sepForall_elim _ rets)) (sepImp_mp_symm _ _)
  · let sp0 : V4CallSpec SepProp :=
      { cc := cc
        pre := fun args => wpProgCall arm64V4Arch .erased MidProg.empty
          (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs bufDq)
          { tlsBase := 0#64 } (fun o _ => onExit o) sym cc args kCont
        post := fun _ rets => kCont rets }
    have hSp0 : ext.calls sym cc sp0 := by
      dsimp only [ext, floatscanEnvCtx]
      rw [hNotHex, hNotScalbnl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro _; exact Entails.refl _
    exact fs_wpOps_call hSp0 (by sep_perm : sp0.pre (envGetList env argVars) ⊢ _ ∗ emp)
      (fun rets => by dsimp only [sp0]; sep_perm)

theorem fs_wpOps_call_bupd
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab ab' : AllocaId → BitVec 64}
    {bufDq : Option Dfrac}
    {cfg : Arm64CallCfg} {onExit' : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    (hNotHex : (sym == symHexfloat) = false := by decide)
    (hNotScalbnl : (sym == symScalbnl) = false := by decide) :
    |==> wpOps arm64V4Arch .erased (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq)
      cfg ab' onExit' (.call sym cc argVars :: rest) env k ⊢
    wpOps arm64V4Arch .erased (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq)
      cfg ab' onExit' (.call sym cc argVars :: rest) env k := by
  have ⟨hTo, hFrom⟩ := fs_wpOps_call_iff_progCall (onExit := onExit) (symAddr := symAddr)
    (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (bs := bs) (ab := ab) (ab' := ab')
    (bufDq := bufDq) (cfg := cfg) (onExit' := onExit') (sym := sym) (cc := cc)
    (argVars := argVars) (rest := rest) (env := env) (k := k) hNotHex hNotScalbnl
  exact Entails.trans (bupd_mono hTo) (Entails.trans
    (wpProgCall_bupd_elim arm64V4Arch .erased MidProg.empty
      (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs bufDq) { tlsBase := 0#64 }
      (fun o _ => onExit o) sym cc _ _) hFrom)

theorem fs_wpOps_call_elim_uninit
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab ab' : AllocaId → BitVec 64}
    {bufDq : Option Dfrac}
    {cfg : Arm64CallCfg} {onExit' : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    (addr : BitVec 64) (len : Nat) (R : SepProp)
    (hNotHex : (sym == symHexfloat) = false := by decide)
    (hNotScalbnl : (sym == symScalbnl) = false := by decide)
    (h : ∀ bytes : List (BitVec 8), bytes.length = len →
      (ptsTo addr .full bytes ∗ R) ⊢
        wpOps arm64V4Arch .erased (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq)
          cfg ab' onExit' (.call sym cc argVars :: rest) env k) :
    (ptsToUninit addr len ∗ R) ⊢
      wpOps arm64V4Arch .erased (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq)
        cfg ab' onExit' (.call sym cc argVars :: rest) env k := by
  have ⟨hTo, hFrom⟩ := fs_wpOps_call_iff_progCall (onExit := onExit) (symAddr := symAddr)
    (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (bs := bs) (ab := ab) (ab' := ab')
    (bufDq := bufDq) (cfg := cfg) (onExit' := onExit') (sym := sym) (cc := cc)
    (argVars := argVars) (rest := rest) (env := env) (k := k) hNotHex hNotScalbnl
  exact Entails.trans
    (wpProgCall_materialize_uninit arm64V4Arch .erased MidProg.empty
      (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs bufDq) { tlsBase := 0#64 }
      (fun o _ => onExit o) sym cc _ _ addr len R fun bytes hlen =>
      Entails.trans (h bytes hlen) hTo)
    hFrom

private theorem floatscanEnvCtxNonTail_none_imp
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {dq : Dfrac} {sym : SymId} {cc : CallConvId} {sp : V4CallSpec SepProp}
    (h : (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs none).calls sym cc sp) :
    (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs (some dq)).calls sym cc sp ∨
      sp = ⟨7, fun _ => ⌜False⌝, fun _ _ => ⌜False⌝⟩ := by
  unfold floatscanEnvCtxNonTail at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · rcases h with ⟨_, _, _, rfl⟩
    exact Or.inr rfl
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))

private theorem wpProgCall_floatscanEnvCtxNonTail_lift
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {dq : Dfrac} :
    CallHandlerLe arm64V4Arch.logic
      (wpProgCall arm64V4Arch .erased MidProg.empty
        (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs none)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      (wpProgCall arm64V4Arch .erased MidProg.empty
        (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs (some dq))
        { tlsBase := 0#64 } (fun o _ => onExit o)) := by
  refine wpProgCall_ind arm64V4Arch .erased MidProg.empty
    (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs none)
    { tlsBase := 0#64 } (fun o _ => onExit o) _ ?_
  intro sym cc args k
  refine Entails.trans ?_
    (wpProgCall_unfold arm64V4Arch .erased MidProg.empty
      (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs (some dq))
      { tlsBase := 0#64 } (fun o _ => onExit o) sym cc args k)
  unfold wpProgCallStep
  dsimp only [MidProg.lookup_empty]
  refine uninitBupd_mono arm64V4Arch.logic ?_
  refine sepExists_elim fun sp => pure_sepConj_elim_left fun hSp => ?_
  rcases floatscanEnvCtxNonTail_none_imp (dq := dq) hSp with hSp' | rfl
  · refine Entails.trans ?_ (sepExists_intro _ sp)
    exact pure_sepConj_intro_left hSp' (Entails.refl _)
  · exact pure_sepConj_elim_left False.elim

private theorem wpBlockTerm_env_mono
    {envHi envLo : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hSym : ∀ s, envLo.symAddr s = envHi.symAddr s)
    (hCall : ∀ s cc spec, envHi.calls s cc spec → envLo.calls s cc spec)
    (hCallInd : ∀ tgt cc spec, envHi.callsInd tgt cc spec → envLo.callsInd tgt cc spec)
    (blk : BlockId) (args : List Val) :
    wpBlockTerm arm64V4Arch .erased envHi cfg fn ab post tailPost onExit blk args ⊢
    wpBlockTerm arm64V4Arch .erased envLo cfg fn ab post tailPost onExit blk args := by
  have h := wpFnTerm_remapSyms arm64V4Arch .erased id id envHi envLo cfg { fn with entry := blk }
    ab post tailPost onExit hSym hCall hCallInd args
  rw [remapV4Fn_id] at h
  exact h

/-- Lift any buffer-fraction-agnostic `FloatscanWpBlk` (`bufDq := none`, used by `DecfloatParse`,
    `DecfloatScale`, and `DecfloatRound`) to arbitrary buffer fraction `some dq`. -/
theorem floatscanWpBlk_lift_dq {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {blk : BlockId} {args : List Val} {dq : Dfrac} :
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post blk args tailPost ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post blk args tailPost (some dq) := by
  exact wpBlockTerm_env_mono (fn := floatscan_l2)
    (envHi := floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab none)
    (envLo := floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab (some dq))
    (fun _ => rfl)
    (fun sym cc spec hCall => by
      dsimp only [floatscanEnvCtx] at hCall ⊢
      by_cases h1 : (sym == symHexfloat) = true
      · simp only [h1, ↓reduceIte, fsHexfloatCallPred] at hCall
      · by_cases h2 : (sym == symScalbnl) = true
        · simp only [h1, h2] at hCall ⊢; exact hCall
        · simp only [h1, h2] at hCall ⊢
          intro vs
          exact Entails.trans (hCall vs)
            (wpProgCall_floatscanEnvCtxNonTail_lift sym cc vs (spec.post vs)))
    (fun _ _ _ h => h) blk args

/-- Bundled `AbiCallOk` proofs for all 20 reachable callees of `__floatscan` at `symAddr`. -/
structure FloatscanCallees (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (hexfloatStack : Nat := hexfloatStackNeed) (scanexpStack : Nat := scanexpStackNeed)
    (fmodlStack : Nat := 624) (scalbnlStack : Nat := 336)
    (dq : Dfrac := .discarded) where
  hHexfloat : ∀ pos shcnt oldErrno,
    AbiCallOk onExit (symAddr symHexfloat) ctx
      (hexfloatSpec fPtr bufPtr tp bs pos shcnt oldErrno hexfloatStack dq) .sysv
  hFloatsitf : AbiCallOk onExit (symAddr symFloatsitf) ctx (fsFloatsitfSpec 32) .sysv
  hExtendsftf2 : AbiCallOk onExit (symAddr symExtendsftf2) ctx (fsExtendsftf2Spec 32) .sysv
  hErrnoLocation : AbiCallOk onExit (symAddr symErrnoLocation) ctx (fsErrnoLocationSpec tp 0) .sysv
  hShlim : ∀ rpos rend buf,
    AbiCallOk onExit (symAddr symShlim) ctx (shlimSpec fPtr rpos rend buf) .sysv
  hScanexp : ∀ pos shcnt,
    AbiCallOk onExit (symAddr symScanexp) ctx (scanexpSpec fPtr bufPtr bs pos shcnt scanexpStack dq) .sysv
  hFloatunsitf : AbiCallOk onExit (symAddr symFloatunsitf) ctx (fsFloatunsitfSpec 32) .sysv
  hMultf3 : AbiCallOk onExit (symAddr symMultf3) ctx (fsMulSpec 256) .sysv
  hExtenddftf2 : AbiCallOk onExit (symAddr symExtenddftf2) ctx (fsExtenddftf2Spec 32) .sysv
  hDivtf3 : AbiCallOk onExit (symAddr symDivtf3) ctx (fsDivSpec 320) .sysv
  hAddtf3 : AbiCallOk onExit (symAddr symAddtf3) ctx (fsAddSpec 160) .sysv
  hScalbn : AbiCallOk onExit (symAddr symScalbn) ctx (fsScalbnSpec 0) .sysv
  hCopysignl : AbiCallOk onExit (symAddr symCopysignl) ctx (fsCopysignlSpec 48) .sysv
  hFmodl : AbiCallOk onExit (symAddr symFmodl) ctx (fsFmodSpec fmodlStack) .sysv
  hSubtf3 : AbiCallOk onExit (symAddr symSubtf3) ctx (fsSubSpec 144) .sysv
  hNetf2 : AbiCallOk onExit (symAddr symNetf2) ctx (fsCmpLeSpec 48) .sysv
  hFabsl : AbiCallOk onExit (symAddr symFabsl) ctx (fsFabslSpec 32) .sysv
  hGetf2 : AbiCallOk onExit (symAddr symGetf2) ctx (fsCmpGeSpec 48) .sysv
  hEqtf2 : AbiCallOk onExit (symAddr symEqtf2) ctx (fsCmpLeSpec 48) .sysv
  hScalbnl : AbiCallOk onExit (symAddr symScalbnl) ctx (fsScalbnlSpec scalbnlStack) .sysv

private theorem extAdd {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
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
    (ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig hStack hPre hPost hOk)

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
    ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig (hStack x) (hPre x) (hPost x) (hOk x))

/-- External-call soundness for the 19 non-tail callees (`floatscanEnvCtxNonTail`). -/
theorem arm64ExtSound_floatscanEnvCtxNonTail {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64}
    {bs : List (BitVec 8)} {hexfloatStack scanexpStack fmodlStack scalbnlStack : Nat}
    {dq : Dfrac}
    (C : FloatscanCallees onExit ctx symAddr fPtr bufPtr tp bs
      hexfloatStack scanexpStack fmodlStack scalbnlStack dq) :
    Arm64ExtSound onExit ctx (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs (some dq))
      (floatscanStackOf hexfloatStack scanexpStack fmodlStack scalbnlStack) .sysv := by
  unfold floatscanEnvCtxNonTail
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hEqtf2 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hGetf2 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hFabsl (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hNetf2 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hSubtf3 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hFmodl (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hCopysignl (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hScalbn (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hAddtf3 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hDivtf3 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hExtenddftf2 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hMultf3 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hFloatunsitf (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAddFam ?_ rfl rfl (fun _ => Nat.le_refl _) (fun p => C.hScanexp p.1 p.2)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine extAddFam ?_ rfl rfl (fun _ => Nat.le_refl _) (fun p => C.hShlim p.1 p.2.1 p.2.2)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hErrnoLocation (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hExtendsftf2 (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) C.hFloatsitf (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) (deadShgetc_ok onExit _ ctx .sysv)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  exact arm64ExtSound_empty symAddr floatscan_ccTable _

/-- Machine-linked `Arm64EnvCtx` for `TailAllocaBridge`: non-tail callees dispatch via `machEnvCtx`,
    while `symHexfloat` and `symScalbnl` carry their direct `V4CallSpec.withTailAlloca` contracts. -/
@[expose] def floatscanMachTailEnvCtx (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (stackOf : SymId → Nat) (ab : AllocaId → BitVec 64)
    (dq : Dfrac := .discarded) : Arm64EnvCtx where
  symAddr := symAddr
  callConvs := floatscan_ccTable
  calls sym cc spec :=
    if sym == symHexfloat then
      cc = 2 ∧ ∃ p, spec =
        V4CallSpec.withTailAlloca floatscan_l2.allocas ab (fsHexfloatV4Spec fPtr bufPtr tp bs p dq)
    else if sym == symScalbnl then
      cc = 9 ∧ spec = V4CallSpec.withTailAlloca floatscan_l2.allocas ab fsScalbnlV4Spec
    else
      (machEnvCtx onExit ctx (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs (some dq)) stackOf .sysv).calls
        sym cc spec
  callsInd := fun _ _ _ => False

/-- Bridge `FloatscanWpBlk` directly to `wpFnTerm arm64V4Arch .erased (floatscanMachTailEnvCtx ...)`. -/
theorem wpFnTerm_floatscan_to_machTailEnv
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {stackOf : SymId → Nat} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {dq : Dfrac}
    (hNonTail : Arm64ExtSound onExit ctx (floatscanEnvCtxNonTail symAddr fPtr bufPtr tp bs (some dq)) stackOf .sysv)
    (args : List Val) :
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bEntry args tailPost (some dq) ⊢
    wpFnTerm arm64V4Arch .erased
      (floatscanMachTailEnvCtx onExit ctx symAddr fPtr bufPtr tp bs stackOf ab dq)
      { tlsBase := 0#64 } floatscan_l2 ab post tailPost (fun o _ => onExit o) args := by
  have h := wpFnTerm_remapSyms arm64V4Arch .erased id id
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab (some dq))
    (floatscanMachTailEnvCtx onExit ctx symAddr fPtr bufPtr tp bs stackOf ab dq)
    { tlsBase := 0#64 } floatscan_l2 ab post tailPost (fun o _ => onExit o)
    (fun _ => rfl)
    (fun sym cc spec hCall => by
      change (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab (some dq)).calls sym cc spec at hCall
      change (floatscanMachTailEnvCtx onExit ctx symAddr fPtr bufPtr tp bs stackOf ab dq).calls sym cc spec
      dsimp only [floatscanEnvCtx, floatscanMachTailEnvCtx] at hCall ⊢
      by_cases h1 : (sym == symHexfloat) = true
      · simp only [h1, ↓reduceIte, fsHexfloatCallPred] at hCall ⊢; exact hCall
      · by_cases h2 : (sym == symScalbnl) = true
        · simp only [h1, h2] at hCall ⊢; exact hCall
        · simp only [h1, h2] at hCall ⊢
          intro vs
          exact Entails.trans (hCall vs)
            (prog_link_sound (arm64ProgLinked_empty hNonTail) sym cc vs (spec.post vs)))
    (fun _ _ _ h => h) args
  rw [remapV4Fn_id] at h
  exact h

/-! ## 3. `.rodata` Ownership & Constant Extraction Helpers (`floatscanRodataMem`) -/

/-- Persistent read-only ownership of all 7 `.rodata` constants referenced by `__floatscan`. -/
@[expose] def floatscanRodataMem (symAddr : SymId → BitVec 64) : SepProp :=
  ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗
  ptsTo (symAddr symCst16OneE9) .discarded cst16OneE9CanonAtom.bytes ∗
  ptsTo (symAddr symCst16Zero) .discarded cst16ZeroCanonAtom.bytes ∗
  ptsTo (symAddr symCst16One) .discarded cst16OneCanonAtom.bytes ∗
  ptsTo (symAddr symCst16Eps) .discarded cst16EpsCanonAtom.bytes ∗
  ptsTo (symAddr symCst16LdblMin) .discarded cst16LdblMinCanonAtom.bytes ∗
  ptsTo (symAddr symCst16LdblMax) .discarded cst16LdblMaxCanonAtom.bytes

instance instSepPersistentFloatscanRodataMem (symAddr : SymId → BitVec 64) :
    SepPersistent (floatscanRodataMem symAddr) := by
  unfold floatscanRodataMem; infer_instance

private theorem roDataAtom_full_ptsTo {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by decide) (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
    hnorel hlen (by omega)
  simp only [BitVec.add_zero, List.drop_zero, ← hlen, List.take_length] at h
  exact h

/-- Convert `FloatscanRodataBundle.canon.loaded pl` into `floatscanRodataMem (floatscanCanonSymAddr pl)`. -/
theorem floatscanRodataBundle_canon_loaded_to_mem (pl : LinkPlacement) :
    FloatscanRodataBundle.canon.loaded pl ⊢ floatscanRodataMem (floatscanCanonSymAddr pl) := by
  unfold FloatscanRodataBundle.loaded FloatscanRodataBundle.canon floatscanRodataMem floatscanCanonSymAddr
  exact sepConj_mono roDataAtom_full_ptsTo (sepConj_mono roDataAtom_full_ptsTo
    (sepConj_mono roDataAtom_full_ptsTo (sepConj_mono roDataAtom_full_ptsTo
    (sepConj_mono roDataAtom_full_ptsTo (sepConj_mono roDataAtom_full_ptsTo roDataAtom_full_ptsTo)))))

/-- Recombine AArch64 `ADRP` page address and `:lo12:` offset into the exact symbol address. -/
theorem bv64_page_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (a &&& 0xfffffffffffff000#64).toNat = (a.toNat / 4096) * 4096 := by
    have hshift : a &&& 0xfffffffffffff000#64 = (a >>> 12) <<< 12 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
        decide_true, Bool.true_and]
      by_cases hlt : i < 12
      · have h0 : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert i hlt; decide
        simp [hlt, h0]
      · have h1 : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert i hi hlt; decide
        have hsub : ¬ (i < 12) := hlt
        simp only [hsub, h1, Bool.and_true]
        exact congrArg a.getLsbD (by omega)
    rw [hshift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
    have ha := a.isLt
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (a &&& 0x0000000000000fff#64).toNat = a.toNat % 4096 := by
    have hmask : (0x0000000000000fff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 12 - 1) := by decide
    rw [hmask, BitVec.toNat_and]
    simpa using Nat.and_two_pow_sub_one_eq_mod a.toNat 12
  rw [BitVec.toNat_add, h1, h2]
  have ha := a.isLt
  have hdiv : a.toNat / 4096 * 4096 + a.toNat % 4096 = a.toNat := by omega
  rw [hdiv]; exact Nat.mod_eq_of_lt ha

theorem leBytes128_oneE9 : leBytes128 f128OneE9 = cst16OneE9CanonAtom.bytes := by decide
theorem leBytes128_zero : leBytes128 f128Zero = cst16ZeroCanonAtom.bytes := by decide
theorem leBytes128_one : leBytes128 f128One = cst16OneCanonAtom.bytes := by decide
theorem leBytes128_eps : leBytes128 f128Eps = cst16EpsCanonAtom.bytes := by decide
theorem leBytes128_ldblMin : leBytes128 f128LdblMin = cst16LdblMinCanonAtom.bytes := by decide
theorem leBytes128_ldblMax : leBytes128 f128LdblMax = cst16LdblMaxCanonAtom.bytes := by decide

private theorem pers_dup_extract {C P : SepProp} [SepPersistent C] (h : C ⊢ P) :
    C ⊢ P ∗ C := by
  have h1 : C ⊢ C ∗ emp := by sep_perm
  have h2 : C ∗ emp ⊢ C ∗ C ∗ emp := by rw [← pers_dup_left C emp]; exact Entails.refl _
  exact Entails.trans (Entails.trans h1 (Entails.trans h2 (by sep_perm)))
    (sepConj_mono h (Entails.refl _))

theorem floatscanRodataMem_oneE9 (symAddr : SymId → BitVec 64) :
    floatscanRodataMem symAddr ⊢
      ptsToU128 (symAddr symCst16OneE9) .discarded f128OneE9 ∗ floatscanRodataMem symAddr :=
  pers_dup_extract (by unfold floatscanRodataMem ptsToU128; rw [leBytes128_oneE9]
                       exact Entails.trans (by sep_perm : _ ⊢ ptsTo _ .discarded _ ∗ _) (sepConj_elim_left _ _))

theorem floatscanRodataMem_zero (symAddr : SymId → BitVec 64) :
    floatscanRodataMem symAddr ⊢
      ptsToU128 (symAddr symCst16Zero) .discarded f128Zero ∗ floatscanRodataMem symAddr :=
  pers_dup_extract (by unfold floatscanRodataMem ptsToU128; rw [leBytes128_zero]
                       exact Entails.trans (by sep_perm : _ ⊢ ptsTo _ .discarded _ ∗ _) (sepConj_elim_left _ _))

theorem floatscanRodataMem_one (symAddr : SymId → BitVec 64) :
    floatscanRodataMem symAddr ⊢
      ptsToU128 (symAddr symCst16One) .discarded f128One ∗ floatscanRodataMem symAddr :=
  pers_dup_extract (by unfold floatscanRodataMem ptsToU128; rw [leBytes128_one]
                       exact Entails.trans (by sep_perm : _ ⊢ ptsTo _ .discarded _ ∗ _) (sepConj_elim_left _ _))

theorem floatscanRodataMem_eps (symAddr : SymId → BitVec 64) :
    floatscanRodataMem symAddr ⊢
      ptsToU128 (symAddr symCst16Eps) .discarded f128Eps ∗ floatscanRodataMem symAddr :=
  pers_dup_extract (by unfold floatscanRodataMem ptsToU128; rw [leBytes128_eps]
                       exact Entails.trans (by sep_perm : _ ⊢ ptsTo _ .discarded _ ∗ _) (sepConj_elim_left _ _))

theorem floatscanRodataMem_ldblMin (symAddr : SymId → BitVec 64) :
    floatscanRodataMem symAddr ⊢
      ptsToU128 (symAddr symCst16LdblMin) .discarded f128LdblMin ∗ floatscanRodataMem symAddr :=
  pers_dup_extract (by unfold floatscanRodataMem ptsToU128; rw [leBytes128_ldblMin]
                       exact Entails.trans (by sep_perm : _ ⊢ ptsTo _ .discarded _ ∗ _) (sepConj_elim_left _ _))

theorem floatscanRodataMem_ldblMax (symAddr : SymId → BitVec 64) :
    floatscanRodataMem symAddr ⊢
      ptsToU128 (symAddr symCst16LdblMax) .discarded f128LdblMax ∗ floatscanRodataMem symAddr :=
  pers_dup_extract (by unfold floatscanRodataMem ptsToU128; rw [leBytes128_ldblMax]
                       exact Entails.trans (by sep_perm : _ ⊢ ptsTo _ .discarded _ ∗ _) (sepConj_elim_left _ _))

theorem decfloatP10s_bytes_eq :
    decfloatP10sCanonAtom.bytes =
      (List.ofFn fun i : Fin 8 => decfloatP10s i.val).flatMap leBytes32 := by decide

/-- Project the `i`-th `uint32_t` entry (`0 ≤ i < 8`) out of `p10s` `.rodata` as persistent `ptsToU32`. -/
theorem ptsTo_p10s_elem (base : BitVec 64) {i : Nat} (hi : i < 8) :
    ptsTo base .discarded decfloatP10sCanonAtom.bytes ⊢
      ptsToU32 (base + BitVec.ofNat 64 (4 * i)) .discarded (decfloatP10s i) := by
  let xs : List (BitVec 32) := List.ofFn fun j : Fin 8 => decfloatP10s j.val
  have henc : ∀ x ∈ xs, (leBytes32 x).length = 4 := fun _ _ => by simp [leBytes32]
  have hlen : xs.length = 8 := by simp [xs]
  have hi' : i < xs.length := by omega
  have hget : xs[i]'hi' = decfloatP10s i := by simp only [xs, List.getElem_ofFn]
  rw [decfloatP10s_bytes_eq]; unfold ptsToU32
  rw [ptsTo_flatMap_eq_PtsToArray henc (by rw [hlen]; omega), ← hget]
  exact Entails.trans (PtsToArray_focus_ro hi' rfl) (sepConj_elim_left _ _)

/-! ## 4. `8272`-Byte Local Alloca Layout, Splitters, & Reclaimers -/

theorem allocaRes_floatscan_eq (ab : AllocaId → BitVec 64) :
    allocaRes floatscan_l2.allocas ab =
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8272 ∗ emp) := rfl

/-- The two stack regions of `ab 0` (`8272` B) accessed by Phase 2 (`DecfloatScale`):
    `[+12..16)` = `bits` (read in `b189`) and `[+72..8264)` = `x[2048]` (`8192` B). -/
@[expose] def decfloatScaleStack (base : BitVec 64) (bits : BitVec 32)
    (arr : List (BitVec 32)) : SepProp :=
  ptsToU32 (base + 12#64) .full bits ∗ ptsToWords32 (base + 72#64) arr

/-- The remaining spill/padding regions of `ab 0` (`8272` B) untouched by Phase 2 and consumed by
    Phase 3 (`DecfloatRound`): `+0` (`-emin - bits`), `+4` (uninit `4`), `+8` (`emin`),
    `+16` (uninit `16`), `+32` (`sign`), `+36` (uninit `12`), `+48` (`0.0L`), `+64` (uninit `4`),
    `+68` (uninit `4`, zero-pad scratch if `z = 2047`), `+8264` (uninit `8`). -/
@[expose] def decfloatRoundCarryStack (base : BitVec 64) (bits emin sign : BitVec 32) : SepProp :=
  ptsToU32 base .full ((0#32 - emin) - bits) ∗
  ptsToUninit (base + 4#64) 4 ∗
  ptsToU32 (base + 8#64) .full emin ∗
  ptsToUninit (base + 16#64) 16 ∗
  ptsToU32 (base + 32#64) .full sign ∗
  ptsToUninit (base + 36#64) 12 ∗
  ptsToU128 (base + 48#64) .full f128Zero ∗
  ptsToUninit (base + 64#64) 4 ∗
  ptsToUninit (base + 68#64) 4 ∗
  ptsToUninit (base + 8264#64) 8

/-- Complete `8272`-byte local alloca state at Phase 1 → Phase 2 (`bStripZeros`) and
    Phase 2 → Phase 3 (`bAssemble4`). -/
@[expose] def decfloatHandoffStack (base : BitVec 64) (bits emin sign : BitVec 32)
    (arr : List (BitVec 32)) : SepProp :=
  decfloatScaleStack base bits arr ∗ decfloatRoundCarryStack base bits emin sign

private theorem carve_uninit_step {a1 a2 : BitVec 64} {m n k : Nat}
    (ha : a1 + BitVec.ofNat 64 m = a2) (hk : m + n = k) :
    ptsToUninit a1 k ⊢ ptsToUninit a1 m ∗ ptsToUninit a2 n :=
  spatial_ptsToUninit_carve_prefix rfl ha (by omega) (by omega)

/-- Split the `8272`-byte local alloca `ptsToUninit base 8272` into the 13 exact spill/ring chunks. -/
theorem floatscanAlloca_split (base : BitVec 64) :
    ptsToUninit base 8272 ⊢
      ptsToUninit base 4 ∗ ptsToUninit (base + 4#64) 4 ∗ ptsToUninit (base + 8#64) 4 ∗
      ptsToUninit (base + 12#64) 4 ∗ ptsToUninit (base + 16#64) 4 ∗ ptsToUninit (base + 20#64) 12 ∗
      ptsToUninit (base + 32#64) 4 ∗ ptsToUninit (base + 36#64) 12 ∗ ptsToUninit (base + 48#64) 16 ∗
      ptsToUninit (base + 64#64) 4 ∗ ptsToUninit (base + 68#64) 4 ∗
      ptsToUninit (base + 72#64) 8192 ∗ ptsToUninit (base + 8264#64) 8 := by
  have addA : ∀ (a b : Nat), (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
    intro a b; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
  refine Entails.trans (carve_uninit_step (m := 4) (n := 8268) rfl rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 8264) (addA 4 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 8260) (addA 8 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 8256) (addA 12 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 8252) (addA 16 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 12) (n := 8240) (addA 20 12) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 8236) (addA 32 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 12) (n := 8224) (addA 36 12) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 16) (n := 8208) (addA 48 16) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 8204) (addA 64 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (carve_uninit_step (m := 4) (n := 8200) (addA 68 4) rfl) (sepConj_mono (Entails.refl _) ?_)
  exact carve_uninit_step (m := 8192) (n := 8) (addA 72 8192) rfl

/-- Coalesce two adjacent `ptsToUninit` chunks. -/
theorem ptsToUninit_join {a1 a2 : BitVec 64} {m n : Nat}
    (hadj : a1 + BitVec.ofNat 64 m = a2) :
    (ptsToUninit a1 m ∗ ptsToUninit a2 n) ⊢ ptsToUninit a1 (m + n) :=
  AtomSep.ptsToUninit_coalesce_entails hadj

/-- Reclaim the `11` contiguous uninitialized chunks of `ab 0` back into `ptsToUninit base 8272`. -/
theorem floatscanStack_reclaim_uninit (base : BitVec 64) :
    (ptsToUninit base 4 ∗ ptsToUninit (base + 4#64) 4 ∗ ptsToUninit (base + 8#64) 4 ∗
     ptsToUninit (base + 12#64) 4 ∗ ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 16 ∗
     ptsToUninit (base + 48#64) 16 ∗ ptsToUninit (base + 64#64) 4 ∗ ptsToUninit (base + 68#64) 4 ∗
     ptsToUninit (base + 72#64) 8192 ∗ ptsToUninit (base + 8264#64) 8) ⊢
    ptsToUninit base 8272 := by
  have addA : ∀ (a b : Nat), (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
    intro a b; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
  have step : ∀ {P Q R : SepProp}, (P ⊢ Q) → (Q ⊢ R) → (P ⊢ R) := Entails.trans
  refine step (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (ptsToUninit_join (addA 72 8192))))))))))) ?_
  refine step (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (ptsToUninit_join (addA 68 4)))))))))) ?_
  refine step (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (ptsToUninit_join (addA 64 4))))))))) ?_
  refine step (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (ptsToUninit_join (addA 48 16)))))))) ?_
  refine step (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (ptsToUninit_join (addA 32 16))))))) ?_
  refine step (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (ptsToUninit_join (addA 16 16)))))) ?_
  refine step (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (ptsToUninit_join (addA 12 4))))) ?_
  refine step (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (ptsToUninit_join (addA 8 4)))) ?_
  refine step (sepConj_mono (Entails.refl _) (ptsToUninit_join (addA 4 4))) ?_
  exact ptsToUninit_join rfl

/-! ## 5. Phase-Handoff Pure Invariants & Postcondition Contracts -/

/-- Pure precondition at Phase 1 → Phase 2 (`bStripZeros` = `187`). -/
@[expose] def DecfloatPhase2Pre (arr : List (BitVec 32)) (kP : Nat)
    (rp32 bits emin sign : BitVec 32) : Prop :=
  arr.length = 2048 ∧ 1 ≤ kP ∧ kP ≤ 2045 ∧ arr.getD 0 0#32 ≠ 0#32 ∧
  (∀ i < kP, (arr.getD i 0#32).toNat < 1000000000) ∧
  HexfloatArgsValid bits emin sign ∧
  emin.toInt - 226 ≤ rp32.toInt ∧ rp32.toInt ≤ (-emin.toInt).tdiv 2

/-- Inductive ring invariant guaranteeing that if `b256`/`b258`/`b260` zero-pads at `z = 2047`
    (storing `0` into `ab 0 + 68` via `x + 4 * ((z + 1) & 0x7ff) - 4`), `arr[2047]` is already `0#32`
    from an earlier `z : 0 → 2047` shrink in `decfloatShiftLeftInner`. -/
@[expose] def Ring2047Inv (arr : List (BitVec 32)) (a z : Nat) : Prop :=
  a < 2048 ∧ z < 2048 ∧ a ≠ z ∧
  ((1024 ≤ a ∧ a ≤ z ∧ z ≤ 2047) → arr.getD 2047 0#32 = 0#32)

theorem ringPad2047_zero {arr : List (BitVec 32)} {a z i : Nat}
    (hInv : Ring2047Inv arr a z) (hz : z = 2047) (hi : i ≤ 3) (hEq : (a + i) % 2048 = z) :
    arr.getD 2047 0#32 = 0#32 := by
  rcases hInv with ⟨ha, _, _, h2047⟩; apply h2047; omega

/-- Pure precondition at Phase 2 → Phase 3 (`bAssemble4` = `254`). -/
@[expose] def DecfloatPhase3Pre (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign e2 : BitVec 32) : Prop :=
  arr.length = 2048 ∧ Ring2047Inv arr a z ∧
  (∀ k < (z + 2048 - a) % 2048, (ringGet arr (a + k)).toNat < 2 ^ 30) ∧
  HexfloatArgsValid bits emin sign ∧ -200000 ≤ e2.toInt ∧ e2.toInt ≤ 200000

/-- Top-level `wpBlockTerm` postcondition (before `|==> allocaRes ... ∗ _`) for `__floatscan`. -/
@[expose] def floatscanPost (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (pos : Nat) (shcnt : BitVec 64) (oldErrno prec pok : BitVec 32)
    (dq : Dfrac) : List Val → SepProp
  | [Val.v128 rv] =>
      let res := floatscanPure muslF128Ops (bs.drop pos) prec pok
      let rpos' := bufPtr + BitVec.ofNat 64 (pos + res.consumed)
      let shcnt' := if res.didResetShlim then bufPtr - rpos' else shcnt
      ⌜rv = res.retVal ∧ pos + res.consumed < bs.length⌝ ∗
      tpidrOwn .discarded tp ∗
      ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno) ∗
      shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
      ptsTo bufPtr dq bs
  | _ => ⌜False⌝

/-- Phase 3 (`DecfloatRound`) return postcondition (framed over `FILE *f` and `ptsTo bufPtr`). -/
@[expose] def decfloatRoundPost (tp : BitVec 64) (oldErrno : BitVec 32)
    (arr : List (BitVec 32)) (a z : Nat) (bits emin sign e2 : BitVec 32) : List Val → SepProp
  | [Val.v128 rv] =>
      let res := decfloatRound muslF128Ops arr a z bits emin sign e2
      ⌜rv = res.1⌝ ∗ tpidrOwn .discarded tp ∗
      ptsToU32 (tp - 0xa4#64) .full (res.2.getD oldErrno)
  | _ => ⌜False⌝

end

end VerifiedLibraries.Musl.Floatscan
