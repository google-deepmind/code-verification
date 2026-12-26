/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Floatscan.Defs
public import VerifiedLibraries.Musl.Proofs.Floatscan.Atoms
public import VerifiedLibraries.Musl.Proofs.Floatscan.RodataAtoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.V5
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.FloatscanHexfloatV4
import VerifiedLibraries.Musl.Proofs.Floatscan.HexfloatLoop
import VerifiedLibraries.Musl.Proofs.Floatscan.TailAllocaBridge

/-!
# Verified `hexfloat` (`VerifiedLibraries.Musl.Proofs.Floatscan.Hexfloat`)

ProofLib V5 (`MidProg`) machine-code verification of stock musl 1.2.5
`hexfloat(FILE *f, int bits, int emin, int sign, int pok)` (`392` AArch64 instructions, `81`
blocks, `176`-byte frame, `3` `.rodata` 16-byte constants), parameterized over caller-provided
`AbiCallOk` contracts for `scanexp`, `__shlim`, `___errno_location`, and the `12` IEEE-754
`binary128`/math helpers (`__floatsitf`, `__floatunsitf`, `__extenddftf2`, `__addtf3`,
`__subtf3`, `__multf3`, `__divtf3`, `__netf2`, `__getf2`, `copysignl`, `scalbn`, `scalbnl`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure

section Internal

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.FloatscanHexfloatV4

/-! ## 1. ProofLib V5 Environment, Callee `V4CallSpec`s, & Linking -/

private def hexfloatSym : SymId := 19

private def hexfloatSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0  => pl.symAddr "__floatsitf"
  | 1  => pl.symAddr "__shgetc"
  | 2  => pl.symAddr "__divtf3"
  | 3  => pl.symAddr "__multf3"
  | 4  => pl.symAddr "__addtf3"
  | 5  => pl.symAddr "__extenddftf2"
  | 6  => pl.atomAddr scanexpCanonId
  | 7  => pl.symAddr "___errno_location"
  | 8  => pl.atomAddr hexCst16LdblMaxCanonId
  | 9  => pl.atomAddr hexCst16LdblMinCanonId
  | 10 => pl.symAddr "__shlim"
  | 11 => pl.symAddr "__getf2"
  | 12 => pl.symAddr "__subtf3"
  | 13 => pl.atomAddr hexCst16ZeroCanonId
  | 14 => pl.symAddr "scalbn"
  | 15 => pl.symAddr "copysignl"
  | 16 => pl.symAddr "__netf2"
  | 17 => pl.symAddr "__floatunsitf"
  | 18 => pl.symAddr "scalbnl"
  | 19 => pl.atomAddr hexfloatCanonAtom.id
  | _  => 0#64

private def hexfloatStackOf (scanexpStack scalbnlStack : Nat) : SymId → Nat
  | 0  => 32
  | 1  => 0
  | 2  => 320
  | 3  => 256
  | 4  => 160
  | 5  => 32
  | 6  => scanexpStack
  | 7  => 0
  | 10 => 0
  | 11 => 48
  | 12 => 144
  | 14 => 0
  | 15 => 48
  | 16 => 48
  | 17 => 32
  | 18 => scalbnlStack
  | 19 => hexfloatStackNeed scanexpStack scalbnlStack
  | _  => 0

private abbrev hfFloatsitfV4Spec : V4CallSpec SepProp where
  cc := 1
  pre _ := emp
  post args rets :=
    match rets with
    | [.v128 r] => match args with
      | [.int .w64 a] => ⌜r = f128OfInt32 (a.truncate 32)⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfFloatunsitfV4Spec : V4CallSpec SepProp where
  cc := 1
  pre _ := emp
  post args rets :=
    match rets with
    | [.v128 r] => match args with
      | [.int .w64 a] => ⌜r = f128OfUInt32 (a.truncate 32)⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfShgetcV4Spec : V4CallSpec SepProp where
  cc := 2
  pre _ := ⌜False⌝
  post _ _ := ⌜False⌝

private abbrev hfDivV4Spec : V4CallSpec SepProp where
  cc := 3
  pre _ := emp
  post args rets :=
    match rets with
    | [.v128 r] => match args with
      | [.v128 a, .v128 b] => ⌜FsDivNoUnderflow a b → F128ResultEq (f128Div a b) r⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfMulV4Spec : V4CallSpec SepProp where
  cc := 3
  pre _ := emp
  post args rets :=
    match rets with
    | [.v128 r] => match args with
      | [.v128 a, .v128 b] => ⌜FsMulDomain a b → F128ResultEq (f128Mul a b) r⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfAddV4Spec : V4CallSpec SepProp where
  cc := 3
  pre _ := emp
  post args rets :=
    match rets with
    | [.v128 r] => match args with
      | [.v128 a, .v128 b] => ⌜F128ResultEq (f128Add a b) r⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfSubV4Spec : V4CallSpec SepProp where
  cc := 3
  pre _ := emp
  post args rets :=
    match rets with
    | [.v128 r] => match args with
      | [.v128 a, .v128 b] => ⌜F128ResultEq (f128Sub a b) r⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfCopysignlV4Spec : V4CallSpec SepProp where
  cc := 3
  pre _ := emp
  post args rets :=
    match rets with
    | [.v128 r] => match args with
      | [.v128 a, .v128 b] => ⌜r = f128Copysign a b⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfExtendV4Spec : V4CallSpec SepProp where
  cc := 4
  pre _ := emp
  post args rets :=
    match rets with
    | [.v128 r] => match args with
      | [.v128 a] => ⌜r = f64ToF128 (a.truncate 64)⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfScanexpV4Spec (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (shcnt : BitVec 64) (dq : Dfrac) (p : Nat) : V4CallSpec SepProp where
  cc := 5
  pre args :=
    match args with
    | [.int .w64 f, .int .w64 _] =>
      ⌜f = fPtr ∧ ShStringValid bufPtr bs p⌝ ∗
      shFileMem fPtr (bufPtr + BitVec.ofNat 64 p) 0xffffffffffffffff#64
        bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
      ptsTo bufPtr dq bs
    | _ => ⌜False⌝
  post args rets :=
    match rets with
    | [.int .w64 rv] => match args with
      | [.int .w64 _, .int .w64 pok64] =>
        let res := scanexpPure (bs.drop p) (pok64.truncate 32)
        ⌜rv = res.1 ∧ p + res.2 < bs.length⌝ ∗
        shFileMem fPtr (bufPtr + BitVec.ofNat 64 (p + res.2)) 0xffffffffffffffff#64
          bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
        ptsTo bufPtr dq bs
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfErrnoV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 6
  pre _ := tpidrOwn .discarded tp
  post _ rets :=
    match rets with
    | [.int .w64 r] => tpidrOwn .discarded tp ∗ ⌜r = tp - 0xa4#64⌝
    | _ => ⌜False⌝

private abbrev hfShlimV4Spec (fPtr bufPtr shcnt rpos' : BitVec 64) :
    V4CallSpec SepProp where
  cc := 7
  pre args :=
    match args with
    | [.int .w64 f, .int .w64 _] =>
      ⌜f = fPtr⌝ ∗
      shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt
    | _ => ⌜False⌝
  post args rets :=
    match rets with
    | [] => match args with
      | [.int .w64 _, .int .w64 lim] =>
        let shend' :=
          if lim ≠ 0#64 ∧ BitVec.slt lim (0xffffffffffffffff#64 - rpos')
          then rpos' + lim else 0xffffffffffffffff#64
        shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr shend' lim (bufPtr - rpos')
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfCmpGeV4Spec : V4CallSpec SepProp where
  cc := 8
  pre _ := emp
  post args rets :=
    match rets with
    | [.int .w64 r] => match args with
      | [.v128 a, .v128 b] => ⌜r = (f128CmpGe a b).zeroExtend 64⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfCmpLeV4Spec : V4CallSpec SepProp where
  cc := 8
  pre _ := emp
  post args rets :=
    match rets with
    | [.int .w64 r] => match args with
      | [.v128 a, .v128 b] => ⌜r = (f128CmpLe a b).zeroExtend 64⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfScalbnV4Spec : V4CallSpec SepProp where
  cc := 9
  pre _ := emp
  post args rets :=
    match rets with
    | [.v128 r] => match args with
      | [.int .w64 n64, .v128 x] =>
        ⌜r.truncate 64 = scalbnF64Model (x.truncate 64) (n64.truncate 32)⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private abbrev hfScalbnlV4Spec : V4CallSpec SepProp where
  cc := 9
  pre _ := emp
  post args rets :=
    match rets with
    | [.v128 r] => match args with
      | [.int .w64 n64, .v128 x] =>
        ⌜F128ResultEq (scalbnlModelStd x (n64.truncate 32)) r⌝
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private def hfV4Spec (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (pos : Nat) (shcnt : BitVec 64) (oldErrno : BitVec 32) (dq : Dfrac) : V4CallSpec SepProp where
  cc := 0
  pre args :=
    match args with
    | [.int .w64 f, .int .w64 b64, .int .w64 e64, .int .w64 s64, .int .w64 _] =>
      ⌜f = fPtr ∧ 2 ≤ pos ∧ ShStringValid bufPtr bs pos ∧
        HexfloatArgsValid (b64.truncate 32) (e64.truncate 32) (s64.truncate 32)⌝ ∗
      tpidrOwn .discarded tp ∗
      ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
      shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
        bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
      ptsTo bufPtr dq bs
    | _ => ⌜False⌝
  post args rets :=
    match args, rets with
    | [.int .w64 _, .int .w64 b64, .int .w64 e64, .int .w64 s64, .int .w64 p64], [.v128 rv] =>
      let res := hexfloatPure muslF128Ops (bs.drop pos)
        (b64.truncate 32) (e64.truncate 32) (s64.truncate 32) (p64.truncate 32)
      let rpos' := bufPtr + BitVec.ofNat 64 (pos - 2 + res.consumed)
      let shcnt' := if res.didResetShlim then bufPtr - rpos' else shcnt
      ⌜rv = res.retVal ∧ pos - 2 + res.consumed < bs.length⌝ ∗
      tpidrOwn .discarded tp ∗
      ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno) ∗
      shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
      ptsTo bufPtr dq bs
    | _, _ => ⌜False⌝

private abbrev hexfloatExt (pl : LinkPlacement) (fPtr bufPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (shcnt : BitVec 64) (dq : Dfrac) (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
  ((((((((((((((((Arm64EnvCtx.empty (hexfloatSymAddr pl) hexfloat_ccTable
    |>.withCall 0 1 hfFloatsitfV4Spec)
    |>.withCall 1 2 hfShgetcV4Spec)
    |>.withCall 2 3 hfDivV4Spec)
    |>.withCall 3 3 hfMulV4Spec)
    |>.withCall 4 3 hfAddV4Spec)
    |>.withCall 5 4 hfExtendV4Spec)
    |>.withCallFam 6 5 (hfScanexpV4Spec fPtr bufPtr bs shcnt dq))
    |>.withCall 7 6 (hfErrnoV4Spec tp))
    |>.withCallFam 10 7 (hfShlimV4Spec fPtr bufPtr shcnt))
    |>.withCall 11 8 hfCmpGeV4Spec)
    |>.withCall 12 3 hfSubV4Spec)
    |>.withCall 14 9 hfScalbnV4Spec)
    |>.withCall 15 3 hfCopysignlV4Spec)
    |>.withCall 16 8 hfCmpLeV4Spec)
    |>.withCall 17 1 hfFloatunsitfV4Spec)
    |>.withCall 18 9 (V4CallSpec.withTailAlloca hexfloat_l2.allocas ab hfScalbnlV4Spec))

section ExtLookups
variable (pl : LinkPlacement) (fPtr bufPtr tp : BitVec 64)
  (bs : List (BitVec 8)) (shcnt : BitVec 64) {dq : Dfrac} (ab : AllocaId → BitVec 64)

private theorem ext_scalbnl :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 18 9
      (V4CallSpec.withTailAlloca hexfloat_l2.allocas ab hfScalbnlV4Spec) :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_floatunsitf :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 17 1 hfFloatunsitfV4Spec :=
  Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_cmpLe :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 16 8 hfCmpLeV4Spec :=
  Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_copysignl :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 15 3 hfCopysignlV4Spec :=
  Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_scalbn :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 14 9 hfScalbnV4Spec :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_sub :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 12 3 hfSubV4Spec :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_cmpGe :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 11 8 hfCmpGeV4Spec :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_shlim (rpos' : BitVec 64) :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 10 7 (hfShlimV4Spec fPtr bufPtr shcnt rpos') :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rpos', rfl⟩

private theorem ext_errno :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 7 6 (hfErrnoV4Spec tp) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_scanexp (p : Nat) :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 6 5 (hfScanexpV4Spec fPtr bufPtr bs shcnt dq p) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, p, rfl⟩

private theorem ext_extend :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 5 4 hfExtendV4Spec :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_add :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 4 3 hfAddV4Spec :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_mul :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 3 3 hfMulV4Spec :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_div :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 2 3 hfDivV4Spec :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_floatsitf :
    (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab).calls 0 1 hfFloatsitfV4Spec :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩

end ExtLookups

private def hexfloatExtNonTail (pl : LinkPlacement) (fPtr bufPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (shcnt : BitVec 64) (dq : Dfrac) : Arm64EnvCtx :=
  (((((((((((((((Arm64EnvCtx.empty (hexfloatSymAddr pl) hexfloat_ccTable
    |>.withCall 0 1 hfFloatsitfV4Spec)
    |>.withCall 1 2 hfShgetcV4Spec)
    |>.withCall 2 3 hfDivV4Spec)
    |>.withCall 3 3 hfMulV4Spec)
    |>.withCall 4 3 hfAddV4Spec)
    |>.withCall 5 4 hfExtendV4Spec)
    |>.withCallFam 6 5 (hfScanexpV4Spec fPtr bufPtr bs shcnt dq))
    |>.withCall 7 6 (hfErrnoV4Spec tp))
    |>.withCallFam 10 7 (hfShlimV4Spec fPtr bufPtr shcnt))
    |>.withCall 11 8 hfCmpGeV4Spec)
    |>.withCall 12 3 hfSubV4Spec)
    |>.withCall 14 9 hfScalbnV4Spec)
    |>.withCall 15 3 hfCopysignlV4Spec)
    |>.withCall 16 8 hfCmpLeV4Spec)
    |>.withCall 17 1 hfFloatunsitfV4Spec)

private theorem abiCallOk_shlim_of_mem {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} {fPtr bufPtr rpos' shcnt : BitVec 64}
    (h : AbiCallOk onExit addr ctx (shlimSpec fPtr rpos' 0xffffffffffffffff#64 bufPtr) .sysv) :
    AbiCallOk onExit addr ctx
      { shlimSpec fPtr rpos' 0xffffffffffffffff#64 bufPtr with
        pre := fun rb => ⌜rb.x0 = fPtr⌝ ∗
          shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt }
      .sysv := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  have hPush :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0 = fPtr⌝ ∗ shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt)) ⊢
      |==> (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (shlimSpec fPtr rpos' 0xffffffffffffffff#64 bufPtr).pre rb) := by
    dsimp only [shlimSpec]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (shFileMem_to_preShlim fPtr rpos' 0xffffffffffffffff#64 bufPtr
        0xffffffffffffffff#64 0#64 shcnt))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _)
  exact Reaches.bupd_left hPush (h rb cap hsp hcap)

private theorem hexfloat_ext_nonTail_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {shcnt : BitVec 64}
    {scanexpStack scalbnlStack : Nat}
    (hFloatsitf : AbiCallOk onExit (pl.symAddr "__floatsitf") ctx (fsFloatsitfSpec 32))
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fsDivSpec 320))
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fsMulSpec 256))
    (hAdd : AbiCallOk onExit (pl.symAddr "__addtf3") ctx (fsAddSpec 160))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (fsExtenddftf2Spec 32))
    {dq : Dfrac}
    (hScanexp : ∀ p : Nat, AbiCallOk onExit (pl.atomAddr scanexpCanonId) ctx
      (scanexpSpec fPtr bufPtr bs p shcnt scanexpStack dq))
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx (fsErrnoLocationSpec tp 0))
    (hShlim : ∀ rpos' : BitVec 64, AbiCallOk onExit (pl.symAddr "__shlim") ctx
      (shlimSpec fPtr rpos' 0xffffffffffffffff#64 bufPtr))
    (hGetf2 : AbiCallOk onExit (pl.symAddr "__getf2") ctx (fsCmpGeSpec 48))
    (hSub : AbiCallOk onExit (pl.symAddr "__subtf3") ctx (fsSubSpec 144))
    (hScalbn : AbiCallOk onExit (pl.symAddr "scalbn") ctx (fsScalbnSpec 0))
    (hCopysignl : AbiCallOk onExit (pl.symAddr "copysignl") ctx (fsCopysignlSpec 48))
    (hNetf2 : AbiCallOk onExit (pl.symAddr "__netf2") ctx (fsCmpLeSpec 48))
    (hFloatunsitf : AbiCallOk onExit (pl.symAddr "__floatunsitf") ctx (fsFloatunsitfSpec 32)) :
    Arm64ExtSound onExit ctx (hexfloatExtNonTail pl fPtr bufPtr tp bs shcnt dq)
      (hexfloatStackOf scanexpStack scalbnlStack) .sysv := by
  unfold hexfloatExtNonTail
  have h0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
    (hexfloatSymAddr pl) hexfloat_ccTable (hexfloatStackOf scanexpStack scalbnlStack)
  have h1 := arm64ExtSound_withCall (sym := 0) (ccId := 1) h0
    (cc := aapcs64CallConv 1 0 0 1 false)
    (sig := { argLocs := [.x 0], retLocs := [.v 0], stackNeed := 32, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 0 1 false) (stackNeed := 32)
      (v4Spec := hfFloatsitfV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) hFloatsitf)
  have h2 := arm64ExtSound_withCall (sym := 1) (ccId := 2) h1
    (cc := aapcs64CallConv 1 1 0 0 false)
    (sig := { argLocs := [.x 0], retLocs := [.x 0], stackNeed := 0, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 1 0 0 false) (stackNeed := 0)
      (v4Spec := hfShgetcV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) (deadShgetc_ok onExit (pl.symAddr "__shgetc") ctx .sysv))
  have h3 := arm64ExtSound_withCall (sym := 2) (ccId := 3) h2
    (cc := aapcs64CallConv 0 0 2 1 false)
    (sig := { argLocs := [.v 0, .v 1], retLocs := [.v 0], stackNeed := 320, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 2 1 false) (stackNeed := 320)
      (v4Spec := hfDivV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) hDiv)
  have h4 := arm64ExtSound_withCall (sym := 3) (ccId := 3) h3
    (cc := aapcs64CallConv 0 0 2 1 false)
    (sig := { argLocs := [.v 0, .v 1], retLocs := [.v 0], stackNeed := 256, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 2 1 false) (stackNeed := 256)
      (v4Spec := hfMulV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) hMul)
  have h5 := arm64ExtSound_withCall (sym := 4) (ccId := 3) h4
    (cc := aapcs64CallConv 0 0 2 1 false)
    (sig := { argLocs := [.v 0, .v 1], retLocs := [.v 0], stackNeed := 160, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 2 1 false) (stackNeed := 160)
      (v4Spec := hfAddV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) hAdd)
  have h6 := arm64ExtSound_withCall (sym := 5) (ccId := 4) h5
    (cc := aapcs64CallConv 0 0 1 1 false)
    (sig := { argLocs := [.v 0], retLocs := [.v 0], stackNeed := 32, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 1 1 false) (stackNeed := 32)
      (v4Spec := hfExtendV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) hExt)
  have h7 := arm64ExtSound_withCallFam (sym := 6) (ccId := 5) h6
    (cc := aapcs64CallConv 2 1 0 0 false)
    (sig := { argLocs := [.x 0, .x 1], retLocs := [.x 0], stackNeed := scanexpStack, flavor := .sysv })
    rfl rfl (fun p => abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 1 0 0 false) (stackNeed := scanexpStack)
      (v4Spec := hfScanexpV4Spec fPtr bufPtr bs shcnt dq p) rfl (Nat.le_refl _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hScanexp p))
  have h8 := arm64ExtSound_withCall (sym := 7) (ccId := 6) h7
    (cc := aapcs64CallConv 0 1 0 0 false)
    (sig := { argLocs := [], retLocs := [.x 0], stackNeed := 0, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 1 0 0 false) (stackNeed := 0)
      (v4Spec := hfErrnoV4Spec tp) rfl (Nat.le_refl _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hErrno)
  have h9 := arm64ExtSound_withCallFam (sym := 10) (ccId := 7) h8
    (cc := aapcs64CallConv 2 0 0 0 false)
    (sig := { argLocs := [.x 0, .x 1], retLocs := [], stackNeed := 0, flavor := .sysv })
    rfl rfl (fun rpos' => abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 0 0 0 false) (stackNeed := 0)
      (v4Spec := hfShlimV4Spec fPtr bufPtr shcnt rpos') rfl (Nat.le_refl _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (abiCallOk_shlim_of_mem (hShlim rpos')))
  have h10 := arm64ExtSound_withCall (sym := 11) (ccId := 8) h9
    (cc := aapcs64CallConv 0 1 2 0 false)
    (sig := { argLocs := [.v 0, .v 1], retLocs := [.x 0], stackNeed := 48, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 1 2 0 false) (stackNeed := 48)
      (v4Spec := hfCmpGeV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) hGetf2)
  have h11 := arm64ExtSound_withCall (sym := 12) (ccId := 3) h10
    (cc := aapcs64CallConv 0 0 2 1 false)
    (sig := { argLocs := [.v 0, .v 1], retLocs := [.v 0], stackNeed := 144, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 2 1 false) (stackNeed := 144)
      (v4Spec := hfSubV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) hSub)
  have h12 := arm64ExtSound_withCall (sym := 14) (ccId := 9) h11
    (cc := aapcs64CallConv 1 0 1 1 false)
    (sig := { argLocs := [.x 0, .v 0], retLocs := [.v 0], stackNeed := 0, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 1 1 false) (stackNeed := 0)
      (v4Spec := hfScalbnV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) hScalbn)
  have h13 := arm64ExtSound_withCall (sym := 15) (ccId := 3) h12
    (cc := aapcs64CallConv 0 0 2 1 false)
    (sig := { argLocs := [.v 0, .v 1], retLocs := [.v 0], stackNeed := 48, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 2 1 false) (stackNeed := 48)
      (v4Spec := hfCopysignlV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) hCopysignl)
  have h14 := arm64ExtSound_withCall (sym := 16) (ccId := 8) h13
    (cc := aapcs64CallConv 0 1 2 0 false)
    (sig := { argLocs := [.v 0, .v 1], retLocs := [.x 0], stackNeed := 48, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 1 2 0 false) (stackNeed := 48)
      (v4Spec := hfCmpLeV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) hNetf2)
  exact arm64ExtSound_withCall (sym := 17) (ccId := 1) h14
    (cc := aapcs64CallConv 1 0 0 1 false)
    (sig := { argLocs := [.x 0], retLocs := [.v 0], stackNeed := 32, flavor := .sysv })
    rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 0 1 false) (stackNeed := 32)
      (v4Spec := hfFloatunsitfV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _) hFloatunsitf)

/-! ## 2. Block-Level `MidBlockCtx`, Stack Helpers, & Bottom-Up WP Proofs -/

private structure HexBlockCtx where
  ext : Arm64EnvCtx
  cfg : Arm64CallCfg
  onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop
  fn : V4Fn
  ab : AllocaId → BitVec 64
  post : List Val → SepProp
  tailPost : List Val → SepProp

private abbrev HexBlockCtx.wpBlk (c : HexBlockCtx) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased c.ext c.cfg c.fn c.ab c.post c.tailPost c.onExit blk args

private abbrev HexBlockCtx.wpFn (c : HexBlockCtx) (args : List Val) : SepProp :=
  wpFnTerm arm64V4Arch .erased c.ext c.cfg c.fn c.ab c.post c.tailPost c.onExit args

private abbrev HexCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    (dq : Dfrac) (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    HexBlockCtx where
  ext := hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab
  cfg := { tlsBase := tp }
  onExit := fun o _ => onExit o
  fn := hexfloat_l2
  ab := ab
  post := fun rets => |==> (allocaRes hexfloat_l2.allocas ab ∗ post rets)
  tailPost := fun rets => |==> post rets

theorem arm64_wpOps_call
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

theorem arm64_wpOps_call_emp
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp} {Pre : SepProp}
    (hExt : ext.calls sym cc spec)
    (hEmp : spec.pre (envGetList env argVars) = emp)
    (hCont : ∀ rets, (spec.post (envGetList env argVars) rets ∗ Pre) ⊢
        wpOps arm64V4Arch .erased ext cfg ab onExit rest (rets.reverse ++ env) k) :
    Pre ⊢ wpOps arm64V4Arch .erased ext cfg ab onExit (.call sym cc argVars :: rest) env k :=
  arm64_wpOps_call hExt
    (Entails.trans (by sep_perm : Pre ⊢ emp ∗ Pre) (by rw [hEmp]; exact Entails.refl _)) hCont

theorem arm64_wpTerm_tailCall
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

local macro "hex_call_emp" h:term : tactic =>
  `(tactic| (refine arm64_wpOps_call_emp $h rfl ?_;
             dsimp only [envGetList, envGet, List.getD, List.reverse, List.append,
               hfFloatsitfV4Spec, hfFloatunsitfV4Spec, hfDivV4Spec, hfMulV4Spec, hfAddV4Spec,
               hfSubV4Spec, hfCopysignlV4Spec, hfExtendV4Spec, hfCmpGeV4Spec, hfCmpLeV4Spec,
               hfScalbnV4Spec]))

private def hexRodata (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr hexCst16ZeroCanonId) .discarded (leBytes128 f128Zero) ∗
  ptsTo (pl.atomAddr hexCst16LdblMinCanonId) .discarded (leBytes128 f128LdblMin) ∗
  ptsTo (pl.atomAddr hexCst16LdblMaxCanonId) .discarded (leBytes128 f128LdblMax)

private instance instSepPersistentHexRodata (pl : LinkPlacement) :
    SepPersistent (hexRodata pl) := by
  unfold hexRodata; infer_instance

private def slot128 (addr : BitVec 64) : Option (BitVec 128) → SepProp
  | none => ptsToUninit addr 16
  | some v => ptsTo addr .full (leBytes128 v)

private theorem arm64_wpOps_store_slot128
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {F : SepProp} {a : BitVec 64} {vOpt : Option (BitVec 128)} {v : BitVec 128}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .v128 v)
    (hCont : (ptsTo a .full (leBytes128 v) ∗ F) ⊢
        wpOps arm64V4Arch .erased ext cfg ab onExit rest env k) :
    (slot128 a vOpt ∗ F) ⊢
      wpOps arm64V4Arch .erased ext cfg ab onExit (.store .w128 addrVar valVar :: rest) env k := by
  cases vOpt with
  | none =>
    dsimp only [slot128]
    exact ProofLib.Core.V5.wpOps_store_uninit_exact_pulled_erased (A := arm64V4Arch) (w := .w128)
      (a := a) (v := .v128 v) (F := F) rfl hAddr hVal (by simpa [Val.encodeLE] using hCont)
  | some old =>
    dsimp only [slot128]
    exact ProofLib.Core.V5.wpOps_store_full_pulled_erased (A := arm64V4Arch) (w := .w128)
      (a := a) (oldBs := leBytes128 old) (v := .v128 v) (F := F) rfl hAddr hVal
      (by simp [leBytes128, MemW.bytes]) (by simpa [Val.encodeLE] using hCont)

private abbrev hexStack (ab : AllocaId → BitVec 64)
    (vBits : BitVec 32) (vBias : BitVec 128) (vScratch : Option (BitVec 128))
    (vScale : BitVec 128) (vY : Option (BitVec 128)) : SepProp :=
  ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
  ptsToUninit (ab 0) 12 ∗
  ptsToU32 (ab 0 + 12#64) .full vBits ∗
  ptsTo (ab 0 + 16#64) .full (leBytes128 vBias) ∗
  slot128 (ab 0 + 32#64) vScratch ∗
  ptsTo (ab 0 + 48#64) .full (leBytes128 vScale) ∗
  slot128 (ab 0 + 64#64) vY

private theorem hexStack_reclaim (ab : AllocaId → BitVec 64)
    (vBits : BitVec 32) (vBias : BitVec 128) (vScratch : Option (BitVec 128))
    (vScale : BitVec 128) (vY : Option (BitVec 128)) :
    hexStack ab vBits vBias vScratch vScale vY ⊢
      |==> allocaRes hexfloat_l2.allocas ab := by
  cases vScratch <;> cases vY <;>
  · dsimp only [hexStack, slot128]
    refine Entails.trans (by sep_perm : _ ⊢ _ ∗ emp) ?_
    refine Entails.trans ?_ (bupd_mono (by sep_perm :
        (allocaRes hexfloat_l2.allocas ab ∗ emp) ⊢ allocaRes hexfloat_l2.allocas ab))
    prog_reclaim

private theorem fp_sub32_eq (base : BitVec 64) :
    base + 80#64 + 0xffffffffffffffe0#64 = base + 48#64 := by bv_omega

private theorem fp_sub16_eq (base : BitVec 64) :
    base + 80#64 + 0xfffffffffffffff0#64 = base + 64#64 := by bv_omega

private theorem fp_sub32_add16_eq (base : BitVec 64) :
    base + 48#64 + 16#64 = base + 64#64 := by bv_omega

private theorem adrp_add_eq (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hAnd : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0xfff#64) = 0#64 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    have h0 : (0xfffffffffffff000#64)[i] = false ∨ (0xfff#64)[i] = false := by
      revert i hi; decide
    rcases h0 with h | h <;> simp [h]
  have hOr : (a &&& 0xfffffffffffff000#64) ||| (a &&& 0xfff#64) = a := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_or, BitVec.getElem_and]
    have h1 : (0xfffffffffffff000#64)[i] = true ∨ (0xfff#64)[i] = true := by
      revert i hi; decide
    rcases h1 with h | h <;> (cases a[i] <;> simp [h])
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hAnd, hOr]

private theorem hex_symAddr_zero (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) :
    arm64V4Arch.symAddr (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab) 13 =
    pl.atomAddr hexCst16ZeroCanonId := rfl

private theorem hex_symAddr_min (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) :
    arm64V4Arch.symAddr (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab) 9 =
    pl.atomAddr hexCst16LdblMinCanonId := rfl

private theorem hex_symAddr_max (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) :
    arm64V4Arch.symAddr (hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab) 8 =
    pl.atomAddr hexCst16LdblMaxCanonId := rfl

private theorem and_one_truncate32_iff (x : BitVec 64) :
    (x.truncate 32 &&& 1#32) = 0#32 ↔ (x &&& 1#64) = 0#64 := by
  constructor <;> intro h <;> apply BitVec.eq_of_getElem_eq <;> intro i hi
  · have h0 := congrArg (fun v : BitVec 32 => v[0]) h
    simp only [BitVec.getElem_and, BitVec.getElem_zero, BitVec.getElem_setWidth] at h0 ⊢
    by_cases hi0 : i = 0
    · subst hi0; simpa using h0
    · have : (1#64)[i] = false := by clear h0 h x; revert i hi hi0; decide
      simp [this]
  · have h0 := congrArg (fun v : BitVec 64 => v[0]) h
    simp only [BitVec.getElem_and, BitVec.getElem_zero, BitVec.getElem_setWidth] at h0 ⊢
    by_cases hi0 : i = 0
    · subst hi0; simpa using h0
    · have : (1#32)[i] = false := by clear h0 h x; revert i hi hi0; decide
      simp [this]

private theorem msb_truncate32_iff_and_bit31 (x : BitVec 64) :
    (x.truncate 32).msb = true ↔ (x &&& 0x80000000#64) ≠ 0#64 := by
  rw [BitVec.msb_eq_getLsbD_last]
  have hBit : (x.truncate 32).getLsbD 31 = x[31] := by
    rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp [BitVec.getElem_setWidth]
  rw [hBit]
  constructor
  · intro hT hZ
    have h31 := congrArg (fun v : BitVec 64 => v[31]) hZ
    simp only [BitVec.getElem_and, BitVec.getElem_zero, hT] at h31
    exact Bool.noConfusion h31
  · intro hNe
    cases hx : x[31]
    · exfalso
      apply hNe
      apply BitVec.eq_of_getElem_eq; intro i hi
      simp only [BitVec.getElem_and, BitVec.getElem_zero]
      by_cases h31 : i = 31
      · subst h31; simp [hx]
      · have : (0x80000000#64)[i] = false := by clear hBit hx hNe x; revert i hi h31; decide
        simp [this]
    · rfl

private theorem word128OfBytesLE_take_leBytes128 (v : BitVec 128) :
    Arm64.word128OfBytesLE (List.take MemW.w128.bytes (List.drop 0 (leBytes128 v))) 0 = v := by
  have hLen : (leBytes128 v).length = 16 := by simp [leBytes128]
  have hTake : List.take MemW.w128.bytes (List.drop 0 (leBytes128 v)) = leBytes128 v := by
    simp only [List.drop_zero, MemW.bytes]
    exact List.take_of_length_le (by omega)
  rw [hTake]
  exact AtomSep.Pure.word128OfBytesLE_leBytes128 v

private theorem f128OfInt32_sign_lo64_zero {sign : BitVec 32}
    (hSign : sign = 1#32 ∨ sign = BitVec.ofInt 32 (-1)) :
    (f128OfInt32 sign).extractLsb' 0 64 = 0#64 := by
  rcases hSign with rfl | rfl
  · rw [f128OfInt32_one]; rfl
  · have hEq : f128OfInt32 (BitVec.ofInt 32 (-1)) =
        (0x3fff000000000000#64 ||| 0x8000000000000000#64) ++ 0#64 := by
      unfold f128OfInt32
      change (0x3fff0000000000000000000000000000#128 ||| (1#128 <<< 127)) = _
      apply BitVec.eq_of_getElem_eq; intro i hi
      revert i hi; decide
    rw [hEq]; decide

private theorem elim_rets_v128 {P : SepProp} {Q : List Val → SepProp}
    {f : BitVec 128 → SepProp}
    (h : ∀ r : BitVec 128, (f r ∗ P) ⊢ Q [.v128 r]) :
    ∀ rets : List Val, ((match rets with | [.v128 r] => f r | _ => ⌜False⌝) ∗ P) ⊢ Q rets := by
  intro rets
  cases rets with
  | nil => exact pure_sepConj_elim_left False.elim
  | cons a rest =>
    cases a with
    | v128 r =>
      cases rest with
      | nil => exact h r
      | cons _ _ => exact pure_sepConj_elim_left False.elim
    | int _ _ | bool _ => exact pure_sepConj_elim_left False.elim

private theorem elim_rets_w64 {P : SepProp} {Q : List Val → SepProp}
    {f : BitVec 64 → SepProp}
    (h : ∀ r : BitVec 64, (f r ∗ P) ⊢ Q [.int .w64 r]) :
    ∀ rets : List Val, ((match rets with | [.int .w64 r] => f r | _ => ⌜False⌝) ∗ P) ⊢ Q rets := by
  intro rets
  cases rets with
  | nil => exact pure_sepConj_elim_left False.elim
  | cons a rest =>
    cases a with
    | int w r =>
      cases w with
      | w64 =>
        cases rest with
        | nil => exact h r
        | cons _ _ => exact pure_sepConj_elim_left False.elim
      | w8 | w16 | w32 => exact pure_sepConj_elim_left False.elim
    | v128 _ | bool _ => exact pure_sepConj_elim_left False.elim

private theorem elim_rets_nil {P : SepProp} {Q : List Val → SepProp}
    {f : SepProp} (h : (f ∗ P) ⊢ Q []) :
    ∀ rets : List Val, ((match rets with | [] => f | _ => ⌜False⌝) ∗ P) ⊢ Q rets := by
  intro rets
  cases rets with
  | nil => exact h
  | cons _ _ => exact pure_sepConj_elim_left False.elim

private theorem wp_B65
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (vBits : BitVec 32) (vBias : BitVec 128) (vScratch : Option (BitVec 128))
    (vScale : BitVec 128) (vY : Option (BitVec 128)) (rv : BitVec 128) :
    (hexStack ab vBits vBias vScratch vScale vY ∗ post [.v128 rv]) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 65 [.v128 rv] := by
  prog_steps
  exact Entails.trans (sepConj_mono (hexStack_reclaim ab vBits vBias vScratch vScale vY) (Entails.refl _))
    (bupd_frame_r _ _)

private theorem wp_B64
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (vBits : BitVec 32) (vBias : BitVec 128) (vScratch : Option (BitVec 128))
    (vScale : BitVec 128) (vY : Option (BitVec 128))
    (sign64 : BitVec 64) (hSign : sign64.truncate 32 = 1#32 ∨ sign64.truncate 32 = BitVec.ofInt 32 (-1)) :
    (hexStack ab vBits vBias vScratch vScale vY ∗
     post [.v128 (f128SignMulF64 (sign64.truncate 32) 0#64)]) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 64 [.int .w64 sign64] := by
  prog_steps_block
  hex_call_emp (ext_extend pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun r => pure_sepConj_elim_left fun hr => ?_
  subst hr
  prog_steps 1
  have hTr128 : ∀ x : BitVec 64, (BitVec.zeroExtend 128 x).truncate 64 = x := fun _ => by bv_omega
  rw [hTr128, hTr128, show (0#128 : BitVec 128).truncate 64 = 0#64 from rfl,
    hexfloat_sign_zero_f64 hSign]
  exact wp_B65 onExit pl fPtr bufPtr tp bs shcnt ab post vBits vBias vScratch vScale vY _

private theorem wp_B80
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (vBits : BitVec 32) (vBias : BitVec 128) (vScratch : Option (BitVec 128))
    (vScale yFinal : BitVec 128)
    (e2 : BitVec 64) (hNotNaN : f128IsNaN yFinal = false) :
    (hexStack ab vBits vBias vScratch vScale (some yFinal) ∗
     post [.v128 (scalbnlModelStd yFinal (e2.truncate 32))]) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 80
        [.int .w64 e2, .int .w64 (ab 0 + 80#64)] := by
  dsimp only [hexStack, slot128]
  prog_steps_block
  refine Entails.trans (sepConj_mono (hexStack_reclaim ab vBits vBias vScratch vScale (some yFinal)) (Entails.refl _)) ?_
  refine arm64_wpTerm_tailCall (ext_scalbnl pl fPtr bufPtr tp bs shcnt ab)
    (F := post [.v128 (scalbnlModelStd yFinal (e2.truncate 32))])
    (by dsimp only [V4CallSpec.withTailAlloca, hfScalbnlV4Spec]; sep_perm) ?_
  dsimp only [envGetList, envGet, List.getD, V4CallSpec.withTailAlloca, hfScalbnlV4Spec]
  refine elim_rets_v128 fun r => pure_sepConj_elim_left fun hr => ?_
  have hTrunc : ((e2.truncate 32).zeroExtend 64).truncate 32 = e2.truncate 32 := by bv_omega
  rw [hTrunc] at hr
  have hEq : r = scalbnlModelStd yFinal (e2.truncate 32) :=
    f128ResultEq_eq_of_not_nan hr (f128IsNaN_scalbnlModelStd_of_not_nan (e2.truncate 32) hNotNaN)
  subst hEq
  exact bupd_intro _

private theorem wp_B78
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (vBits : BitVec 32) (bias : BitVec 128) (vScratch : Option (BitVec 128))
    (vScale fracR : BitVec 128)
    (oldErrno : BitVec 32) (sign64 e2 mant64 : BitVec 64)
    (hSign : sign64.truncate 32 = 1#32 ∨ sign64.truncate 32 = BitVec.ofInt 32 (-1))
    (hBiasExp : (f128Exp bias).toNat ≤ 17406)
    (hFracExp : (f128Exp fracR).toNat ≤ 17000)
    (F : SepProp)
    (hPost :
      let signF := f128OfInt32 (sign64.truncate 32)
      let yMant := f128Mul signF (f128OfUInt32 (mant64.truncate 32))
      let yFrac := f128Mul signF fracR
      let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
      let isErr := f128CmpLe yFinal f128Zero == 0#32
      (tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full (if isErr then 34#32 else oldErrno) ∗ F) ⊢
        post [.v128 (scalbnlModelStd yFinal (e2.truncate 32))]) :
    (hexRodata pl ∗
     hexStack ab vBits bias vScratch vScale (some fracR) ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 78
        [.int .w64 sign64, .int .w64 e2, .int .w64 (ab 0 + 80#64),
         .int .w64 (pl.atomAddr hexCst16ZeroCanonId &&& 0xfffffffffffff000#64),
         .int .w64 mant64] := by
  dsimp only [hexRodata, hexStack]
  change (ptsTo (pl.atomAddr hexCst16ZeroCanonId) .discarded (leBytes128 f128Zero) ∗
      ptsTo (pl.atomAddr hexCst16LdblMinCanonId) .discarded (leBytes128 f128LdblMin) ∗
      ptsTo (pl.atomAddr hexCst16LdblMaxCanonId) .discarded (leBytes128 f128LdblMax)) ∗
    (⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 12 ∗
      ptsToU32 (ab 0 + 12#64) .full vBits ∗ ptsTo (ab 0 + 16#64) .full (leBytes128 bias) ∗
      slot128 (ab 0 + 32#64) vScratch ∗ ptsTo (ab 0 + 48#64) .full (leBytes128 vScale) ∗
      ptsTo (ab 0 + 64#64) .full (leBytes128 fracR)) ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F ⊢ _
  have hSignExp : (f128Exp (f128OfInt32 (sign64.truncate 32))).toNat = 16383 :=
    f128Exp_ofInt32_sign hSign
  have hMantExp : (f128Exp (f128OfUInt32 (mant64.truncate 32))).toNat ≤ 16414 :=
    f128Exp_ofUInt32_le _
  have hSignLo : (f128OfInt32 (sign64.truncate 32)).extractLsb' 0 64 = 0#64 :=
    f128OfInt32_sign_lo64_zero hSign
  have hYMantExp : (f128Exp (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32)))).toNat ≤ 16418 :=
    f128Exp_f128Mul_le (E1 := 16383) (E2 := 16414) (Nat.le_of_eq hSignExp) hMantExp (by omega) (by omega) (by decide)
  have hT1Exp : (f128Exp (f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32))))).toNat ≤ 17409 :=
    f128Exp_f128Add_le (E := 17406) hBiasExp (Nat.le_trans hYMantExp (by omega)) (by omega) (by omega)
  have hYFracExp : (f128Exp (f128Mul (f128OfInt32 (sign64.truncate 32)) fracR)).toNat ≤ 17004 :=
    f128Exp_f128Mul_le (E1 := 16383) (E2 := 17000) (Nat.le_of_eq hSignExp) hFracExp (by omega) (by omega) (by decide)
  have hT2Exp : (f128Exp (f128Add (f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32))))
      (f128Mul (f128OfInt32 (sign64.truncate 32)) fracR))).toNat ≤ 17412 :=
    f128Exp_f128Add_le (E := 17409) hT1Exp (Nat.le_trans hYFracExp (by omega)) (by omega) (by omega)
  have hYFinExp : (f128Exp (f128Sub (f128Add (f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32))))
      (f128Mul (f128OfInt32 (sign64.truncate 32)) fracR)) bias)).toNat ≤ 17415 :=
    f128Exp_f128Sub_le (E := 17412) hT2Exp (Nat.le_trans hBiasExp (by omega)) (by omega) (by omega)
  prog_steps_block
  hex_call_emp (ext_floatsitf pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun rSign => pure_sepConj_elim_left fun hrSign => ?_
  have hrSign' : rSign = f128OfInt32 (sign64.truncate 32) := by
    have h2 : ((sign64.truncate 32).zeroExtend 64).truncate 32 = sign64.truncate 32 := by bv_omega
    simpa [h2] using hrSign
  subst hrSign'
  prog_steps_block
  hex_call_emp (ext_floatunsitf pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun rMant => pure_sepConj_elim_left fun hrMant => ?_
  have hrMant' : rMant = f128OfUInt32 (mant64.truncate 32) := by
    have h2 : ((mant64.truncate 32).zeroExtend 64).truncate 32 = mant64.truncate 32 := by bv_omega
    simpa [h2] using hrMant
  subst hrMant'
  prog_steps_block
  hex_call_emp (ext_mul pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun rYMant => pure_sepConj_elim_left fun hrYMant => ?_
  simp only [BitVec.or_self] at hrYMant
  have hrYMant' : rYMant = f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32)) :=
    f128ResultEq_eq_of_not_nan (hrYMant (Or.inl hSignLo)) (f128IsNaN_of_exp_lt (by omega))
  subst hrYMant'
  prog_steps_block
  hex_call_emp (ext_add pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun rT1 => pure_sepConj_elim_left fun hrT1 => ?_
  simp only [BitVec.or_self] at hrT1
  have hrT1' : rT1 = f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32))) :=
    f128ResultEq_eq_of_not_nan hrT1 (f128IsNaN_of_exp_lt (by omega))
  subst hrT1'
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ slot128 (ab 0 + 32#64) vScratch ∗ _)
    (arm64_wpOps_store_slot128 rfl rfl ?_)
  prog_steps_block
  hex_call_emp (ext_mul pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun rYFrac => pure_sepConj_elim_left fun hrYFrac => ?_
  have hrYFrac' : rYFrac = f128Mul (f128OfInt32 (sign64.truncate 32)) fracR :=
    f128ResultEq_eq_of_not_nan (hrYFrac (Or.inl hSignLo)) (f128IsNaN_of_exp_lt (by omega))
  subst hrYFrac'
  prog_steps_block
  hex_call_emp (ext_add pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun rT2 => pure_sepConj_elim_left fun hrT2 => ?_
  simp only [BitVec.or_self] at hrT2
  have hrT2' : rT2 = f128Add (f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32))))
      (f128Mul (f128OfInt32 (sign64.truncate 32)) fracR) :=
    f128ResultEq_eq_of_not_nan hrT2 (f128IsNaN_of_exp_lt (by omega))
  subst hrT2'
  prog_steps_block
  hex_call_emp (ext_sub pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun rYFinal => pure_sepConj_elim_left fun hrYFinal => ?_
  have hrYFinal' : rYFinal = f128Sub (f128Add (f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32))))
      (f128Mul (f128OfInt32 (sign64.truncate 32)) fracR)) bias :=
    f128ResultEq_eq_of_not_nan hrYFinal (f128IsNaN_of_exp_lt (by omega))
  subst hrYFinal'
  prog_steps_block
  simp only [hex_symAddr_zero, adrp_add_eq]
  prog_steps_block
  hex_call_emp (ext_cmpLe pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_w64 fun rCmp => pure_sepConj_elim_left fun hrCmp => ?_
  rw [word128OfBytesLE_take_leBytes128] at hrCmp
  subst hrCmp
  prog_steps_block
  prog_branch
  · rename_i hNe
    have hIsErr : (f128CmpLe (f128Sub (f128Add (f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32))))
        (f128Mul (f128OfInt32 (sign64.truncate 32)) fracR)) bias) f128Zero == 0#32) = false := by
      simp only [bne_iff_ne, ne_eq] at hNe
      exact beq_false_of_ne hNe
    have hPost' := hPost
    dsimp only at hPost'
    rw [hIsErr] at hPost'
    simp only [Bool.false_eq_true, ↓reduceIte] at hPost'
    dsimp only [Val.encodeLE]
    refine Entails.trans (by dsimp only [hexStack, slot128]; sep_perm : _ ⊢
        (hexStack ab vBits bias
          (some (f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32)))))
          (f128OfInt32 (sign64.truncate 32))
          (some (f128Sub (f128Add (f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32))))
            (f128Mul (f128OfInt32 (sign64.truncate 32)) fracR)) bias)) ∗
         (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F)) ∗
        (ptsTo (pl.atomAddr hexCst16ZeroCanonId) .discarded (leBytes128 f128Zero) ∗
         ptsTo (pl.atomAddr hexCst16LdblMinCanonId) .discarded (leBytes128 f128LdblMin) ∗
         ptsTo (pl.atomAddr hexCst16LdblMaxCanonId) .discarded (leBytes128 f128LdblMax))) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact Entails.trans (sepConj_mono (Entails.refl _) hPost')
      (wp_B80 onExit pl fPtr bufPtr tp bs shcnt ab post vBits bias _ _ _ e2
        (f128IsNaN_of_exp_lt (Nat.lt_of_le_of_lt hYFinExp (by omega))))
  · rename_i hEq0
    have hIsErr : (f128CmpLe (f128Sub (f128Add (f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32))))
        (f128Mul (f128OfInt32 (sign64.truncate 32)) fracR)) bias) f128Zero == 0#32) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEq0
      exact beq_iff_eq.mpr hEq0
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn .discarded tp ∗ _)
      (arm64_wpOps_call (ext_errno pl fPtr bufPtr tp bs shcnt ab) (Entails.refl _) ?_)
    dsimp only [envGetList, envGet, List.getD, List.reverse, List.append, hfErrnoV4Spec]
    refine elim_rets_w64 fun rErr => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rErr = tp - 0xa4#64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hrErr => ?_
    subst hrErr
    prog_steps 4
    have hPost' := hPost
    dsimp only at hPost'
    rw [hIsErr] at hPost'
    simp only [↓reduceIte] at hPost'
    dsimp only [Val.encodeLE]
    refine Entails.trans (by dsimp only [hexStack, slot128]; sep_perm : _ ⊢
        (hexStack ab vBits bias
          (some (f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32)))))
          (f128OfInt32 (sign64.truncate 32))
          (some (f128Sub (f128Add (f128Add bias (f128Mul (f128OfInt32 (sign64.truncate 32)) (f128OfUInt32 (mant64.truncate 32))))
            (f128Mul (f128OfInt32 (sign64.truncate 32)) fracR)) bias)) ∗
         (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ F)) ∗
        (ptsTo (pl.atomAddr hexCst16ZeroCanonId) .discarded (leBytes128 f128Zero) ∗
         ptsTo (pl.atomAddr hexCst16LdblMinCanonId) .discarded (leBytes128 f128LdblMin) ∗
         ptsTo (pl.atomAddr hexCst16LdblMaxCanonId) .discarded (leBytes128 f128LdblMax))) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact Entails.trans (sepConj_mono (Entails.refl _) hPost')
      (wp_B80 onExit pl fPtr bufPtr tp bs shcnt ab post vBits bias _ _ _ e2
        (f128IsNaN_of_exp_lt (Nat.lt_of_le_of_lt hYFinExp (by omega))))

private theorem hexfloatArgsValid_cases {bits emin sign : BitVec 32}
    (hArgs : HexfloatArgsValid bits emin sign) :
    ((bits = 24#32 ∧ emin = BitVec.ofInt 32 (-149)) ∨
     (bits = 53#32 ∧ emin = BitVec.ofInt 32 (-1074)) ∨
     (bits = 113#32 ∧ emin = BitVec.ofInt 32 (-16494))) ∧
    (sign = 1#32 ∨ sign = BitVec.ofInt 32 (-1)) := by
  rcases hArgs with ⟨⟨prec, hlt, rfl, rfl⟩, hSign⟩
  refine ⟨?_, by simpa using hSign⟩
  match prec with
  | 0 => left; exact ⟨by decide, by decide⟩
  | 1 => right; left; exact ⟨by decide, by decide⟩
  | 2 => right; right; exact ⟨by decide, by decide⟩
  | _ + 3 => omega

private theorem b73_bits_eq (bits32 emin32 sign32 : BitVec 32) (e2 : BitVec 64)
    (hArgs : HexfloatArgsValid bits32 emin32 sign32)
    (hE2Lo : emin32.toInt - 258 ≤ e2.toInt) (hE2Hi : e2.toInt ≤ -emin32.toInt) :
    let bitsSub64 := e2 + (32#32 - emin32).zeroExtend 64
    let bitsSub32 := bitsSub64.truncate 32
    let clamped32 := bitsSub32 &&& ~~~(bitsSub32.sshiftRight 31)
    let bits' := if BitVec.slt bitsSub64 (bits32.zeroExtend 64) then clamped32 else bits32
    let bitsSub : Int := e2.toInt + 32 - emin32.toInt
    let specBits' : BitVec 32 :=
      if bitsSub < bits32.toInt then
        if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
      else bits32
    bits' = specBits' ∧ bits'.toNat ≤ 113 := by
  have hCases := (hexfloatArgsValid_cases hArgs).1
  have hAddInt : ∀ (x : BitVec 64) (c : Nat), c ≤ 20000 → -20000 ≤ x.toInt → x.toInt ≤ 20000 →
      (x + BitVec.ofNat 64 c).toInt = x.toInt + ↑c := by
    intro x c hc hlo hhi
    have hcI : (BitVec.ofNat 64 c).toInt = ↑c := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      split <;> omega
    rw [BitVec.toInt_add, hcI, Int.bmod_eq_of_le (by omega) (by omega)]
  have hSubInt : (e2 + (32#32 - emin32).zeroExtend 64).toInt = e2.toInt + 32 - emin32.toInt := by
    rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 : (BitVec.ofInt 32 (-149)).toInt = -149 := by decide
      have h2 : (32#32 - BitVec.ofInt 32 (-149)).zeroExtend 64 = BitVec.ofNat 64 181 := by decide
      rw [h1] at hE2Lo hE2Hi ⊢; rw [h2, hAddInt e2 181 (by omega) (by omega) (by omega)]; omega
    · have h1 : (BitVec.ofInt 32 (-1074)).toInt = -1074 := by decide
      have h2 : (32#32 - BitVec.ofInt 32 (-1074)).zeroExtend 64 = BitVec.ofNat 64 1106 := by decide
      rw [h1] at hE2Lo hE2Hi ⊢; rw [h2, hAddInt e2 1106 (by omega) (by omega) (by omega)]; omega
    · have h1 : (BitVec.ofInt 32 (-16494)).toInt = -16494 := by decide
      have h2 : (32#32 - BitVec.ofInt 32 (-16494)).zeroExtend 64 = BitVec.ofNat 64 16526 := by decide
      rw [h1] at hE2Lo hE2Hi ⊢; rw [h2, hAddInt e2 16526 (by omega) (by omega) (by omega)]; omega
  have hSubBounds : -226 ≤ (e2 + (32#32 - emin32).zeroExtend 64).toInt ∧
      (e2 + (32#32 - emin32).zeroExtend 64).toInt ≤ 33020 := by
    rw [hSubInt]
    rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 : (BitVec.ofInt 32 (-149)).toInt = -149 := by decide
      omega
    · have h1 : (BitVec.ofInt 32 (-1074)).toInt = -1074 := by decide
      omega
    · have h1 : (BitVec.ofInt 32 (-16494)).toInt = -16494 := by decide
      omega
  have hTrInt : ((e2 + (32#32 - emin32).zeroExtend 64).truncate 32).toInt =
      (e2 + (32#32 - emin32).zeroExtend 64).toInt := by
    have h := hSubBounds
    generalize e2 + (32#32 - emin32).zeroExtend 64 = x at h ⊢
    have hx := BitVec.toInt_eq_toNat_cond x
    have htr := BitVec.toInt_eq_toNat_cond (x.truncate 32)
    have htn : (x.truncate 32).toNat = x.toNat % 2 ^ 32 := BitVec.toNat_setWidth 32 x
    split at hx <;> split at htr <;> omega
  have hClamp : ∀ x : BitVec 32,
      x &&& ~~~(x.sshiftRight 31) = if x.toInt < 0 then 0#32 else x := by
    intro x
    have hNeg : x.toInt < 0 ↔ x.msb = true := by
      rw [BitVec.msb_eq_toInt]; exact ⟨fun h => by simp [h], fun h => by simpa using h⟩
    by_cases hlt : x.toInt < 0
    · simp only [hlt, ↓reduceIte]
      have hmsb : x.msb = true := hNeg.mp hlt
      apply BitVec.eq_of_getElem_eq; intro i hi
      simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_sshiftRight,
        BitVec.getElem_zero, hmsb]
      have hge : ¬(31 + i < 32) ∨ i = 0 := by omega
      rcases hge with h | rfl
      · simp [h]
      · simp [BitVec.msb_eq_getLsbD_last] at hmsb; simp [hmsb]
    · simp only [hlt, ↓reduceIte]
      have hmsb : x.msb = false := by cases hm : x.msb <;> simp_all
      apply BitVec.eq_of_getElem_eq; intro i hi
      simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_sshiftRight, hmsb]
      have hge : ¬(31 + i < 32) ∨ i = 0 := by omega
      rcases hge with h | rfl
      · simp [h]
      · simp [BitVec.msb_eq_getLsbD_last] at hmsb; simp [hmsb]
  have hSlt : BitVec.slt (e2 + (32#32 - emin32).zeroExtend 64) (bits32.zeroExtend 64) =
      decide (e2.toInt + 32 - emin32.toInt < bits32.toInt) := by
    simp only [BitVec.slt, decide_eq_decide]
    rw [hSubInt]
    rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show (BitVec.zeroExtend 64 24#32).toInt = (24#32 : BitVec 32).toInt by decide]
    · rw [show (BitVec.zeroExtend 64 53#32).toInt = (53#32 : BitVec 32).toInt by decide]
    · rw [show (BitVec.zeroExtend 64 113#32).toInt = (113#32 : BitVec 32).toInt by decide]
  dsimp only
  rw [hClamp, hTrInt, hSubInt, hSlt]
  by_cases hlt : e2.toInt + 32 - emin32.toInt < bits32.toInt
  · simp only [hlt, decide_true, ↓reduceIte]
    by_cases h0 : e2.toInt + 32 - emin32.toInt < 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hBnd : 0 ≤ e2.toInt + 32 - emin32.toInt ∧ e2.toInt + 32 - emin32.toInt ≤ 113 := by
        rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hb : (24#32 : BitVec 32).toInt ≤ 113 := by decide
          omega
        · have hb : (53#32 : BitVec 32).toInt ≤ 113 := by decide
          omega
        · have hb : (113#32 : BitVec 32).toInt ≤ 113 := by decide
          omega
      have hEq : (e2 + (32#32 - emin32).zeroExtend 64).truncate 32 =
          BitVec.ofInt 32 (e2.toInt + 32 - emin32.toInt) := by
        apply BitVec.eq_of_toInt_eq
        rw [hTrInt, hSubInt, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      refine ⟨hEq, ?_⟩
      rw [hEq]
      have hI : (BitVec.ofInt 32 (e2.toInt + 32 - emin32.toInt)).toInt = e2.toInt + 32 - emin32.toInt := by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      have hNat := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 32 (e2.toInt + 32 - emin32.toInt))
      split at hNat <;> omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem wp_B73
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (vBits : BitVec 32) (vScratch : Option (BitVec 128)) (vScale : BitVec 128)
    (vY : Option (BitVec 128)) (fracN : BitVec 128)
    (oldErrno : BitVec 32) (sign64 emin64 e2 bits64 mant64 : BitVec 64)
    (hArgs : HexfloatArgsValid (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32))
    (hE2Lo : (emin64.truncate 32).toInt - 258 ≤ e2.toInt)
    (hE2Hi : e2.toInt ≤ -(emin64.truncate 32).toInt)
    (hFracExp : (f128Exp fracN).toNat ≤ 17000)
    (F : SepProp)
    (hPost :
      let bits := bits64.truncate 32
      let emin := emin64.truncate 32
      let sign := sign64.truncate 32
      let mantN := mant64.truncate 32
      let signF := f128OfInt32 sign
      let bitsSub : Int := e2.toInt + 32 - emin.toInt
      let bits' : BitVec 32 :=
        if bitsSub < bits.toInt then
          if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
        else bits
      let bias :=
        if bits'.toInt < 113 then
          f128Copysign (f64ToF128 (scalbnF64Model f64One (144#32 - bits'))) signF
        else f128Zero
      let (mantR, fracR) :=
        if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
          (mantN + 1#32, f128Zero)
        else (mantN, fracN)
      let yMant := f128Mul signF (f128OfUInt32 mantR)
      let yFrac := f128Mul signF fracR
      let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
      let isErr := f128CmpLe yFinal f128Zero == 0#32
      (tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full (if isErr then 34#32 else oldErrno) ∗ F) ⊢
        post [.v128 (scalbnlModelStd yFinal (e2.truncate 32))]) :
    (hexRodata pl ∗
     hexStack ab vBits f128Zero vScratch vScale vY ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 73
        [.int .w64 sign64, .int .w64 emin64, .int .w64 e2, .int .w64 (ab 0 + 80#64),
         .int .w64 bits64, .int .w64 mant64, .v128 fracN] := by
  have hSign : sign64.truncate 32 = 1#32 ∨ sign64.truncate 32 = BitVec.ofInt 32 (-1) :=
    (hexfloatArgsValid_cases hArgs).2
  have ⟨hBitsEq, hBitsLe⟩ := b73_bits_eq (bits64.truncate 32) (emin64.truncate 32)
    (sign64.truncate 32) e2 hArgs hE2Lo hE2Hi
  dsimp only at hPost
  generalize hBitsDef :
    (if e2.toInt + 32 - (emin64.truncate 32).toInt < (bits64.truncate 32).toInt then
      if e2.toInt + 32 - (emin64.truncate 32).toInt < 0 then 0#32
      else BitVec.ofInt 32 (e2.toInt + 32 - (emin64.truncate 32).toInt)
    else bits64.truncate 32) = bits' at hPost hBitsEq
  have hBitsLe' : bits'.toNat ≤ 113 := by rw [← hBitsEq]; exact hBitsLe
  have hBitsInt : bits'.toInt = ↑bits'.toNat := by
    have hNat := BitVec.toInt_eq_toNat_cond bits'
    split at hNat <;> omega
  unfold hexStack
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ slot128 (ab 0 + 64#64) vY ∗ _)
    (arm64_wpOps_store_slot128 (by dsimp only [envGet, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, Val.as64]) rfl ?_)
  prog_steps_block
  simp only [hex_symAddr_zero]
  rw [hBitsEq]
  by_cases hGt112 : (112#32).ult bits' = true
  · simp only [hGt112, ↓reduceIte]
    have hGt112Nat : 112 < bits'.toNat := by simpa [BitVec.ult] using hGt112
    have hNot113 : ¬(bits'.toInt < 113) := by omega
    have hNot32 : ¬(bits'.toInt < 32) := by omega
    have hPost' := hPost
    simp only [hNot113, hNot32, false_and, ↓reduceIte] at hPost'
    refine Entails.trans (by dsimp only [hexStack, slot128]; sep_perm : _ ⊢
        hexRodata pl ∗ hexStack ab vBits f128Zero vScratch vScale (some fracN) ∗
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ?_
    exact wp_B78 onExit pl fPtr bufPtr tp bs shcnt ab post vBits f128Zero vScratch vScale fracN
      oldErrno sign64 e2 mant64 hSign (by rw [show (f128Exp f128Zero).toNat = 0 from rfl]; omega)
      hFracExp F hPost'
  · simp only [hGt112, Bool.false_eq_true, ↓reduceIte]
    have hLt113Nat : bits'.toNat < 113 := by
      have : ¬(112 < bits'.toNat) := by simpa [BitVec.ult] using hGt112
      omega
    have hLt113 : bits'.toInt < 113 := by omega
    have hBiasExp : (f128Exp (f128Copysign (f64ToF128 (scalbnF64Model f64One (144#32 - bits')))
        (f128OfInt32 (sign64.truncate 32)))).toNat ≤ 17406 := f128Exp_bias_le hLt113Nat
    prog_steps_block
    hex_call_emp (ext_scalbn pl fPtr bufPtr tp bs shcnt ab)
    refine elim_rets_v128 fun rScalbn => pure_sepConj_elim_left fun hrScalbn => ?_
    have hTr1 : ((144#32 - bits').zeroExtend 64).truncate 32 = 144#32 - bits' := by bv_omega
    have hTr2 : (BitVec.zeroExtend 128 (Arm64.evalIntToFp64_32 false 1#32)).truncate 64 = f64One := by
      rw [show (BitVec.zeroExtend 128 (Arm64.evalIntToFp64_32 false 1#32)).truncate 64 =
          Arm64.evalIntToFp64_32 false 1#32 by bv_omega]
      exact hexfloat_scvtf_one
    simp only [hTr1, hTr2, show (1#64 : BitVec 64).truncate 32 = 1#32 from rfl] at hrScalbn
    hex_call_emp (ext_extend pl fPtr bufPtr tp bs shcnt ab)
    refine elim_rets_v128 fun rExt => pure_sepConj_elim_left fun hrExt => ?_
    rw [hrScalbn] at hrExt
    subst hrExt
    prog_steps_block
    hex_call_emp (ext_floatsitf pl fPtr bufPtr tp bs shcnt ab)
    refine elim_rets_v128 fun rSignF => pure_sepConj_elim_left fun hrSignF => ?_
    have hrSignF' : rSignF = f128OfInt32 (sign64.truncate 32) := by
      have h2 : ((sign64.truncate 32).zeroExtend 64).truncate 32 = sign64.truncate 32 := by bv_omega
      simpa [h2] using hrSignF
    subst hrSignF'
    prog_steps_block
    hex_call_emp (ext_copysignl pl fPtr bufPtr tp bs shcnt ab)
    refine elim_rets_v128 fun rBias => pure_sepConj_elim_left fun hrBias => ?_
    simp only [BitVec.or_self] at hrBias
    subst hrBias
    prog_steps_block
    let b0 := f64ToF128 (scalbnF64Model f64One (144#32 - bits'))
    let bias := f128Copysign b0 (f128OfInt32 (sign64.truncate 32))
    by_cases hGt31 : (31#32).ult bits' = true
    · simp only [hGt31, ↓reduceIte]
      have hGt31Nat : 31 < bits'.toNat := by simpa [BitVec.ult] using hGt31
      have hNot32 : ¬(bits'.toInt < 32) := by omega
      have hPost' := hPost
      simp only [hLt113, hNot32, false_and, ↓reduceIte] at hPost'
      dsimp only [Val.encodeLE]
      refine Entails.trans (by dsimp only [hexStack, slot128, bias, b0]; sep_perm : _ ⊢
          hexRodata pl ∗ hexStack ab vBits bias vScratch b0 (some fracN) ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ?_
      exact wp_B78 onExit pl fPtr bufPtr tp bs shcnt ab post vBits bias vScratch b0 fracN
        oldErrno sign64 e2 mant64 hSign hBiasExp hFracExp F hPost'
    · simp only [hGt31, Bool.false_eq_true, ↓reduceIte]
      have hLt32 : bits'.toInt < 32 := by
        have : ¬(31 < bits'.toNat) := by simpa [BitVec.ult] using hGt31
        omega
      unfold hexRodata
      prog_steps_block
      simp only [hex_symAddr_zero, adrp_add_eq]
      prog_steps_block
      hex_call_emp (ext_cmpLe pl fPtr bufPtr tp bs shcnt ab)
      refine elim_rets_w64 fun rCmp => pure_sepConj_elim_left fun hrCmp => ?_
      rw [word128OfBytesLE_take_leBytes128] at hrCmp
      subst hrCmp
      prog_steps_block
      prog_branch
      · rename_i hMantOdd
        have hOdd32 : (mant64.truncate 32 &&& 1#32) ≠ 0#32 := by
          simp only [bne_iff_ne, ne_eq] at hMantOdd
          exact fun h => hMantOdd ((and_one_truncate32_iff mant64).mp h)
        have hPost' := hPost
        simp only [hLt113, hLt32, hOdd32, and_false, ↓reduceIte] at hPost'
        refine Entails.trans (by dsimp only [hexRodata, hexStack, slot128, bias, b0]; sep_perm : _ ⊢
            hexRodata pl ∗ hexStack ab vBits bias vScratch b0 (some fracN) ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ?_
        exact wp_B78 onExit pl fPtr bufPtr tp bs shcnt ab post vBits bias vScratch b0 fracN
          oldErrno sign64 e2 mant64 hSign hBiasExp hFracExp F hPost'
      · rename_i hMantEven
        have hEven32 : (mant64.truncate 32 &&& 1#32) = 0#32 := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hMantEven
          exact (and_one_truncate32_iff mant64).mpr hMantEven
        prog_steps_block
        prog_branch
        · rename_i hFracZero
          have hCmp0 : f128CmpLe fracN f128Zero = 0#32 := by
            by_cases hc : f128CmpLe fracN f128Zero = 0#32
            · exact hc
            · exfalso; simp [hc] at hFracZero
          have hPost' := hPost
          simp only [hLt113, hLt32, hCmp0, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte] at hPost'
          refine Entails.trans (by dsimp only [hexRodata, hexStack, slot128, bias, b0]; sep_perm : _ ⊢
              hexRodata pl ∗ hexStack ab vBits bias vScratch b0 (some fracN) ∗
              tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ?_
          exact wp_B78 onExit pl fPtr bufPtr tp bs shcnt ab post vBits bias vScratch b0 fracN
            oldErrno sign64 e2 mant64 hSign hBiasExp hFracExp F hPost'
        · rename_i hFracNz
          have hCmpNz : f128CmpLe fracN f128Zero ≠ 0#32 := by
            intro hc; simp [hc] at hFracNz
          rw [show (1#32 == 0#32) = false from rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          hex_call_emp (ext_floatsitf pl fPtr bufPtr tp bs shcnt ab)
          refine elim_rets_v128 fun rZero => pure_sepConj_elim_left fun hrZero => ?_
          have hrZero' : rZero = f128Zero := by
            simpa [show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl, f128OfInt32_zero] using hrZero
          subst hrZero'
          prog_steps_block
          have hOrAdd : ((mant64.truncate 32 ||| 1#32).zeroExtend 64).truncate 32 =
              mant64.truncate 32 + 1#32 := by
            rw [show ((mant64.truncate 32 ||| 1#32).zeroExtend 64).truncate 32 =
                mant64.truncate 32 ||| 1#32 by bv_omega]
            exact (BitVec.add_eq_or_of_and_eq_zero _ _ hEven32).symm
          have hCond : bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧
              (mant64.truncate 32 &&& 1#32) = 0#32 := ⟨hLt32, hCmpNz, hEven32⟩
          have hIte :
              (if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mant64.truncate 32 &&& 1#32) = 0#32
               then (mant64.truncate 32 + 1#32, f128Zero)
               else (mant64.truncate 32, fracN)) =
              (mant64.truncate 32 + 1#32, f128Zero) := by
            split
            · rfl
            · contradiction
          have hPost' := hPost
          simp only [hLt113, hIte, ↓reduceIte] at hPost'
          rw [← hOrAdd] at hPost'
          dsimp only [Val.encodeLE]
          refine Entails.trans (by dsimp only [hexRodata, hexStack, slot128, bias, b0]; sep_perm : _ ⊢
              hexRodata pl ∗ hexStack ab vBits bias vScratch b0 (some f128Zero) ∗
              tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ?_
          exact wp_B78 onExit pl fPtr bufPtr tp bs shcnt ab post vBits bias vScratch b0 f128Zero
            oldErrno sign64 e2 ((mant64.truncate 32 ||| 1#32).zeroExtend 64) hSign hBiasExp
            (by rw [show (f128Exp f128Zero).toNat = 0 from rfl]; omega) F hPost'

private theorem wp_B61
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (vBits : BitVec 32) (vBias : BitVec 128) (vScratch : Option (BitVec 128))
    (vScale : BitVec 128) (vY : Option (BitVec 128)) (signF c : BitVec 128)
    (hDom1 : FsMulDomain signF c) (hNotNaN1 : f128IsNaN (f128Mul signF c) = false)
    (hDom2 : FsMulDomain (f128Mul signF c) c)
    (hNotNaN2 : f128IsNaN (f128Mul (f128Mul signF c) c) = false) :
    (hexStack ab vBits vBias vScratch vScale vY ∗
     post [.v128 (f128Mul (f128Mul signF c) c)]) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 61
        [.int .w64 (ab 0 + 80#64), .v128 signF, .v128 c] := by
  unfold hexStack
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ slot128 (ab 0 + 64#64) vY ∗ _)
    (arm64_wpOps_store_slot128 (by dsimp only [envGet, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, Val.as64]) rfl ?_)
  hex_call_emp (ext_mul pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun r1 => pure_sepConj_elim_left fun hr1 => ?_
  have hr1' : r1 = f128Mul signF c := f128ResultEq_eq_of_not_nan (hr1 hDom1) hNotNaN1
  subst hr1'
  prog_steps_block
  hex_call_emp (ext_mul pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun r2 => pure_sepConj_elim_left fun hr2 => ?_
  have hr2' : r2 = f128Mul (f128Mul signF c) c := f128ResultEq_eq_of_not_nan (hr2 hDom2) hNotNaN2
  subst hr2'
  prog_steps 1
  refine Entails.trans (by dsimp only [hexStack, slot128]; sep_perm : _ ⊢
      hexStack ab vBits vBias vScratch vScale (some c) ∗ post [.v128 (f128Mul (f128Mul signF c) c)]) ?_
  exact wp_B65 onExit pl fPtr bufPtr tp bs shcnt ab post vBits vBias vScratch vScale (some c) _

private theorem shl1_or_one_eq_add_one (m : BitVec 32) :
    ((m <<< 1) ||| 1#32) = (m <<< 1) + 1#32 := by
  symm
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases hi0 : i = 0
  · subst hi0; simp [BitVec.getElem_shiftLeft]
  · have : (1#32)[i] = false := by clear m; revert i hi hi0; decide
    simp [this]

private theorem nat_log2_shl1_add (m : BitVec 32) (hm0 : m ≠ 0#32) (hmsb : m.msb = false)
    (bit : Nat) (hbit : bit ≤ 1) :
    let m' : BitVec 32 := (m <<< 1) + BitVec.ofNat 32 bit
    m' ≠ 0#32 ∧ Nat.log2 m.toNat < 31 ∧
      (m'.msb = false → Nat.log2 m'.toNat = Nat.log2 m.toNat + 1) := by
  have hmPos : 0 < m.toNat := by
    have : m.toNat ≠ 0 := fun h => hm0 (BitVec.eq_of_toNat_eq h)
    omega
  have hmLt : m.toNat < 2 ^ 31 := by
    rw [BitVec.msb_eq_decide] at hmsb
    have : ¬(2 ^ 31 ≤ m.toNat) := by simpa using hmsb
    omega
  have hmLogLt : Nat.log2 m.toNat < 31 := (Nat.log2_lt (by omega)).mpr hmLt
  have hm'Nat : ((m <<< 1) + BitVec.ofNat 32 bit).toNat = 2 * m.toNat + bit := by
    have h1 : (m <<< 1).toNat = 2 * m.toNat := by
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h => by have := congrArg BitVec.toNat h; rw [hm'Nat] at this; simp at this; omega,
    hmLogLt, ?_⟩
  intro _
  rw [hm'Nat, Nat.log2_def]
  have h1 : 2 ≤ 2 * m.toNat + bit := by omega
  have hdiv : (2 * m.toNat + bit) / 2 = m.toNat := by omega
  simp [h1, hdiv]

private theorem wp_norm_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (vBits : BitVec 32) (vScratch : Option (BitVec 128)) (vScale : BitVec 128)
    (oldErrno : BitVec 32) (sign64 emin64 bits64 : BitVec 64)
    (hArgs : HexfloatArgsValid (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32))
    (F : SepProp) :
    ∀ (fuel : Nat) (e2 mant64 : BitVec 64) (frac : BitVec 128) (vY : Option (BitVec 128)),
      fuel ≤ 32 →
      mant64.truncate 32 ≠ 0#32 →
      (mant64.truncate 32).msb = false →
      31 - Nat.log2 (mant64.truncate 32).toNat < fuel →
      (emin64.truncate 32).toInt - 226 - ↑(32 - fuel) ≤ e2.toInt →
      e2.toInt ≤ -(emin64.truncate 32).toInt →
      (f128Exp frac).toNat ≤ 16600 + 6 * (32 - fuel) →
      (let (mantN, fracN, e2N) := hexfloatNorm muslF128Ops (mant64.truncate 32) frac e2 fuel
       let bits := bits64.truncate 32
       let emin := emin64.truncate 32
       let sign := sign64.truncate 32
       let signF := f128OfInt32 sign
       let bitsSub : Int := e2N.toInt + 32 - emin.toInt
       let bits' : BitVec 32 :=
         if bitsSub < bits.toInt then
           if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
         else bits
       let bias :=
         if bits'.toInt < 113 then
           f128Copysign (f64ToF128 (scalbnF64Model f64One (144#32 - bits'))) signF
         else f128Zero
       let (mantR, fracR) :=
         if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
           (mantN + 1#32, f128Zero)
         else (mantN, fracN)
       let yMant := f128Mul signF (f128OfUInt32 mantR)
       let yFrac := f128Mul signF fracR
       let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
       let isErr := f128CmpLe yFinal f128Zero == 0#32
       (tpidrOwn .discarded tp ∗
        ptsToU32 (tp - 0xa4#64) .full (if isErr then 34#32 else oldErrno) ∗ F) ⊢
         post [.v128 (scalbnlModelStd yFinal (e2N.truncate 32))]) →
      (hexRodata pl ∗
       hexStack ab vBits f128Zero vScratch vScale vY ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢
        (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 69
          [.int .w64 sign64, .int .w64 emin64, .int .w64 e2, .int .w64 (ab 0 + 80#64),
           .int .w64 bits64, .int .w64 mant64, .v128 frac] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hlt; omega
  | succ k ih =>
    intro e2 mant64 frac vY hFuelLe hMantNz hMantMsb hLogLt hE2Lo hE2Hi hFracExp hPost
    have hE2SubInt : (e2 - 1#64).toInt = e2.toInt - 1 := by
      have hCases := (hexfloatArgsValid_cases hArgs).1
      have hBnd : -20000 ≤ e2.toInt ∧ e2.toInt ≤ 20000 := by
        rcases hCases with ⟨_, hE⟩ | ⟨_, hE⟩ | ⟨_, hE⟩
        · rw [hE] at hE2Lo hE2Hi
          have h1 : (BitVec.ofInt 32 (-149)).toInt = -149 := by decide
          omega
        · rw [hE] at hE2Lo hE2Hi
          have h1 : (BitVec.ofInt 32 (-1074)).toInt = -1074 := by decide
          omega
        · rw [hE] at hE2Lo hE2Hi
          have h1 : (BitVec.ofInt 32 (-16494)).toInt = -16494 := by decide
          omega
      rw [BitVec.toInt_sub, show (1#64 : BitVec 64).toInt = 1 by decide,
        Int.bmod_eq_of_le (by omega) (by omega)]
    have hFracAddExp : (f128Exp (f128Add frac frac)).toNat ≤ 16600 + 6 * (32 - k) := by
      have h := f128Exp_f128Add_le (E := 16600 + 6 * (32 - (k + 1))) hFracExp hFracExp (by omega) (by omega)
      omega
    have hFracSubExp : (f128Exp (f128Sub frac f128One)).toNat ≤ 16600 + 6 * (32 - (k + 1)) + 3 :=
      f128Exp_f128Sub_le (E := 16600 + 6 * (32 - (k + 1))) hFracExp
        (Nat.le_trans f128One_exp_le (by omega)) (by omega) (by omega)
    have hFracSubAddExp : (f128Exp (f128Add frac (f128Sub frac f128One))).toNat ≤ 16600 + 6 * (32 - k) := by
      have h := f128Exp_f128Add_le (E := 16600 + 6 * (32 - (k + 1)) + 3)
        (Nat.le_trans hFracExp (by omega)) hFracSubExp (by omega) (by omega)
      omega
    unfold hexStack
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ slot128 (ab 0 + 64#64) vY ∗ _)
      (arm64_wpOps_store_slot128 (by dsimp only [envGet, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, Val.as64]) rfl ?_)
    prog_steps_block
    hex_call_emp (ext_extend pl fPtr bufPtr tp bs shcnt ab)
    refine elim_rets_v128 fun rHalf => pure_sepConj_elim_left fun hrHalf => ?_
    have hrHalf' : rHalf = f128Half := by
      have hvfp : Arm64.vfpExpandImm64 96#8 = 0x3fe0000000000000#64 := by decide
      have htr : (BitVec.zeroExtend 128 (Arm64.vfpExpandImm64 96#8)).truncate 64 =
          Arm64.vfpExpandImm64 96#8 := by bv_omega
      rw [htr, hvfp, f128Half_eq_extend] at hrHalf
      exact hrHalf
    subst hrHalf'
    prog_steps_block
    hex_call_emp (ext_cmpGe pl fPtr bufPtr tp bs shcnt ab)
    refine elim_rets_w64 fun rCmp => pure_sepConj_elim_left fun hrCmp => ?_
    simp only [BitVec.or_self] at hrCmp
    subst hrCmp
    prog_steps_block
    prog_branch
    · rename_i hLtHalf
      have hMsbTrue : (f128CmpGe frac f128Half).msb = true := by
        have hSlt : (f128CmpGe frac f128Half).toInt < 0 := by
          have : (f128CmpGe frac f128Half).slt 0#32 = true := by simpa using hLtHalf
          simpa [BitVec.slt] using this
        rw [BitVec.msb_eq_toInt]; exact decide_eq_true hSlt
      prog_steps_block
      hex_call_emp (ext_add pl fPtr bufPtr tp bs shcnt ab)
      refine elim_rets_v128 fun rY' => pure_sepConj_elim_left fun hrY' => ?_
      simp only [BitVec.or_self] at hrY'
      have hrY'' : rY' = f128Add frac frac :=
        f128ResultEq_eq_of_not_nan hrY' (f128IsNaN_of_exp_lt (by omega))
      subst hrY''
      prog_steps_block
      have hStep : hexfloatNorm muslF128Ops (mant64.truncate 32) frac e2 (k + 1) =
          hexfloatNorm muslF128Ops ((mant64.truncate 32) <<< 1) (f128Add frac frac) (e2 - 1#64) k := by
        simp [hexfloatNorm, hMantMsb, hMsbTrue, muslF128Ops]
      rw [hStep] at hPost
      have hMant1Tr : (((mant64.truncate 32) <<< 1).zeroExtend 64).truncate 32 =
          (mant64.truncate 32) <<< 1 := by bv_omega
      have ⟨hNz1, hLogLt31, hLog1⟩ := nat_log2_shl1_add (mant64.truncate 32) hMantNz hMantMsb 0 (by omega)
      simp only [BitVec.add_zero] at hNz1 hLog1
      prog_branch
      · rename_i hMsb1
        have hMsb1True : ((mant64.truncate 32) <<< 1).msb = true := by
          simp only [bne_iff_ne, ne_eq] at hMsb1
          rw [← hMant1Tr]
          exact (msb_truncate32_iff_and_bit31 _).mpr hMsb1
        have hDone : hexfloatNorm muslF128Ops ((mant64.truncate 32) <<< 1) (f128Add frac frac) (e2 - 1#64) k =
            ((mant64.truncate 32) <<< 1, f128Add frac frac, e2 - 1#64) := by
          cases k with
          | zero => rfl
          | succ _ => simp [hexfloatNorm, hMsb1True]
        rw [hDone] at hPost
        rw [← hMant1Tr] at hPost
        refine Entails.trans (by dsimp only [hexStack, slot128]; sep_perm : _ ⊢
            hexRodata pl ∗ hexStack ab vBits f128Zero vScratch vScale (some frac) ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ?_
        exact wp_B73 onExit pl fPtr bufPtr tp bs shcnt ab post vBits vScratch vScale (some frac)
          (f128Add frac frac) oldErrno sign64 emin64 (e2 - 1#64) bits64
          (((mant64.truncate 32) <<< 1).zeroExtend 64) hArgs (by omega) (by omega) (by omega) F hPost
      · rename_i hMsb1F
        have hMsb1False : ((mant64.truncate 32) <<< 1).msb = false := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hMsb1F
          cases hm : ((mant64.truncate 32) <<< 1).msb
          · rfl
          · rw [← hMant1Tr] at hm
            exact absurd hMsb1F ((msb_truncate32_iff_and_bit31 _).mp hm)
        rw [← hMant1Tr] at hPost
        refine Entails.trans (by dsimp only [hexStack, slot128]; sep_perm : _ ⊢
            hexRodata pl ∗ hexStack ab vBits f128Zero vScratch vScale (some frac) ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ?_
        exact ih (e2 - 1#64) (((mant64.truncate 32) <<< 1).zeroExtend 64) (f128Add frac frac) (some frac)
          (by omega) (by rw [hMant1Tr]; exact hNz1) (by rw [hMant1Tr]; exact hMsb1False)
          (by rw [hMant1Tr, hLog1 hMsb1False]; omega) (by omega) (by omega) hFracAddExp hPost
    · rename_i hGeHalf
      have hMsbFalse : (f128CmpGe frac f128Half).msb = false := by
        have hNotSlt : ¬((f128CmpGe frac f128Half).toInt < 0) := by
          have : ¬((f128CmpGe frac f128Half).slt 0#32 = true) := by simpa using hGeHalf
          simpa [BitVec.slt] using this
        rw [BitVec.msb_eq_toInt]; exact decide_eq_false hNotSlt
      prog_steps_block
      hex_call_emp (ext_floatsitf pl fPtr bufPtr tp bs shcnt ab)
      refine elim_rets_v128 fun rOne => pure_sepConj_elim_left fun hrOne => ?_
      have hrOne' : rOne = f128One := by
        simpa [show (1#64 : BitVec 64).truncate 32 = 1#32 from rfl, f128OfInt32_one] using hrOne
      subst hrOne'
      prog_steps_block
      hex_call_emp (ext_sub pl fPtr bufPtr tp bs shcnt ab)
      refine elim_rets_v128 fun rSub => pure_sepConj_elim_left fun hrSub => ?_
      simp only [BitVec.or_self] at hrSub
      have hrSub' : rSub = f128Sub frac f128One :=
        f128ResultEq_eq_of_not_nan hrSub (f128IsNaN_of_exp_lt (by omega))
      subst hrSub'
      prog_steps_block
      prog_steps_block
      hex_call_emp (ext_add pl fPtr bufPtr tp bs shcnt ab)
      refine elim_rets_v128 fun rY' => pure_sepConj_elim_left fun hrY' => ?_
      simp only [BitVec.or_self] at hrY'
      have hrY'' : rY' = f128Add frac (f128Sub frac f128One) :=
        f128ResultEq_eq_of_not_nan hrY' (f128IsNaN_of_exp_lt (by omega))
      subst hrY''
      prog_steps_block
      have hOrEqAdd : (((mant64.truncate 32) <<< 1) ||| 1#32) = ((mant64.truncate 32) <<< 1) + 1#32 :=
        shl1_or_one_eq_add_one (mant64.truncate 32)
      have hMant1Tr : ((((mant64.truncate 32) <<< 1) ||| 1#32).zeroExtend 64).truncate 32 =
          ((mant64.truncate 32) <<< 1) + 1#32 := by
        rw [hOrEqAdd]; bv_omega
      have hStep : hexfloatNorm muslF128Ops (mant64.truncate 32) frac e2 (k + 1) =
          hexfloatNorm muslF128Ops (((mant64.truncate 32) <<< 1) + 1#32)
            (f128Add frac (f128Sub frac f128One)) (e2 - 1#64) k := by
        simp [hexfloatNorm, hMantMsb, hMsbFalse, muslF128Ops]
      rw [hStep] at hPost
      have ⟨hNz1, hLogLt31, hLog1⟩ := nat_log2_shl1_add (mant64.truncate 32) hMantNz hMantMsb 1 (by omega)
      prog_branch
      · rename_i hMsb1
        have hMsb1True : (((mant64.truncate 32) <<< 1) + 1#32).msb = true := by
          simp only [bne_iff_ne, ne_eq] at hMsb1
          rw [← hMant1Tr]
          exact (msb_truncate32_iff_and_bit31 _).mpr hMsb1
        have hDone : hexfloatNorm muslF128Ops (((mant64.truncate 32) <<< 1) + 1#32)
            (f128Add frac (f128Sub frac f128One)) (e2 - 1#64) k =
            (((mant64.truncate 32) <<< 1) + 1#32, f128Add frac (f128Sub frac f128One), e2 - 1#64) := by
          cases k with
          | zero => rfl
          | succ _ => simp [hexfloatNorm, hMsb1True]
        rw [hDone] at hPost
        rw [← hMant1Tr] at hPost
        refine Entails.trans (by dsimp only [hexStack, slot128]; sep_perm : _ ⊢
            hexRodata pl ∗ hexStack ab vBits f128Zero vScratch vScale (some frac) ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ?_
        exact wp_B73 onExit pl fPtr bufPtr tp bs shcnt ab post vBits vScratch vScale (some frac)
          (f128Add frac (f128Sub frac f128One)) oldErrno sign64 emin64 (e2 - 1#64) bits64
          ((((mant64.truncate 32) <<< 1) ||| 1#32).zeroExtend 64) hArgs (by omega) (by omega) (by omega) F hPost
      · rename_i hMsb1F
        have hMsb1False : (((mant64.truncate 32) <<< 1) + 1#32).msb = false := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hMsb1F
          cases hm : (((mant64.truncate 32) <<< 1) + 1#32).msb
          · rfl
          · rw [← hMant1Tr] at hm
            exact absurd hMsb1F ((msb_truncate32_iff_and_bit31 _).mp hm)
        rw [← hMant1Tr] at hPost
        refine Entails.trans (by dsimp only [hexStack, slot128]; sep_perm : _ ⊢
            hexRodata pl ∗ hexStack ab vBits f128Zero vScratch vScale (some frac) ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ?_
        exact ih (e2 - 1#64) ((((mant64.truncate 32) <<< 1) ||| 1#32).zeroExtend 64)
          (f128Add frac (f128Sub frac f128One)) (some frac)
          (by omega) (by rw [hMant1Tr]; exact hNz1) (by rw [hMant1Tr]; exact hMsb1False)
          (by rw [hMant1Tr, hLog1 hMsb1False]; omega) (by omega) (by omega) hFracSubAddExp hPost

private theorem wp_B57
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bits32 : BitVec 32) (vScratch : Option (BitVec 128)) (vScale : BitVec 128)
    (vY : Option (BitVec 128)) (frac : BitVec 128)
    (oldErrno : BitVec 32) (expVal sign64 emin64 rp1 mant64 : BitVec 64)
    (hArgs : HexfloatArgsValid bits32 (emin64.truncate 32) (sign64.truncate 32))
    (hMantNz : mant64.truncate 32 ≠ 0#32)
    (hFracExp : (f128Exp frac).toNat ≤ 16600)
    (F : SepProp)
    (hPost :
      let emin := emin64.truncate 32
      let sign := sign64.truncate 32
      let signF := f128OfInt32 sign
      let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
      if (-emin.toInt) < e2Init.toInt then
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ F) ⊢
          post [.v128 (f128Mul (f128Mul signF f128LdblMax) f128LdblMax)]
      else if e2Init.toInt < emin.toInt - 226 then
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ F) ⊢
          post [.v128 (f128Mul (f128Mul signF f128LdblMin) f128LdblMin)]
      else
        let (mantN, fracN, e2N) := hexfloatNorm muslF128Ops (mant64.truncate 32) frac e2Init 32
        let bitsSub : Int := e2N.toInt + 32 - emin.toInt
        let bits' : BitVec 32 :=
          if bitsSub < bits32.toInt then
            if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
          else bits32
        let bias :=
          if bits'.toInt < 113 then
            f128Copysign (f64ToF128 (scalbnF64Model f64One (144#32 - bits'))) signF
          else f128Zero
        let (mantR, fracR) :=
          if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
            (mantN + 1#32, f128Zero)
          else (mantN, fracN)
        let yMant := f128Mul signF (f128OfUInt32 mantR)
        let yFrac := f128Mul signF fracR
        let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
        let isErr := f128CmpLe yFinal f128Zero == 0#32
        (tpidrOwn .discarded tp ∗
         ptsToU32 (tp - 0xa4#64) .full (if isErr then 34#32 else oldErrno) ∗ F) ⊢
          post [.v128 (scalbnlModelStd yFinal (e2N.truncate 32))]) :
    (hexRodata pl ∗
     hexStack ab bits32 f128Zero vScratch vScale vY ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 57
        [.int .w64 expVal, .int .w64 sign64, .int .w64 emin64, .int .w64 (ab 0 + 80#64),
         .int .w64 rp1, .int .w64 mant64, .v128 frac] := by
  have hCases := hexfloatArgsValid_cases hArgs
  have hSign : sign64.truncate 32 = 1#32 ∨ sign64.truncate 32 = BitVec.ofInt 32 (-1) := hCases.2
  have hE2Eq : (expVal + (rp1 <<< 2)) - 32#64 = expVal + ((rp1 - 8#64) <<< 2) := by bv_omega
  have hNegEmin : ((0#32 - emin64.truncate 32).zeroExtend 64).toInt = -(emin64.truncate 32).toInt := by
    rcases hCases.1 with ⟨_, hE⟩ | ⟨_, hE⟩ | ⟨_, hE⟩ <;> rw [hE] <;> decide
  have hSubEmin : ((emin64.truncate 32 - 0xe2#32).signExtend 64).toInt = (emin64.truncate 32).toInt - 226 := by
    rcases hCases.1 with ⟨_, hE⟩ | ⟨_, hE⟩ | ⟨_, hE⟩ <;> rw [hE] <;> decide
  prog_steps_block
  rw [hE2Eq]
  prog_branch
  · rename_i hSle
    have hNotOv : ¬(-(emin64.truncate 32).toInt < (expVal + ((rp1 - 8#64) <<< 2)).toInt) := by
      have h : (expVal + ((rp1 - 8#64) <<< 2)).toInt ≤ ((0#32 - emin64.truncate 32).zeroExtend 64).toInt := by
        simpa [BitVec.sle] using hSle
      omega
    prog_steps_block
    prog_branch
    · rename_i hSge
      have hNotUf : ¬((expVal + ((rp1 - 8#64) <<< 2)).toInt < (emin64.truncate 32).toInt - 226) := by
        have h : ((emin64.truncate 32 - 0xe2#32).signExtend 64).toInt ≤ (expVal + ((rp1 - 8#64) <<< 2)).toInt := by
          simpa [BitVec.sle] using hSge
        omega
      have hPost' := hPost
      dsimp only at hPost'
      simp only [hNotOv, hNotUf, ↓reduceIte] at hPost'
      prog_steps_block
      prog_branch
      · rename_i hMsbSet
        have hMsbTrue : (mant64.truncate 32).msb = true := by
          simp only [bne_iff_ne, ne_eq] at hMsbSet
          exact (msb_truncate32_iff_and_bit31 mant64).mpr hMsbSet
        have hDone : hexfloatNorm muslF128Ops (mant64.truncate 32) frac (expVal + ((rp1 - 8#64) <<< 2)) 32 =
            (mant64.truncate 32, frac, expVal + ((rp1 - 8#64) <<< 2)) := by
          simp [hexfloatNorm, hMsbTrue]
        rw [hDone] at hPost'
        unfold hexStack
        prog_steps_block
        have hBitsTr : (bits32.zeroExtend 64).truncate 32 = bits32 := by bv_omega
        have hArgs' : HexfloatArgsValid ((bits32.zeroExtend 64).truncate 32)
            (emin64.truncate 32) (sign64.truncate 32) := by rw [hBitsTr]; exact hArgs
        rw [← hBitsTr] at hPost'
        refine Entails.trans (by dsimp only [hexStack]; sep_perm : _ ⊢
            hexRodata pl ∗ hexStack ab bits32 f128Zero vScratch vScale vY ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ?_
        exact wp_B73 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 vScratch vScale vY frac
          oldErrno sign64 emin64 (expVal + ((rp1 - 8#64) <<< 2)) (bits32.zeroExtend 64) mant64
          hArgs' (by omega) (by omega) (by omega) F hPost'
      · rename_i hMsbClr
        have hMsbFalse : (mant64.truncate 32).msb = false := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hMsbClr
          cases hm : (mant64.truncate 32).msb
          · rfl
          · exact absurd hMsbClr ((msb_truncate32_iff_and_bit31 mant64).mp hm)
        unfold hexStack
        prog_steps_block
        have hBitsTr : (bits32.zeroExtend 64).truncate 32 = bits32 := by bv_omega
        have hArgs' : HexfloatArgsValid ((bits32.zeroExtend 64).truncate 32)
            (emin64.truncate 32) (sign64.truncate 32) := by rw [hBitsTr]; exact hArgs
        rw [← hBitsTr] at hPost'
        refine Entails.trans (by dsimp only [hexStack]; sep_perm : _ ⊢
            hexRodata pl ∗ hexStack ab bits32 f128Zero vScratch vScale vY ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ?_
        exact wp_norm_loop onExit pl fPtr bufPtr tp bs shcnt ab post bits32 vScratch vScale
          oldErrno sign64 emin64 (bits32.zeroExtend 64) hArgs' F
          32 (expVal + ((rp1 - 8#64) <<< 2)) mant64 frac vY
          (by omega) hMantNz hMsbFalse (by omega) (by omega) (by omega) (by omega) hPost'
    · rename_i hUf
      have hUfInt : (expVal + ((rp1 - 8#64) <<< 2)).toInt < (emin64.truncate 32).toInt - 226 := by
        have h : ¬(((emin64.truncate 32 - 0xe2#32).signExtend 64).toInt ≤ (expVal + ((rp1 - 8#64) <<< 2)).toInt) := by
          simpa [BitVec.sle] using hUf
        omega
      have hPost' := hPost
      dsimp only at hPost'
      simp only [hNotOv, hUfInt, ↓reduceIte] at hPost'
      unfold hexRodata
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn .discarded tp ∗ _)
        (arm64_wpOps_call (ext_errno pl fPtr bufPtr tp bs shcnt ab) (Entails.refl _) ?_)
      dsimp only [envGetList, envGet, List.getD, List.reverse, List.append, hfErrnoV4Spec]
      refine elim_rets_w64 fun rErr => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rErr = tp - 0xa4#64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hrErr => ?_
      subst hrErr
      prog_steps_block
      hex_call_emp (ext_floatsitf pl fPtr bufPtr tp bs shcnt ab)
      refine elim_rets_v128 fun rSignF => pure_sepConj_elim_left fun hrSignF => ?_
      have hrSignF' : rSignF = f128OfInt32 (sign64.truncate 32) := by
        have h2 : ((sign64.truncate 32).zeroExtend 64).truncate 32 = sign64.truncate 32 := by bv_omega
        simpa [h2] using hrSignF
      subst hrSignF'
      prog_steps_block
      have ⟨hD1, hN1, hD2, hN2⟩ := hexfloat_underflow_mul_ok hSign
      refine Entails.trans (by sep_perm : _ ⊢
          (hexStack ab bits32 f128Zero vScratch vScale vY ∗
           (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ F)) ∗
          (⌜True⌝ ∗
           ptsTo (pl.atomAddr hexCst16ZeroCanonId) .discarded (leBytes128 f128Zero) ∗
           ptsTo (pl.atomAddr hexCst16LdblMinCanonId) .discarded (leBytes128 f128LdblMin) ∗
           ptsTo (pl.atomAddr hexCst16LdblMaxCanonId) .discarded (leBytes128 f128LdblMax))) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      exact Entails.trans (sepConj_mono (Entails.refl _) hPost')
        (wp_B61 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 f128Zero vScratch vScale vY _ _ hD1 hN1 hD2 hN2)
  · rename_i hOv
    have hOvInt : -(emin64.truncate 32).toInt < (expVal + ((rp1 - 8#64) <<< 2)).toInt := by
      have h : ¬((expVal + ((rp1 - 8#64) <<< 2)).toInt ≤ ((0#32 - emin64.truncate 32).zeroExtend 64).toInt) := by
        simpa [BitVec.sle] using hOv
      omega
    have hPost' := hPost
    dsimp only at hPost'
    simp only [hOvInt, ↓reduceIte] at hPost'
    unfold hexRodata
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn .discarded tp ∗ _)
      (arm64_wpOps_call (ext_errno pl fPtr bufPtr tp bs shcnt ab) (Entails.refl _) ?_)
    dsimp only [envGetList, envGet, List.getD, List.reverse, List.append, hfErrnoV4Spec]
    refine elim_rets_w64 fun rErr => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rErr = tp - 0xa4#64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hrErr => ?_
    subst hrErr
    prog_steps_block
    hex_call_emp (ext_floatsitf pl fPtr bufPtr tp bs shcnt ab)
    refine elim_rets_v128 fun rSignF => pure_sepConj_elim_left fun hrSignF => ?_
    have hrSignF' : rSignF = f128OfInt32 (sign64.truncate 32) := by
      have h2 : ((sign64.truncate 32).zeroExtend 64).truncate 32 = sign64.truncate 32 := by bv_omega
      simpa [h2] using hrSignF
    subst hrSignF'
    prog_steps_block
    have ⟨hD1, hN1, hD2, hN2⟩ := hexfloat_overflow_mul_ok hSign
    refine Entails.trans (by sep_perm : _ ⊢
        (hexStack ab bits32 f128Zero vScratch vScale vY ∗
         (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ F)) ∗
        (⌜True⌝ ∗
         ptsTo (pl.atomAddr hexCst16ZeroCanonId) .discarded (leBytes128 f128Zero) ∗
         ptsTo (pl.atomAddr hexCst16LdblMinCanonId) .discarded (leBytes128 f128LdblMin) ∗
         ptsTo (pl.atomAddr hexCst16LdblMaxCanonId) .discarded (leBytes128 f128LdblMax))) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact Entails.trans (sepConj_mono (Entails.refl _) hPost')
      (wp_B61 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 f128Zero vScratch vScale vY _ _ hD1 hN1 hD2 hN2)

private theorem bv64_add_ofNat_one (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 k + 1#64 = base + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_ofNat_sub (base : BitVec 64) {k d : Nat} (hk : d ≤ k) :
    base + BitVec.ofNat 64 k - BitVec.ofNat 64 d = base + BitVec.ofNat 64 (k - d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem trunc32_zext64_bv8 (c : BitVec 8) :
    (c.zeroExtend 64).truncate 32 = c.zeroExtend 32 := by
  revert c; decide

private theorem ptsTo_encodeLE_w64_eq (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo a dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a dq v := rfl

private theorem shStringValid_at {bufPtr : BitVec 64} {bs : List (BitVec 8)} {pos p : Nat}
    (hValid : ShStringValid bufPtr bs pos) (hp : p < bs.length) :
    ShStringValid bufPtr bs p :=
  ⟨hValid.1, hp, hValid.2.2⟩

private theorem wp_B50
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bits32 : BitVec 32) (vScratch : Option (BitVec 128)) (vScale : BitVec 128)
    (vY : Option (BitVec 128)) (frac : BitVec 128)
    (oldErrno : BitVec 32) (expVal sign64 emin64 rp1 mant64 : BitVec 64)
    (hArgs : HexfloatArgsValid bits32 (emin64.truncate 32) (sign64.truncate 32))
    (hFracExp : (f128Exp frac).toNat ≤ 16600)
    (F : SepProp)
    (hPost :
      let emin := emin64.truncate 32
      let sign := sign64.truncate 32
      let signF := f128OfInt32 sign
      if mant64.truncate 32 = 0#32 then
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢
          post [.v128 (f128SignMulF64 sign 0#64)]
      else
        let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
        if (-emin.toInt) < e2Init.toInt then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ F) ⊢
            post [.v128 (f128Mul (f128Mul signF f128LdblMax) f128LdblMax)]
        else if e2Init.toInt < emin.toInt - 226 then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ F) ⊢
            post [.v128 (f128Mul (f128Mul signF f128LdblMin) f128LdblMin)]
        else
          let (mantN, fracN, e2N) := hexfloatNorm muslF128Ops (mant64.truncate 32) frac e2Init 32
          let bitsSub : Int := e2N.toInt + 32 - emin.toInt
          let bits' : BitVec 32 :=
            if bitsSub < bits32.toInt then
              if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
            else bits32
          let bias :=
            if bits'.toInt < 113 then
              f128Copysign (f64ToF128 (scalbnF64Model f64One (144#32 - bits'))) signF
            else f128Zero
          let (mantR, fracR) :=
            if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
              (mantN + 1#32, f128Zero)
            else (mantN, fracN)
          let yMant := f128Mul signF (f128OfUInt32 mantR)
          let yFrac := f128Mul signF fracR
          let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
          let isErr := f128CmpLe yFinal f128Zero == 0#32
          (tpidrOwn .discarded tp ∗
           ptsToU32 (tp - 0xa4#64) .full (if isErr then 34#32 else oldErrno) ∗ F) ⊢
            post [.v128 (scalbnlModelStd yFinal (e2N.truncate 32))]) :
    (hexRodata pl ∗
     hexStack ab bits32 f128Zero vScratch vScale vY ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 50
        [.int .w64 expVal, .int .w64 sign64, .int .w64 emin64, .int .w64 (ab 0 + 80#64),
         .int .w64 rp1, .int .w64 mant64, .v128 frac] := by
  have hSign : sign64.truncate 32 = 1#32 ∨ sign64.truncate 32 = BitVec.ofInt 32 (-1) :=
    (hexfloatArgsValid_cases hArgs).2
  prog_steps_block
  prog_branch
  · rename_i hNe
    have hMantNz : mant64.truncate 32 ≠ 0#32 := by simpa [bne_iff_ne] using hNe
    have hPost' := hPost
    dsimp only at hPost'
    simp only [hMantNz, ↓reduceIte] at hPost'
    exact wp_B57 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 vScratch vScale vY frac
      oldErrno expVal sign64 emin64 rp1 mant64 hArgs hMantNz hFracExp F hPost'
  · rename_i hEq
    have hMantZ : mant64.truncate 32 = 0#32 := by
      simpa [bne_iff_ne, Decidable.not_not] using hEq
    have hPost' := hPost
    dsimp only at hPost'
    simp only [hMantZ, ↓reduceIte] at hPost'
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
        (hexStack ab bits32 f128Zero vScratch vScale vY ∗
         (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F)) ∗ hexRodata pl) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact Entails.trans (sepConj_mono (Entails.refl _) hPost')
      (wp_B64 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 f128Zero vScratch vScale vY sign64 hSign)

private theorem wp_B48
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bits32 : BitVec 32) (vScratch : Option (BitVec 128)) (vScale : BitVec 128)
    (vY : Option (BitVec 128)) (frac : BitVec 128)
    (oldErrno : BitVec 32) (sign64 emin64 rp1 mant64 : BitVec 64)
    (curPos : Nat) (hCurGe1 : 1 ≤ curPos)
    (hArgs : HexfloatArgsValid bits32 (emin64.truncate 32) (sign64.truncate 32))
    (hFracExp : (f128Exp frac).toNat ≤ 16600)
    (hPost :
      let emin := emin64.truncate 32
      let sign := sign64.truncate 32
      let signF := f128OfInt32 sign
      let fileF : SepProp :=
        shFileMem fPtr (bufPtr + BitVec.ofNat 64 (curPos - 1)) 0xffffffffffffffff#64
          bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ ptsTo bufPtr dq bs
      if mant64.truncate 32 = 0#32 then
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ fileF) ⊢
          post [.v128 (f128SignMulF64 sign 0#64)]
      else
        let e2Init : BitVec 64 := 0#64 + ((rp1 - 8#64) <<< 2)
        if (-emin.toInt) < e2Init.toInt then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ fileF) ⊢
            post [.v128 (f128Mul (f128Mul signF f128LdblMax) f128LdblMax)]
        else if e2Init.toInt < emin.toInt - 226 then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ fileF) ⊢
            post [.v128 (f128Mul (f128Mul signF f128LdblMin) f128LdblMin)]
        else
          let (mantN, fracN, e2N) := hexfloatNorm muslF128Ops (mant64.truncate 32) frac e2Init 32
          let bitsSub : Int := e2N.toInt + 32 - emin.toInt
          let bits' : BitVec 32 :=
            if bitsSub < bits32.toInt then
              if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
            else bits32
          let bias :=
            if bits'.toInt < 113 then
              f128Copysign (f64ToF128 (scalbnF64Model f64One (144#32 - bits'))) signF
            else f128Zero
          let (mantR, fracR) :=
            if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
              (mantN + 1#32, f128Zero)
            else (mantN, fracN)
          let yMant := f128Mul signF (f128OfUInt32 mantR)
          let yFrac := f128Mul signF fracR
          let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
          let isErr := f128CmpLe yFinal f128Zero == 0#32
          (tpidrOwn .discarded tp ∗
           ptsToU32 (tp - 0xa4#64) .full (if isErr then 34#32 else oldErrno) ∗ fileF) ⊢
            post [.v128 (scalbnlModelStd yFinal (e2N.truncate 32))]) :
    (hexRodata pl ∗
     hexStack ab bits32 f128Zero vScratch vScale vY ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 48
        [.int .w64 sign64, .int .w64 emin64, .int .w64 fPtr, .int .w64 (ab 0 + 80#64),
         .int .w64 rp1, .int .w64 mant64, .v128 frac] := by
  unfold shFileMem
  prog_steps_block
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub bufPtr hCurGe1]
  refine Entails.trans (by unfold shFileMem; sep_perm : _ ⊢
      hexRodata pl ∗ hexStack ab bits32 f128Zero vScratch vScale vY ∗
      tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
      (shFileMem fPtr (bufPtr + BitVec.ofNat 64 (curPos - 1)) 0xffffffffffffffff#64
        bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ ptsTo bufPtr dq bs)) ?_
  exact wp_B50 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 vScratch vScale vY frac
    oldErrno 0#64 sign64 emin64 rp1 mant64 hArgs hFracExp _ hPost

private theorem wp_B45
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bits32 : BitVec 32) (vScratch : Option (BitVec 128)) (vScale : BitVec 128)
    (vY : Option (BitVec 128)) (frac : BitVec 128)
    (oldErrno : BitVec 32) (c : BitVec 8) (sign64 emin64 pok64 rp1 mant64 : BitVec 64)
    (curPos : Nat)
    (hValid : ShStringValid bufPtr bs pos)
    (hCurGe1 : 1 ≤ curPos) (hCurLe : curPos ≤ bs.length) (hCurEnd : curPos = bs.length → c = 0#8)
    (hArgs : HexfloatArgsValid bits32 (emin64.truncate 32) (sign64.truncate 32))
    (hFracExp : (f128Exp frac).toNat ≤ 16600)
    (hPost :
      let emin := emin64.truncate 32
      let sign := sign64.truncate 32
      let pok := pok64.truncate 32
      let signF := f128OfInt32 sign
      let (expVal, endPos, abortShlim) :=
        if (c ||| 0x20#8) = 0x70#8 then
          let (e, ec) := scanexpPure (bs.drop curPos) pok
          if e = 0x8000000000000000#64 then
            if pok ≠ 0#32 then (0#64, curPos + ec - 1, false)
            else (0#64, curPos + ec, true)
          else (e, curPos + ec, false)
        else (0#64, curPos - 1, false)
      let rpos' := bufPtr + BitVec.ofNat 64 endPos
      let shcnt' := if abortShlim then bufPtr - rpos' else shcnt
      let fileF : SepProp :=
        shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
        ptsTo bufPtr dq bs
      endPos < bs.length →
      if abortShlim then
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ fileF) ⊢
          post [.v128 f128Zero]
      else if mant64.truncate 32 = 0#32 then
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ fileF) ⊢
          post [.v128 (f128SignMulF64 sign 0#64)]
      else
        let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
        if (-emin.toInt) < e2Init.toInt then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ fileF) ⊢
            post [.v128 (f128Mul (f128Mul signF f128LdblMax) f128LdblMax)]
        else if e2Init.toInt < emin.toInt - 226 then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ fileF) ⊢
            post [.v128 (f128Mul (f128Mul signF f128LdblMin) f128LdblMin)]
        else
          let (mantN, fracN, e2N) := hexfloatNorm muslF128Ops (mant64.truncate 32) frac e2Init 32
          let bitsSub : Int := e2N.toInt + 32 - emin.toInt
          let bits' : BitVec 32 :=
            if bitsSub < bits32.toInt then
              if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
            else bits32
          let bias :=
            if bits'.toInt < 113 then
              f128Copysign (f64ToF128 (scalbnF64Model f64One (144#32 - bits'))) signF
            else f128Zero
          let (mantR, fracR) :=
            if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
              (mantN + 1#32, f128Zero)
            else (mantN, fracN)
          let yMant := f128Mul signF (f128OfUInt32 mantR)
          let yFrac := f128Mul signF fracR
          let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
          let isErr := f128CmpLe yFinal f128Zero == 0#32
          (tpidrOwn .discarded tp ∗
           ptsToU32 (tp - 0xa4#64) .full (if isErr then 34#32 else oldErrno) ∗ fileF) ⊢
            post [.v128 (scalbnlModelStd yFinal (e2N.truncate 32))]) :
    (hexRodata pl ∗
     hexStack ab bits32 f128Zero vScratch vScale vY ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 45
        [.int .w64 (c.zeroExtend 64), .int .w64 sign64, .int .w64 emin64, .int .w64 fPtr,
         .int .w64 pok64, .int .w64 (ab 0 + 80#64), .int .w64 rp1, .int .w64 mant64, .v128 frac] := by
  prog_steps_block
  rw [trunc32_zext64_bv8 c]
  prog_branch
  · rename_i hNotP
    have hNeP : ¬((c ||| 0x20#8) = 0x70#8) := by
      intro hEq
      have := (isPByte_iff c).mpr hEq
      simp [this] at hNotP
    have hPost' := hPost
    dsimp only at hPost'
    simp only [hNeP, ↓reduceIte, Bool.false_eq_true] at hPost'
    exact wp_B48 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 vScratch vScale vY frac
      oldErrno sign64 emin64 rp1 mant64 curPos hCurGe1 hArgs hFracExp (hPost' (by omega))
  · rename_i hIsP
    have hEqP : (c ||| 0x20#8) = 0x70#8 := by
      apply (isPByte_iff c).mp
      simpa [bne_iff_ne, Decidable.not_not] using hIsP
    have hCurLt : curPos < bs.length := by
      by_cases hEqLen : curPos = bs.length
      · have h0 := hCurEnd hEqLen; subst h0; exact absurd hEqP (by decide)
      · omega
    have hValidCur : ShStringValid bufPtr bs curPos := shStringValid_at hValid hCurLt
    unfold hexStack
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ slot128 (ab 0 + 64#64) vY ∗ _)
      (arm64_wpOps_store_slot128 (by dsimp only [envGet, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, Val.as64]) rfl ?_)
    let frameS : SepProp :=
      hexRodata pl ∗
      ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 12 ∗
      ptsToU32 (ab 0 + 12#64) .full bits32 ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 f128Zero) ∗
      slot128 (ab 0 + 32#64) vScratch ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 vScale) ∗
      ptsTo (ab 0 + 64#64) .full (leBytes128 frac) ∗
      tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
    refine Entails.trans (by dsimp only [frameS]; sep_perm : _ ⊢
        (shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
          bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ ptsTo bufPtr dq bs) ∗ frameS)
      (arm64_wpOps_call (F := frameS) (ext_scanexp pl fPtr bufPtr tp bs shcnt ab curPos) ?_ ?_)
    · dsimp only [envGetList, List.map, envGet, List.getD]
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact sepConj_mono (pure_sepConj_intro_left ⟨trivial, hValidCur⟩ (Entails.refl _)) (Entails.refl _)
    · dsimp only [envGetList, List.map, envGet, List.getD, List.reverse, List.append]
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine elim_rets_w64 fun rExp => ?_
      have hPokTr : ((pok64.truncate 32).zeroExtend 64).truncate 32 = pok64.truncate 32 := by bv_omega
      rw [hPokTr]
      refine Entails.trans (by sep_perm : _ ⊢
          ⌜rExp = (scanexpPure (bs.drop curPos) (pok64.truncate 32)).1 ∧
            curPos + (scanexpPure (bs.drop curPos) (pok64.truncate 32)).2 < bs.length⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hrExp, hEndLt⟩ => ?_
      subst hrExp
      dsimp only [frameS]
      prog_steps_block
      prog_branch
      · rename_i hExpOk
        have hExpNe : (scanexpPure (bs.drop curPos) (pok64.truncate 32)).1 ≠ 0x8000000000000000#64 := by
          simpa [bne_iff_ne] using hExpOk
        have hPost' := hPost
        dsimp only at hPost'
        simp only [hEqP, hExpNe, ↓reduceIte, Bool.false_eq_true] at hPost'
        refine Entails.trans (by dsimp only [hexStack, slot128]; sep_perm : _ ⊢
            hexRodata pl ∗ hexStack ab bits32 f128Zero vScratch vScale (some frac) ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
            (shFileMem fPtr (bufPtr + BitVec.ofNat 64 (curPos + (scanexpPure (bs.drop curPos) (pok64.truncate 32)).2))
              0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
             ptsTo bufPtr dq bs)) ?_
        exact wp_B50 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 vScratch vScale (some frac) frac
          oldErrno _ sign64 emin64 rp1 mant64 hArgs hFracExp _ (hPost' hEndLt)
      · rename_i hExpMin
        have hExpEq : (scanexpPure (bs.drop curPos) (pok64.truncate 32)).1 = 0x8000000000000000#64 := by
          simpa [bne_iff_ne, Decidable.not_not] using hExpMin
        prog_steps_block
        prog_branch
        · rename_i hPokZ
          have hPokEq0 : pok64.truncate 32 = 0#32 := by simpa using hPokZ
          have hPokNotNe : ¬(pok64.truncate 32 ≠ 0#32) := by simp [hPokEq0]
          have hPost' := hPost
          dsimp only at hPost'
          simp only [hEqP, hExpEq, hPokNotNe, ↓reduceIte] at hPost'
          prog_steps_block
          let endP := curPos + (scanexpPure (bs.drop curPos) (pok64.truncate 32)).2
          let frameL : SepProp :=
            hexRodata pl ∗ hexStack ab bits32 f128Zero vScratch vScale (some frac) ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
            ptsTo bufPtr dq bs
          refine Entails.trans (by dsimp only [frameL, hexStack, slot128, endP]; sep_perm : _ ⊢
              shFileMem fPtr (bufPtr + BitVec.ofNat 64 endP) 0xffffffffffffffff#64
                bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ frameL)
            (arm64_wpOps_call (F := frameL) (ext_shlim pl fPtr bufPtr tp bs shcnt ab (bufPtr + BitVec.ofNat 64 endP)) ?_ ?_)
          · dsimp only [envGetList, List.map, envGet, List.getD]
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            exact sepConj_mono (pure_sepConj_intro_left trivial (Entails.refl _)) (Entails.refl _)
          · dsimp only [envGetList, List.map, envGet, List.getD, List.reverse, List.append]
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            refine elim_rets_nil ?_
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            prog_steps_block
            hex_call_emp (ext_floatsitf pl fPtr bufPtr tp bs shcnt ab)
            refine elim_rets_v128 fun rZ => pure_sepConj_elim_left fun hrZ => ?_
            have hrZ' : rZ = f128Zero := by
              simpa [show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl, f128OfInt32_zero] using hrZ
            subst hrZ'
            prog_steps_block
            refine Entails.trans (by dsimp only [frameL, hexStack, slot128, endP]; sep_perm : _ ⊢
                (hexStack ab bits32 f128Zero vScratch vScale (some frac) ∗
                 (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
                  shFileMem fPtr (bufPtr + BitVec.ofNat 64 endP) 0xffffffffffffffff#64
                    bufPtr 0xffffffffffffffff#64 0#64 (bufPtr - (bufPtr + BitVec.ofNat 64 endP)) ∗
                  ptsTo bufPtr dq bs)) ∗ hexRodata pl) ?_
            refine Entails.trans (sepConj_elim_left _ _) ?_
            exact Entails.trans
              (sepConj_mono (hexStack_reclaim ab bits32 f128Zero vScratch vScale (some frac)) (hPost' hEndLt))
              (bupd_frame_r _ _)
        · rename_i hPokNz
          have hPokNe0 : pok64.truncate 32 ≠ 0#32 := by simpa using hPokNz
          have hPokTrue : (pok64.truncate 32 ≠ 0#32) = True := eq_true hPokNe0
          have hPost' := hPost
          dsimp only at hPost'
          simp only [hEqP, hExpEq, hPokTrue, ↓reduceIte, Bool.false_eq_true] at hPost'
          refine Entails.trans (by dsimp only [hexStack, slot128]; sep_perm : _ ⊢
              hexRodata pl ∗ hexStack ab bits32 f128Zero vScratch vScale (some frac) ∗
              tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
              shFileMem fPtr (bufPtr + BitVec.ofNat 64 (curPos + (scanexpPure (bs.drop curPos) (pok64.truncate 32)).2))
                0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
              ptsTo bufPtr dq bs) ?_
          exact wp_B48 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 vScratch vScale (some frac) frac
            oldErrno sign64 emin64 rp1 mant64
            (curPos + (scanexpPure (bs.drop curPos) (pok64.truncate 32)).2)
            (by omega) hArgs hFracExp (hPost' (by omega))

private theorem shl4_iter_eq (m : BitVec 32) :
    ∀ (n : Nat),
      ((m <<< 4) <<< (4 * n)) = m <<< (4 * (n + 1)) := fun n => by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_shiftLeft]
  by_cases h1 : i < 4 * n
  · have h2 : i < 4 * (n + 1) := by omega
    simp [h1, h2]
  · by_cases h2 : i < 4 * (n + 1)
    · have h3 : i - 4 * n < 4 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬(i - 4 * n < 4) := by omega
      have h4 : i - 4 * n - 4 = i - 4 * (n + 1) := by omega
      simp [h1, h2, h3, h4]

private theorem shl4_ge8_zero (m : BitVec 32) (n : Nat) (hn : 8 ≤ n) :
    m <<< (4 * n) = 0#32 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_zero]
  have : i < 4 * n := by omega
  simp [this]

private theorem wp_B44
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bits32 : BitVec 32) (vScratch : Option (BitVec 128)) (vScale : BitVec 128)
    (vY : Option (BitVec 128)) (frac : BitVec 128)
    (oldErrno : BitVec 32) (c : BitVec 8) (sign64 emin64 pok64 rp1 : BitVec 64)
    (curPos : Nat)
    (hValid : ShStringValid bufPtr bs pos)
    (hCurGe1 : 1 ≤ curPos) (hCurLe : curPos ≤ bs.length) (hCurEnd : curPos = bs.length → c = 0#8)
    (hArgs : HexfloatArgsValid bits32 (emin64.truncate 32) (sign64.truncate 32))
    (hFracExp : (f128Exp frac).toNat ≤ 16600) :
    ∀ (n : Nat) (rem64 mant64 : BitVec 64),
      1 ≤ n → n < 2 ^ 64 → rem64 = 0#64 - BitVec.ofNat 64 n →
      let mantSh : BitVec 32 := if n < 8 then (mant64.truncate 32) <<< (4 * n) else 0#32
      let emin := emin64.truncate 32
      let sign := sign64.truncate 32
      let pok := pok64.truncate 32
      let signF := f128OfInt32 sign
      let (expVal, endPos, abortShlim) :=
        if (c ||| 0x20#8) = 0x70#8 then
          let (e, ec) := scanexpPure (bs.drop curPos) pok
          if e = 0x8000000000000000#64 then
            if pok ≠ 0#32 then (0#64, curPos + ec - 1, false)
            else (0#64, curPos + ec, true)
          else (e, curPos + ec, false)
        else (0#64, curPos - 1, false)
      let rpos' := bufPtr + BitVec.ofNat 64 endPos
      let shcnt' := if abortShlim then bufPtr - rpos' else shcnt
      let fileF : SepProp :=
        shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
        ptsTo bufPtr dq bs
      (endPos < bs.length →
        if abortShlim then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ fileF) ⊢
            post [.v128 f128Zero]
        else if mantSh = 0#32 then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ fileF) ⊢
            post [.v128 (f128SignMulF64 sign 0#64)]
        else
          let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
          if (-emin.toInt) < e2Init.toInt then
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ fileF) ⊢
              post [.v128 (f128Mul (f128Mul signF f128LdblMax) f128LdblMax)]
          else if e2Init.toInt < emin.toInt - 226 then
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ fileF) ⊢
              post [.v128 (f128Mul (f128Mul signF f128LdblMin) f128LdblMin)]
          else
            let (mantN, fracN, e2N) := hexfloatNorm muslF128Ops mantSh frac e2Init 32
            let bitsSub : Int := e2N.toInt + 32 - emin.toInt
            let bits' : BitVec 32 :=
              if bitsSub < bits32.toInt then
                if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
              else bits32
            let bias :=
              if bits'.toInt < 113 then
                f128Copysign (f64ToF128 (scalbnF64Model f64One (144#32 - bits'))) signF
              else f128Zero
            let (mantR, fracR) :=
              if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
                (mantN + 1#32, f128Zero)
              else (mantN, fracN)
            let yMant := f128Mul signF (f128OfUInt32 mantR)
            let yFrac := f128Mul signF fracR
            let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
            let isErr := f128CmpLe yFinal f128Zero == 0#32
            (tpidrOwn .discarded tp ∗
             ptsToU32 (tp - 0xa4#64) .full (if isErr then 34#32 else oldErrno) ∗ fileF) ⊢
              post [.v128 (scalbnlModelStd yFinal (e2N.truncate 32))]) →
      (hexRodata pl ∗
       hexStack ab bits32 f128Zero vScratch vScale vY ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
        (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 44
          [.int .w64 (c.zeroExtend 64), .int .w64 sign64, .int .w64 emin64, .int .w64 fPtr,
           .int .w64 pok64, .int .w64 (ab 0 + 80#64), .int .w64 rem64, .int .w64 rp1,
           .int .w64 mant64, .v128 frac] := by
  intro n
  induction n with
  | zero => intro _ _ h1; omega
  | succ k ih =>
    intro rem64 mant64 h1 hLt hRem
    subst hRem
    dsimp only
    intro hPost
    prog_steps_block
    have hMantTr : ((mant64.truncate 32 <<< 4).zeroExtend 64).truncate 32 =
        mant64.truncate 32 <<< 4 := by bv_omega
    cases k with
    | zero =>
      have hOvf : ProofLib.V4.evalOvfPred .addU .w64 (0#64 - BitVec.ofNat 64 1) 1#64 = true := by
        decide
      prog_branch_true
      have hPost' := hPost
      simp only [show (1 : Nat) < 8 by decide, ↓reduceIte] at hPost'
      rw [← hMantTr] at hPost'
      exact wp_B45 onExit pl fPtr bufPtr tp bs pos shcnt ab post bits32 vScratch vScale vY frac
        oldErrno c sign64 emin64 pok64 rp1 ((mant64.truncate 32 <<< 4).zeroExtend 64)
        curPos hValid hCurGe1 hCurLe hCurEnd hArgs hFracExp hPost'
    | succ k' =>
      have hOvf : ProofLib.V4.evalOvfPred .addU .w64 (0#64 - BitVec.ofNat 64 (k' + 2)) 1#64 = false := by
        change BitVec.uaddOverflow (0#64 - BitVec.ofNat 64 (k' + 2)) 1#64 = false
        unfold BitVec.uaddOverflow
        have hSub : (0#64 - BitVec.ofNat 64 (k' + 2)).toNat = 2 ^ 64 - (k' + 2) := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hSub, show (1#64 : BitVec 64).toNat = 1 from rfl]
        exact decide_eq_false (by omega)
      prog_branch_false
      have hNextRem : (0#64 - BitVec.ofNat 64 (k' + 2)) + 1#64 = 0#64 - BitVec.ofNat 64 (k' + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hMantEq :
          (if k' + 1 < 8 then ((mant64.truncate 32 <<< 4).zeroExtend 64).truncate 32 <<< (4 * (k' + 1)) else 0#32) =
          (if k' + 2 < 8 then mant64.truncate 32 <<< (4 * (k' + 2)) else 0#32) := by
        rw [hMantTr, shl4_iter_eq]
        by_cases h7 : k' + 2 < 8
        · have h6 : k' + 1 < 8 := by omega
          simp [h7, h6]
        · by_cases h6 : k' + 1 < 8
          · simp only [h7, h6, ↓reduceIte]
            exact shl4_ge8_zero _ (k' + 2) (by omega)
          · simp [h7, h6]
      have hPost' := hPost
      rw [← hMantEq] at hPost'
      exact ih ((0#64 - BitVec.ofNat 64 (k' + 2)) + 1#64) ((mant64.truncate 32 <<< 4).zeroExtend 64)
        (by omega) (by omega) hNextRem hPost'

private theorem wp_B41
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bits32 : BitVec 32) (vScratch : Option (BitVec 128)) (vScale : BitVec 128)
    (vY : Option (BitVec 128))
    (oldErrno : BitVec 32) (sign64 emin64 pok64 : BitVec 64)
    (st : HexParseState) (curPos : Nat)
    (hValid : ShStringValid bufPtr bs pos)
    (hCurGe3 : 3 ≤ curPos) (hCurLe : curPos ≤ bs.length) (hCurEnd : curPos = bs.length → st.c = 0#8)
    (hArgs : HexfloatArgsValid bits32 (emin64.truncate 32) (sign64.truncate 32))
    (hFracExp : (f128Exp st.frac).toNat ≤ 16600)
    (hPost :
      let emin := emin64.truncate 32
      let sign := sign64.truncate 32
      let pok := pok64.truncate 32
      if !st.gotdig then
        let endPos :=
          if pok ≠ 0#32 then
            if st.gotrad then curPos - 3 else curPos - 2
          else curPos - 1
        let rpos' := bufPtr + BitVec.ofNat 64 endPos
        let shcnt' := if pok = 0#32 then bufPtr - rpos' else shcnt
        let fileF : SepProp :=
          shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
          ptsTo bufPtr dq bs
        endPos < bs.length →
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ fileF) ⊢
          post [.v128 (f128SignMulF64 sign 0#64)]
      else
        let rp1 := if st.gotrad then st.rp else st.dc
        let mantSh :=
          if st.dc.toInt < 8 then
            if 0 ≤ st.dc.toInt then st.mant <<< (4 * (8 - st.dc.toNat)) else 0#32
          else st.mant
        let (expVal, endPos, abortShlim) :=
          if (st.c ||| 0x20#8) = 0x70#8 then
            let (e, ec) := scanexpPure (bs.drop curPos) pok
            if e = 0x8000000000000000#64 then
              if pok ≠ 0#32 then (0#64, curPos + ec - 1, false)
              else (0#64, curPos + ec, true)
            else (e, curPos + ec, false)
          else (0#64, curPos - 1, false)
        let rpos' := bufPtr + BitVec.ofNat 64 endPos
        let shcnt' := if abortShlim then bufPtr - rpos' else shcnt
        let fileF : SepProp :=
          shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
          ptsTo bufPtr dq bs
        endPos < bs.length →
        if abortShlim then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ fileF) ⊢
            post [.v128 f128Zero]
        else if mantSh = 0#32 then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ fileF) ⊢
            post [.v128 (f128SignMulF64 sign 0#64)]
        else
          let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
          let signF := f128OfInt32 sign
          if (-emin.toInt) < e2Init.toInt then
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ fileF) ⊢
              post [.v128 (f128Mul (f128Mul signF f128LdblMax) f128LdblMax)]
          else if e2Init.toInt < emin.toInt - 226 then
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ fileF) ⊢
              post [.v128 (f128Mul (f128Mul signF f128LdblMin) f128LdblMin)]
          else
            let (mantN, fracN, e2N) := hexfloatNorm muslF128Ops mantSh st.frac e2Init 32
            let bitsSub : Int := e2N.toInt + 32 - emin.toInt
            let bits' : BitVec 32 :=
              if bitsSub < bits32.toInt then
                if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
              else bits32
            let bias :=
              if bits'.toInt < 113 then
                f128Copysign (f64ToF128 (scalbnF64Model f64One (144#32 - bits'))) signF
              else f128Zero
            let (mantR, fracR) :=
              if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
                (mantN + 1#32, f128Zero)
              else (mantN, fracN)
            let yMant := f128Mul signF (f128OfUInt32 mantR)
            let yFrac := f128Mul signF fracR
            let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
            let isErr := f128CmpLe yFinal f128Zero == 0#32
            (tpidrOwn .discarded tp ∗
             ptsToU32 (tp - 0xa4#64) .full (if isErr then 34#32 else oldErrno) ∗ fileF) ⊢
              post [.v128 (scalbnlModelStd yFinal (e2N.truncate 32))]) :
    (hexRodata pl ∗
     hexStack ab bits32 f128Zero vScratch vScale vY ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab post).wpBlk 41
        [.int .w64 (st.c.zeroExtend 64), .int .w64 sign64, .int .w64 emin64, .int .w64 fPtr,
         .int .w64 pok64, .int .w64 (ab 0 + 80#64),
         .int .w64 (if st.gotrad then 1#64 else 0#64),
         .int .w64 (if st.gotdig then 1#64 else 0#64),
         .int .w64 st.rp, .int .w64 (st.mant.zeroExtend 64), .int .w64 st.dc, .v128 st.frac] := by
  have hSign : sign64.truncate 32 = 1#32 ∨ sign64.truncate 32 = BitVec.ofInt 32 (-1) :=
    (hexfloatArgsValid_cases hArgs).2
  prog_steps_block
  cases hGd : st.gotdig with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_branch_true
    unfold shFileMem
    prog_steps_block
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub bufPtr (by omega : 1 ≤ curPos)]
    prog_branch
    · rename_i hPokZ
      have hPokEq0 : pok64.truncate 32 = 0#32 := by simpa using hPokZ
      have hPost' := hPost
      dsimp only at hPost'
      simp only [hGd, Bool.not_false, hPokEq0, ne_eq, not_true_eq_false, ↓reduceIte] at hPost'
      prog_steps_block
      let frame63 : SepProp :=
        hexRodata pl ∗ hexStack ab bits32 f128Zero vScratch vScale vY ∗
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
        ptsTo bufPtr dq bs
      refine Entails.trans (by unfold shFileMem; dsimp only [frame63]; sep_perm : _ ⊢
          shFileMem fPtr (bufPtr + BitVec.ofNat 64 (curPos - 1)) 0xffffffffffffffff#64
            bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ frame63)
        (arm64_wpOps_call (F := frame63) (ext_shlim pl fPtr bufPtr tp bs shcnt ab (bufPtr + BitVec.ofNat 64 (curPos - 1))) ?_ ?_)
      · dsimp only [envGetList, List.map, envGet, List.getD]
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact sepConj_mono (pure_sepConj_intro_left trivial (Entails.refl _)) (Entails.refl _)
      · dsimp only [envGetList, List.map, envGet, List.getD, List.reverse, List.append]
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine elim_rets_nil ?_
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD]
        refine Entails.trans (by dsimp only [frame63]; sep_perm : _ ⊢
            (hexStack ab bits32 f128Zero vScratch vScale vY ∗
             (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
              shFileMem fPtr (bufPtr + BitVec.ofNat 64 (curPos - 1)) 0xffffffffffffffff#64
                bufPtr 0xffffffffffffffff#64 0#64 (bufPtr - (bufPtr + BitVec.ofNat 64 (curPos - 1))) ∗
              ptsTo bufPtr dq bs)) ∗ hexRodata pl) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        exact Entails.trans (sepConj_mono (Entails.refl _) (hPost' (by omega)))
          (wp_B64 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 f128Zero vScratch vScale vY sign64 hSign)
    · rename_i hPokNz
      have hPokNe0 : pok64.truncate 32 ≠ 0#32 := by simpa using hPokNz
      have hPokTrue : (pok64.truncate 32 ≠ 0#32) = True := eq_true hPokNe0
      prog_steps_block
      rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub bufPtr (by omega : 2 ≤ curPos)]
      cases hGr : st.gotrad with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        prog_branch_true
        have hPost' := hPost
        dsimp only at hPost'
        simp only [hGd, Bool.not_false, hPokTrue, hPokNe0, hGr, Bool.false_eq_true, ↓reduceIte] at hPost'
        refine Entails.trans (by unfold shFileMem; sep_perm : _ ⊢
            (hexStack ab bits32 f128Zero vScratch vScale vY ∗
             (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
              shFileMem fPtr (bufPtr + BitVec.ofNat 64 (curPos - 2)) 0xffffffffffffffff#64
                bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
              ptsTo bufPtr dq bs)) ∗ hexRodata pl) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        exact Entails.trans (sepConj_mono (Entails.refl _) (hPost' (by omega)))
          (wp_B64 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 f128Zero vScratch vScale vY sign64 hSign)
      | true =>
        simp only [↓reduceIte]
        prog_branch_false
        prog_steps_block
        rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub bufPtr (by omega : 3 ≤ curPos)]
        have hPost' := hPost
        dsimp only at hPost'
        simp only [hGd, Bool.not_false, hPokTrue, hPokNe0, hGr, ↓reduceIte] at hPost'
        refine Entails.trans (by unfold shFileMem; sep_perm : _ ⊢
            (hexStack ab bits32 f128Zero vScratch vScale vY ∗
             (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
              shFileMem fPtr (bufPtr + BitVec.ofNat 64 (curPos - 3)) 0xffffffffffffffff#64
                bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
              ptsTo bufPtr dq bs)) ∗ hexRodata pl) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        exact Entails.trans (sepConj_mono (Entails.refl _) (hPost' (by omega)))
          (wp_B64 onExit pl fPtr bufPtr tp bs shcnt ab post bits32 f128Zero vScratch vScale vY sign64 hSign)
  | true =>
    simp only [↓reduceIte]
    prog_branch_false
    prog_steps_block
    have hRp1 : (if ((if st.gotrad then (1#64 : BitVec 64) else 0#64).truncate 32 == 0#32) = true
        then st.dc else st.rp) = (if st.gotrad then st.rp else st.dc) := by
      cases st.gotrad <;> rfl
    rw [hRp1]
    have hPost' := hPost
    dsimp only at hPost'
    simp only [hGd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPost'
    prog_branch
    · rename_i hGt7
      have hNotLt8 : ¬(st.dc.toInt < 8) := by
        have : (7#64 : BitVec 64).toInt < st.dc.toInt := by simpa [BitVec.slt] using hGt7
        have h7 : (7#64 : BitVec 64).toInt = 7 := by decide
        omega
      simp only [hNotLt8, ↓reduceIte] at hPost'
      have hMantTr : (st.mant.zeroExtend 64).truncate 32 = st.mant := by bv_omega
      rw [← hMantTr] at hPost'
      exact wp_B45 onExit pl fPtr bufPtr tp bs pos shcnt ab post bits32 vScratch vScale vY st.frac
        oldErrno st.c sign64 emin64 pok64 (if st.gotrad then st.rp else st.dc)
        (st.mant.zeroExtend 64) curPos hValid (by omega) hCurLe hCurEnd hArgs hFracExp hPost'
    · rename_i hLe7
      have hLt8 : st.dc.toInt < 8 := by
        have : ¬((7#64 : BitVec 64).toInt < st.dc.toInt) := by simpa [BitVec.slt] using hLe7
        have h7 : (7#64 : BitVec 64).toInt = 7 := by decide
        omega
      simp only [hLt8, ↓reduceIte] at hPost'
      prog_steps_block
      let n : Nat := (0#64 - (st.dc - 8#64)).toNat
      have hRemEq : st.dc - 8#64 = 0#64 - BitVec.ofNat 64 n := by
        dsimp only [n]
        rw [BitVec.ofNat_toNat]
        bv_omega
      have hNGe1 : 1 ≤ n := by
        dsimp only [n]
        have hNe8 : st.dc ≠ 8#64 := by
          intro h; rw [h] at hLt8; exact absurd hLt8 (by decide)
        have hNe0 : st.dc - 8#64 ≠ 0#64 := by
          intro h; apply hNe8; bv_omega
        have hPos : (st.dc - 8#64).toNat ≠ 0 := fun h => hNe0 (BitVec.eq_of_toNat_eq h)
        have hLt64 := (st.dc - 8#64).isLt
        rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
      have hNLt64 : n < 2 ^ 64 := (0#64 - (st.dc - 8#64)).isLt
      have hMantTr : (st.mant.zeroExtend 64).truncate 32 = st.mant := by bv_omega
      have hMantShEq :
          (if n < 8 then (st.mant.zeroExtend 64).truncate 32 <<< (4 * n) else 0#32) =
          (if 0 ≤ st.dc.toInt then st.mant <<< (4 * (8 - st.dc.toNat)) else 0#32) := by
        rw [hMantTr]
        have hDcInt := BitVec.toInt_eq_toNat_cond st.dc
        by_cases hNonNeg : 0 ≤ st.dc.toInt
        · have hDcLt8 : st.dc.toNat < 8 := by split at hDcInt <;> omega
          have hNEq : n = 8 - st.dc.toNat := by
            dsimp only [n]
            simp only [BitVec.toNat_sub, BitVec.toNat_zero, show (8#64 : BitVec 64).toNat = 8 from rfl]
            omega
          by_cases hDc0 : st.dc.toNat = 0
          · have hN8 : n = 8 := by omega
            simp only [hNonNeg, hN8, hDc0, ↓reduceIte, show ¬(8 < 8) by omega]
            exact (shl4_ge8_zero st.mant 8 (by omega)).symm
          · have hNLt8 : 8 - st.dc.toNat < 8 := by omega
            simp only [hNonNeg, hNEq, hNLt8, ↓reduceIte]
        · have hDcGe : 2 ^ 63 ≤ st.dc.toNat := by split at hDcInt <;> omega
          have hNGe8 : 8 ≤ n := by
            dsimp only [n]
            have hDcLt := st.dc.isLt
            simp only [BitVec.toNat_sub, BitVec.toNat_zero, show (8#64 : BitVec 64).toNat = 8 from rfl]
            omega
          simp only [hNonNeg, show ¬(n < 8) by omega, ↓reduceIte]
      rw [← hMantShEq] at hPost'
      exact wp_B44 onExit pl fPtr bufPtr tp bs pos shcnt ab post bits32 vScratch vScale vY st.frac
        oldErrno st.c sign64 emin64 pok64 (if st.gotrad then st.rp else st.dc) curPos
        hValid (by omega) hCurLe hCurEnd hArgs hFracExp
        n (st.dc - 8#64) (st.mant.zeroExtend 64) hNGe1 hNLt64 hRemEq hPost'

private theorem next_lt_of_ne_zero {bs : List (BitVec 8)} {k : Nat}
    (hLast : bs.getLast? = some 0#8) (hk : k < bs.length) (hne : bs[k] ≠ 0#8) :
    k + 1 < bs.length := by
  by_cases hlt : k + 1 < bs.length
  · exact hlt
  · exfalso
    have heq : k = bs.length - 1 := by omega
    have hget : bs.getLast? = some bs[k] := by
      rw [List.getLast?_eq_getElem?]; simp [heq]
    rw [hLast] at hget
    exact hne (Option.some.inj hget).symm

private theorem zext64_zext32_bv8 (b : BitVec 8) :
    (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by
  revert b; decide

private def hexAfterDigitsRes (bsAfterBase : List (BitVec 8))
    (bits emin sign pok : BitVec 32) (st : HexParseState) : FloatscanResult :=
  if !st.gotdig then
    let consErr :=
      if pok ≠ 0#32 then
        if st.gotrad then st.consumed - 3 else st.consumed - 2
      else st.consumed - 1
    { retVal := f128SignMulF64 sign 0#64, consumed := consErr,
      errnoOpt := none, didResetShlim := pok = 0#32 }
  else
    let rp1 := if st.gotrad then st.rp else st.dc
    let mantSh :=
      if st.dc.toInt < 8 then
        if 0 ≤ st.dc.toInt then st.mant <<< (4 * (8 - st.dc.toNat)) else 0#32
      else st.mant
    let bsAfter := bsAfterBase.drop (st.consumed - 2)
    let (expVal, consAfter, abortShlim) :=
      if (st.c ||| 0x20#8) = 0x70#8 then
        let (e, ec) := scanexpPure bsAfter pok
        if e = 0x8000000000000000#64 then
          if pok ≠ 0#32 then (0#64, st.consumed + ec - 1, false)
          else (0#64, st.consumed + ec, true)
        else (e, st.consumed + ec, false)
      else (0#64, st.consumed - 1, false)
    if abortShlim then
      { retVal := f128Zero, consumed := consAfter, errnoOpt := none, didResetShlim := true }
    else if mantSh = 0#32 then
      { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
        errnoOpt := none, didResetShlim := false }
    else
      let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
      let signF := f128OfInt32 sign
      if (-emin.toInt) < e2Init.toInt then
        { retVal := f128Mul (f128Mul signF f128LdblMax) f128LdblMax,
          consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
      else if e2Init.toInt < emin.toInt - 226 then
        { retVal := f128Mul (f128Mul signF f128LdblMin) f128LdblMin,
          consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
      else
        let (mantN, fracN, e2N) := hexfloatNorm muslF128Ops mantSh st.frac e2Init 32
        let bitsSub : Int := e2N.toInt + 32 - emin.toInt
        let bits' : BitVec 32 :=
          if bitsSub < bits.toInt then
            if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
          else bits
        let bias :=
          if bits'.toInt < 113 then
            let b0 := f64ToF128 (scalbnF64Model f64One (144#32 - bits'))
            f128Copysign b0 signF
          else f128Zero
        let (mantR, fracR) :=
          if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
            (mantN + 1#32, f128Zero)
          else (mantN, fracN)
        let yMant := f128Mul signF (f128OfUInt32 mantR)
        let yFrac := f128Mul signF fracR
        let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
        let isErr := f128CmpLe yFinal f128Zero == 0#32
        { retVal := scalbnlModelStd yFinal (BitVec.truncate 32 e2N),
          consumed := consAfter,
          errnoOpt := if isErr then some 34#32 else none,
          didResetShlim := false }

private theorem hexfloatAfterDigits_eq_post
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (oldErrno : BitVec 32)
    (bits64 emin64 sign64 pok64 : BitVec 64)
    (vScratch : Option (BitVec 128)) (vScale : BitVec 128) (vY : Option (BitVec 128))
    (st : HexParseState) (curPos : Nat)
    (hPos : 2 ≤ pos) (hValid : ShStringValid bufPtr bs pos)
    (hConsGe3 : 3 ≤ st.consumed) (hCurEq : curPos = pos - 2 + st.consumed)
    (hCurLe : curPos ≤ bs.length) (hCurEnd : curPos = bs.length → st.c = 0#8)
    (hArgs : HexfloatArgsValid (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32))
    (hFracExp : (f128Exp st.frac).toNat ≤ 16600)
    (hRes :
      hexfloatPure muslF128Ops (bs.drop pos)
        (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32) =
      hexAfterDigitsRes (bs.drop pos)
        (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32) st) :
    (hexRodata pl ∗
     hexStack ab (bits64.truncate 32) f128Zero vScratch vScale vY ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
        ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
          [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpBlk 41
        [.int .w64 (st.c.zeroExtend 64), .int .w64 sign64, .int .w64 emin64, .int .w64 fPtr,
         .int .w64 pok64, .int .w64 (ab 0 + 80#64),
         .int .w64 (if st.gotrad then 1#64 else 0#64),
         .int .w64 (if st.gotdig then 1#64 else 0#64),
         .int .w64 st.rp, .int .w64 (st.mant.zeroExtend 64), .int .w64 st.dc, .v128 st.frac] := by
  refine wp_B41 onExit pl fPtr bufPtr tp bs pos shcnt ab _ (bits64.truncate 32) vScratch vScale vY
    oldErrno sign64 emin64 pok64 st curPos hValid (by omega) hCurLe hCurEnd hArgs hFracExp ?_
  dsimp only [hfV4Spec]
  rw [hRes]
  unfold hexAfterDigitsRes
  have hDropCur : (bs.drop pos).drop (st.consumed - 2) = bs.drop curPos := by
    rw [List.drop_drop]; congr 1; omega
  rw [hDropCur]
  cases hGd : st.gotdig with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    intro hEndLt
    have hPosEq :
        pos - 2 + (if pok64.truncate 32 ≠ 0#32 then
          if st.gotrad then st.consumed - 3 else st.consumed - 2
        else st.consumed - 1) =
        if pok64.truncate 32 ≠ 0#32 then
          if st.gotrad then curPos - 3 else curPos - 2
        else curPos - 1 := by
      by_cases hp : pok64.truncate 32 ≠ 0#32 <;> cases st.gotrad <;> simp [hp] <;> omega
    dsimp only [Option.getD]
    rw [hPosEq]
    by_cases hp0 : pok64.truncate 32 = 0#32
    · simp only [hp0, decide_true, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨trivial, by simpa [hp0] using hEndLt⟩ (by sep_perm)
    · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨trivial, hEndLt⟩ (by sep_perm)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hJoin : ∀ (expVal : BitVec 64) (consAfter endPos : Nat) (abortShlim : Bool),
        pos - 2 + consAfter = endPos →
        endPos < bs.length →
        let bits := bits64.truncate 32
        let emin := emin64.truncate 32
        let sign := sign64.truncate 32
        let signF := f128OfInt32 sign
        let rp1 := if st.gotrad then st.rp else st.dc
        let mantSh :=
          if st.dc.toInt < 8 then
            if 0 ≤ st.dc.toInt then st.mant <<< (4 * (8 - st.dc.toNat)) else 0#32
          else st.mant
        let rpos' := bufPtr + BitVec.ofNat 64 endPos
        let shcnt' := if abortShlim then bufPtr - rpos' else shcnt
        let fileF : SepProp :=
          shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
          ptsTo bufPtr dq bs
        let res : FloatscanResult :=
          if abortShlim then
            { retVal := f128Zero, consumed := consAfter, errnoOpt := none, didResetShlim := true }
          else if mantSh = 0#32 then
            { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
              errnoOpt := none, didResetShlim := false }
          else
            let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
            if (-emin.toInt) < e2Init.toInt then
              { retVal := f128Mul (f128Mul signF f128LdblMax) f128LdblMax,
                consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
            else if e2Init.toInt < emin.toInt - 226 then
              { retVal := f128Mul (f128Mul signF f128LdblMin) f128LdblMin,
                consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
            else
              let (mantN, fracN, e2N) := hexfloatNorm muslF128Ops mantSh st.frac e2Init 32
              let bitsSub : Int := e2N.toInt + 32 - emin.toInt
              let bits' : BitVec 32 :=
                if bitsSub < bits.toInt then
                  if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
                else bits
              let bias :=
                if bits'.toInt < 113 then
                  let b0 := f64ToF128 (scalbnF64Model f64One (144#32 - bits'))
                  f128Copysign b0 signF
                else f128Zero
              let (mantR, fracR) :=
                if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
                  (mantN + 1#32, f128Zero)
                else (mantN, fracN)
              let yMant := f128Mul signF (f128OfUInt32 mantR)
              let yFrac := f128Mul signF fracR
              let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
              let isErr := f128CmpLe yFinal f128Zero == 0#32
              { retVal := scalbnlModelStd yFinal (BitVec.truncate 32 e2N),
                consumed := consAfter,
                errnoOpt := if isErr then some 34#32 else none,
                didResetShlim := false }
        let postOf (rv : BitVec 128) : SepProp :=
          let rposP := bufPtr + BitVec.ofNat 64 (pos - 2 + res.consumed)
          let shcntP := if res.didResetShlim then bufPtr - rposP else shcnt
          ⌜rv = res.retVal ∧ pos - 2 + res.consumed < bs.length⌝ ∗
          tpidrOwn .discarded tp ∗
          ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno) ∗
          shFileMem fPtr rposP 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcntP ∗
          ptsTo bufPtr dq bs
        if abortShlim then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ fileF) ⊢ postOf f128Zero
        else if mantSh = 0#32 then
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ fileF) ⊢ postOf (f128SignMulF64 sign 0#64)
        else
          let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
          if (-emin.toInt) < e2Init.toInt then
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ fileF) ⊢
              postOf (f128Mul (f128Mul signF f128LdblMax) f128LdblMax)
          else if e2Init.toInt < emin.toInt - 226 then
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ fileF) ⊢
              postOf (f128Mul (f128Mul signF f128LdblMin) f128LdblMin)
          else
            let (mantN, fracN, e2N) := hexfloatNorm muslF128Ops mantSh st.frac e2Init 32
            let bitsSub : Int := e2N.toInt + 32 - emin.toInt
            let bits' : BitVec 32 :=
              if bitsSub < bits.toInt then
                if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
              else bits
            let bias :=
              if bits'.toInt < 113 then
                f128Copysign (f64ToF128 (scalbnF64Model f64One (144#32 - bits'))) signF
              else f128Zero
            let (mantR, fracR) :=
              if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
                (mantN + 1#32, f128Zero)
              else (mantN, fracN)
            let yMant := f128Mul signF (f128OfUInt32 mantR)
            let yFrac := f128Mul signF fracR
            let yFinal := f128Sub (f128Add (f128Add bias yMant) yFrac) bias
            let isErr := f128CmpLe yFinal f128Zero == 0#32
            (tpidrOwn .discarded tp ∗
             ptsToU32 (tp - 0xa4#64) .full (if isErr then 34#32 else oldErrno) ∗ fileF) ⊢
              postOf (scalbnlModelStd yFinal (e2N.truncate 32)) := by
      intro expVal consAfter endPos abortShlim hConsEq hEndLt
      dsimp only
      cases abortShlim with
      | true =>
        simp only [↓reduceIte, Option.getD, hConsEq]
        exact pure_sepConj_intro_left ⟨trivial, hEndLt⟩ (by sep_perm)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hM0 : (if st.dc.toInt < 8 then
            if 0 ≤ st.dc.toInt then st.mant <<< (4 * (8 - st.dc.toNat)) else 0#32
          else st.mant) = 0#32
        · simp only [hM0, ↓reduceIte, Option.getD, hConsEq]
          exact pure_sepConj_intro_left ⟨trivial, hEndLt⟩ (by sep_perm)
        · simp only [hM0, ↓reduceIte]
          by_cases hOv : -(emin64.truncate 32).toInt <
              (expVal + (((if st.gotrad then st.rp else st.dc) - 8#64) <<< 2)).toInt
          · simp only [hOv, ↓reduceIte, Option.getD, hConsEq]
            exact pure_sepConj_intro_left ⟨trivial, hEndLt⟩ (by sep_perm)
          · simp only [hOv, ↓reduceIte]
            by_cases hUf : (expVal + (((if st.gotrad then st.rp else st.dc) - 8#64) <<< 2)).toInt <
                (emin64.truncate 32).toInt - 226
            · simp only [hUf, ↓reduceIte, Option.getD, hConsEq]
              exact pure_sepConj_intro_left ⟨trivial, hEndLt⟩ (by sep_perm)
            · simp only [hUf, ↓reduceIte, hConsEq]
              have hGetD : ∀ (b : Bool),
                  (if b = true then some 34#32 else none).getD oldErrno =
                  if b = true then 34#32 else oldErrno := fun b => by cases b <;> rfl
              rw [hGetD]
              exact pure_sepConj_intro_left ⟨trivial, hEndLt⟩ (by sep_perm)
    by_cases hP : (st.c ||| 0x20#8) = 0x70#8
    · simp only [hP, ↓reduceIte]
      rcases hSc : scanexpPure (bs.drop curPos) (pok64.truncate 32) with ⟨e, ec⟩
      dsimp only
      by_cases hE : e = 0x8000000000000000#64
      · simp only [hE, ↓reduceIte]
        by_cases hPok : pok64.truncate 32 = 0#32
        · simp only [hPok, ne_eq, not_true_eq_false, ↓reduceIte]
          intro hEndLt
          dsimp only [Option.getD]
          rw [show pos - 2 + (st.consumed + ec) = curPos + ec by omega]
          exact pure_sepConj_intro_left ⟨trivial, hEndLt⟩ (by sep_perm)
        · have hPokT : (pok64.truncate 32 ≠ 0#32) = True := eq_true hPok
          simp only [hPokT, ↓reduceIte]
          exact fun hEndLt => hJoin 0#64 (st.consumed + ec - 1) (curPos + ec - 1) false (by omega) hEndLt
      · simp only [hE, ↓reduceIte]
        exact fun hEndLt => hJoin e (st.consumed + ec) (curPos + ec) false (by omega) hEndLt
    · simp only [hP, ↓reduceIte]
      exact fun hEndLt => hJoin 0#64 (st.consumed - 1) (curPos - 1) false (by omega) hEndLt

private def HexLoopInv (bs : List (BitVec 8)) (pos curPos dcNat : Nat) (st : HexParseState) : Prop :=
  3 ≤ curPos ∧ curPos ≤ bs.length ∧
  3 ≤ st.consumed ∧ curPos = pos - 2 + st.consumed ∧
  (curPos = bs.length → st.c = 0#8) ∧
  True ∧
  st.dc = BitVec.ofNat 64 dcNat ∧
  dcNat ≤ curPos ∧
  (let k := if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22
   st.scale = hexScale k ∧
   (f128Exp st.frac).toNat ≤ 16418 + 3 * (k + if st.gottail then 1 else 0))

private theorem hexLoopInv_dc_lt8_iff {bs : List (BitVec 8)} {pos curPos dcNat : Nat}
    {st : HexParseState} (hInv : HexLoopInv bs pos curPos dcNat st)
    (hLen : bs.length < 2 ^ 64 - 1) :
    ((7#64).slt st.dc = true ↔ ¬(st.dc.toInt < 8)) ∧
    (¬(st.dc.toInt < 8) → 8 ≤ dcNat ∧ dcNat < 2 ^ 63 ∧
      ((29#64).ult st.dc = true ↔ ¬(st.dc.toInt < 30))) := by
  have hDcLt : dcNat < 2 ^ 64 := by
    have := hInv.2.1; have := hInv.2.2.2.2.2.2.2.1; omega
  have hDcToNat : st.dc.toNat = dcNat := by
    rw [hInv.2.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDcLt]
  have hDcInt := BitVec.toInt_eq_toNat_cond st.dc
  have h7 : (7#64 : BitVec 64).toInt = 7 := by decide
  refine ⟨?_, ?_⟩
  · simp only [BitVec.slt, decide_eq_true_eq, h7]; omega
  · intro hNotLt8
    have hGe8 : 8 ≤ dcNat ∧ dcNat < 2 ^ 63 := by
      split at hDcInt <;> omega
    have hIntEq : st.dc.toInt = ↑dcNat := by
      split at hDcInt <;> omega
    refine ⟨hGe8.1, hGe8.2, ?_⟩
    simp only [BitVec.ult, decide_eq_true_eq, hDcToNat,
      show (29#64 : BitVec 64).toNat = 29 from rfl, hIntEq]
    omega

private theorem wp_B38_of_dispatch
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (oldErrno : BitVec 32)
    (bits64 emin64 sign64 pok64 : BitVec 64)
    (curPos : Nat) (st : HexParseState)
    (vScratch : Option (BitVec 128)) (vY : Option (BitVec 128))
    (hCurLt : curPos < bs.length)
    (hB27 :
      let b := bs[curPos]
      (b.zeroExtend 32 - 0x30#32).ult 0xa#32 = true →
      (hexRodata pl ∗
       hexStack ab (bits64.truncate 32) f128Zero vScratch st.scale vY ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 (curPos + 1)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
        (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
          ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
            [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpBlk 27
          [.int .w64 (b.zeroExtend 64), .int .w64 sign64, .int .w64 emin64, .int .w64 fPtr,
           .int .w64 pok64, .int .w64 (ab 0 + 80#64),
           .int .w64 ((b.zeroExtend 32 - 0x30#32).zeroExtend 64),
           .int .w64 (if st.gotrad then 1#64 else 0#64),
           .int .w64 st.rp, .int .w64 (st.mant.zeroExtend 64), .int .w64 st.dc,
           .int .w64 (if st.gottail then 1#64 else 0#64), .v128 st.frac,
           .int .w64 (b.zeroExtend 64)])
    (hB39 :
      let b := bs[curPos]
      (b.zeroExtend 32 - 0x30#32).ult 0xa#32 = false →
      (hexRodata pl ∗
       hexStack ab (bits64.truncate 32) f128Zero vScratch st.scale vY ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 (curPos + 1)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
        (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
          ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
            [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpBlk 39
          [.int .w64 (b.zeroExtend 64), .int .w64 sign64, .int .w64 emin64, .int .w64 fPtr,
           .int .w64 pok64, .int .w64 (ab 0 + 80#64),
           .int .w64 ((b.zeroExtend 32 - 0x30#32).zeroExtend 64),
           .int .w64 (if st.gotrad then 1#64 else 0#64),
           .int .w64 (if st.gotdig then 1#64 else 0#64),
           .int .w64 st.rp, .int .w64 (st.mant.zeroExtend 64), .int .w64 st.dc,
           .int .w64 (if st.gottail then 1#64 else 0#64), .v128 st.frac]) :
    (hexRodata pl ∗
     hexStack ab (bits64.truncate 32) f128Zero vScratch st.scale vY ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
        ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
          [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpBlk 38
        [.int .w64 sign64, .int .w64 emin64, .int .w64 fPtr, .int .w64 pok64,
         .int .w64 (ab 0 + 80#64), .int .w64 (bufPtr + BitVec.ofNat 64 curPos),
         .int .w64 (if st.gotrad then 1#64 else 0#64),
         .int .w64 (if st.gotdig then 1#64 else 0#64),
         .int .w64 st.rp, .int .w64 (st.mant.zeroExtend 64), .int .w64 st.dc,
         .int .w64 (if st.gottail then 1#64 else 0#64), .v128 st.frac] := by
  unfold shFileMem
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
  prog_branch
  · rename_i hDig
    rw [zext64_zext32_bv8]
    exact Entails.trans (by unfold shFileMem; sep_perm) (hB27 hDig)
  · rename_i hNotDig
    have hF : (bs[curPos].zeroExtend 32 - 0x30#32).ult 0xa#32 = false := by
      cases h : (bs[curPos].zeroExtend 32 - 0x30#32).ult 0xa#32
      · rfl
      · exact absurd h hNotDig
    exact Entails.trans (by unfold shFileMem; sep_perm) (hB39 hF)

private theorem wp_hexLoop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (oldErrno : BitVec 32)
    (bits64 emin64 sign64 pok64 : BitVec 64)
    (hPos : 2 ≤ pos) (hValid : ShStringValid bufPtr bs pos)
    (hArgs : HexfloatArgsValid (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32)) :
    ∀ (rem curPos dcNat : Nat) (st : HexParseState)
      (vScratch vY : Option (BitVec 128)),
      bs.length - curPos = rem →
      HexLoopInv bs pos curPos dcNat st →
      hexfloatPure muslF128Ops (bs.drop pos)
        (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32) =
        hexAfterDigitsRes (bs.drop pos)
          (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32)
          (hexfloatDigits muslF128Ops st (bs.drop curPos)) →
      ((∀ (cLowerOrZ : BitVec 64),
          isAsciiHexByte st.c = true → st.c ≠ 0x2e#8 →
          (if BitVec.slt 0x39#32 (st.c.zeroExtend 32)
           then cLowerOrZ.truncate 32 - 0x57#32
           else st.c.zeroExtend 32 - 0x30#32) = asciiHexVal st.c →
          (hexRodata pl ∗
           hexStack ab (bits64.truncate 32) f128Zero vScratch st.scale vY ∗
           tpidrOwn .discarded tp ∗
           ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
           shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
             bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
           ptsTo bufPtr dq bs) ⊢
            (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
              ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
                [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpBlk 27
              [.int .w64 (st.c.zeroExtend 64), .int .w64 sign64, .int .w64 emin64, .int .w64 fPtr,
               .int .w64 pok64, .int .w64 (ab 0 + 80#64),
               .int .w64 ((st.c.zeroExtend 32 - 0x30#32).zeroExtend 64),
               .int .w64 (if st.gotrad then 1#64 else 0#64),
               .int .w64 st.rp, .int .w64 (st.mant.zeroExtend 64), .int .w64 st.dc,
               .int .w64 (if st.gottail then 1#64 else 0#64), .v128 st.frac,
               .int .w64 cLowerOrZ]) ∧
       ((st.c.zeroExtend 32 - 0x30#32).ult 0xa#32 = false →
          (hexRodata pl ∗
           hexStack ab (bits64.truncate 32) f128Zero vScratch st.scale vY ∗
           tpidrOwn .discarded tp ∗
           ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
           shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
             bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
           ptsTo bufPtr dq bs) ⊢
            (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
              ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
                [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpBlk 39
              [.int .w64 (st.c.zeroExtend 64), .int .w64 sign64, .int .w64 emin64, .int .w64 fPtr,
               .int .w64 pok64, .int .w64 (ab 0 + 80#64),
               .int .w64 ((st.c.zeroExtend 32 - 0x30#32).zeroExtend 64),
               .int .w64 (if st.gotrad then 1#64 else 0#64),
               .int .w64 (if st.gotdig then 1#64 else 0#64),
               .int .w64 st.rp, .int .w64 (st.mant.zeroExtend 64), .int .w64 st.dc,
               .int .w64 (if st.gottail then 1#64 else 0#64), .v128 st.frac])) := by
  intro rem
  induction rem with
  | zero =>
    intro curPos dcNat st vScratch vY hRem hInv hRes
    have hCurEqLen : curPos = bs.length := by have := hInv.2.1; omega
    have hC0 : st.c = 0#8 := hInv.2.2.2.2.1 hCurEqLen
    have hDropNil : bs.drop curPos = [] := List.drop_of_length_le (by omega)
    have hStF : hexfloatDigits muslF128Ops st (bs.drop curPos) = st := by
      rw [hDropNil]; rfl
    have hRes' := hRes; rw [hStF] at hRes'
    have hFracExp : (f128Exp st.frac).toNat ≤ 16600 := by
      have h : (f128Exp st.frac).toNat ≤
          16418 + 3 * ((if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22) + if st.gottail then 1 else 0) :=
        hInv.2.2.2.2.2.2.2.2.2
      have hKLe : (if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22) ≤ 22 := by
        split
        · omega
        · exact Nat.min_le_right _ _
      have hGtLe : (if st.gottail then 1 else 0) ≤ 1 := by cases st.gottail <;> decide
      omega
    refine ⟨?_, ?_⟩
    · intro _ hHex; rw [hC0] at hHex; exact absurd hHex (by rw [isAsciiHexByte_zero]; decide)
    · intro _
      prog_steps_block
      have hNeDot : ((st.c.zeroExtend 64).truncate 32 == 0x2e#32) = false := by
        rw [hC0]; decide
      prog_branch_false
      prog_steps_block
      have hNotAlpha : (((st.c.zeroExtend 64).truncate 32 ||| 0x20#32).zeroExtend 64 |>.truncate 32 |>.sub 0x61#32).ule 5#32 = false := by
        rw [hC0]; decide
      prog_branch_false
      exact hexfloatAfterDigits_eq_post onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
        bits64 emin64 sign64 pok64 vScratch st.scale vY st curPos hPos hValid
        hInv.2.2.1 hInv.2.2.2.1 hInv.2.1 hInv.2.2.2.2.1 hArgs hFracExp hRes'
  | succ rem ih =>
    intro curPos dcNat st vScratch vY hRem hInv hRes
    have hCurLt : curPos < bs.length := by omega
    have hDropCons : bs.drop curPos = bs[curPos] :: bs.drop (curPos + 1) :=
      List.drop_eq_getElem_cons hCurLt
    have hLenLt64 : bs.length < 2 ^ 64 - 1 := by have := hValid.2.2; omega
    have hFracExp : (f128Exp st.frac).toNat ≤ 16600 := by
      have h : (f128Exp st.frac).toNat ≤
          16418 + 3 * ((if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22) + if st.gottail then 1 else 0) :=
        hInv.2.2.2.2.2.2.2.2.2
      have hKLe : (if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22) ≤ 22 := by
        split
        · omega
        · exact Nat.min_le_right _ _
      have hGtLe : (if st.gottail then 1 else 0) ≤ 1 := by cases st.gottail <;> decide
      omega
    have hB27Proof :
        ∀ (cLowerOrZ : BitVec 64),
          isAsciiHexByte st.c = true → st.c ≠ 0x2e#8 →
          (if BitVec.slt 0x39#32 (st.c.zeroExtend 32)
           then cLowerOrZ.truncate 32 - 0x57#32
           else st.c.zeroExtend 32 - 0x30#32) = asciiHexVal st.c →
          (hexRodata pl ∗
           hexStack ab (bits64.truncate 32) f128Zero vScratch st.scale vY ∗
           tpidrOwn .discarded tp ∗
           ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
           shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
             bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
           ptsTo bufPtr dq bs) ⊢
            (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
              ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
                [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpBlk 27
              [.int .w64 (st.c.zeroExtend 64), .int .w64 sign64, .int .w64 emin64, .int .w64 fPtr,
               .int .w64 pok64, .int .w64 (ab 0 + 80#64),
               .int .w64 ((st.c.zeroExtend 32 - 0x30#32).zeroExtend 64),
               .int .w64 (if st.gotrad then 1#64 else 0#64),
               .int .w64 st.rp, .int .w64 (st.mant.zeroExtend 64), .int .w64 st.dc,
               .int .w64 (if st.gottail then 1#64 else 0#64), .v128 st.frac,
               .int .w64 cLowerOrZ] := by
      intro cLowerOrZ hHex hNeDot hDEq
      have hStepDigits :
          hexfloatDigits muslF128Ops st (bs.drop curPos) =
          let d := asciiHexVal st.c
          let (mant', frac', scale', gottail') :=
            if st.dc.toInt < 8 then ((st.mant <<< 4) + d, st.frac, st.scale, st.gottail)
            else if st.dc.toInt < 30 then
              let sc' := f128Div st.scale (f128OfInt32 16#32)
              let fr' := f128Add st.frac (f128Mul (f128OfInt32 d) sc')
              (st.mant, fr', sc', st.gottail)
            else if d ≠ 0#32 ∧ !st.gottail then
              let fr' := f128Add st.frac (f128Mul f128Half st.scale)
              (st.mant, fr', st.scale, true)
            else (st.mant, st.frac, st.scale, st.gottail)
          hexfloatDigits muslF128Ops
            { st with mant := mant', frac := frac', scale := scale', gottail := gottail',
                      dc := st.dc + 1#64, gotdig := true, c := bs[curPos], consumed := st.consumed + 1 }
            (bs.drop (curPos + 1)) := by
        conv => lhs; rw [hDropCons, hexfloatDigits]
        simp only [hNeDot, hHex, ↓reduceIte]
        rfl
      have hRes' := hRes; rw [hStepDigits] at hRes'
      have hDTr :
          (if (BitVec.slt 0x39#32 ((st.c.zeroExtend 64).truncate 32)) = true
           then cLowerOrZ.truncate 32 - 0x57#32
           else st.c.zeroExtend 32 - 0x30#32) = asciiHexVal st.c := by
        rw [trunc32_zext64_bv8]; exact hDEq
      have hNextCurEnd : curPos + 1 = bs.length → bs[curPos] = 0#8 := by
        intro hEqLen
        have hget : bs.getLast? = some bs[curPos] := by
          rw [List.getLast?_eq_getElem?]; simp [show curPos = bs.length - 1 by omega]
        rw [hValid.1] at hget; exact (Option.some.inj hget).symm
      have hDcProps := hexLoopInv_dc_lt8_iff hInv hLenLt64
      have hDcNext : st.dc + 1#64 = BitVec.ofNat 64 (dcNat + 1) := by
        rw [hInv.2.2.2.2.2.2.1, BitVec.ofNat_add]
      have hRposNe : bufPtr + BitVec.ofNat 64 curPos ≠ 0xffffffffffffffff#64 :=
        hValid.addr_ne_neg1 (by omega)
      prog_steps_block
      rw [hDTr]
      prog_branch
      · rename_i hSgt7
        have hNotLt8 : ¬(st.dc.toInt < 8) := hDcProps.1.mp hSgt7
        have ⟨hDcGe8, hDcLt63, hUgt29Iff⟩ := hDcProps.2 hNotLt8
        simp only [hNotLt8, ↓reduceIte] at hRes'
        unfold hexStack
        prog_steps_block
        refine Entails.trans (by sep_perm : _ ⊢ slot128 (ab 0 + 64#64) vY ∗ _)
          (arm64_wpOps_store_slot128 (by dsimp only [envGet, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, Val.as64]) rfl ?_)
        prog_steps_block
        prog_branch
        · rename_i hUgt29
          have hNotLt30 : ¬(st.dc.toInt < 30) := hUgt29Iff.mp hUgt29
          have hDcGe30 : 30 ≤ dcNat := by
            have hToNat : st.dc.toNat = dcNat := by
              rw [hInv.2.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            simp only [BitVec.ult, decide_eq_true_eq, hToNat,
              show (29#64 : BitVec 64).toNat = 29 from rfl] at hUgt29
            omega
          simp only [hNotLt30, ↓reduceIte] at hRes'
          have hK22 : (if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22) = 22 := by
            rw [ite_eq_right (by omega)]; exact Nat.min_eq_right (by omega)
          have hK22' : (if dcNat + 1 ≤ 8 then 0 else Nat.min (dcNat + 1 - 8) 22) = 22 := by
            rw [ite_eq_right (by omega)]; exact Nat.min_eq_right (by omega)
          have hScale22 : st.scale = hexScale 22 := by
            have h : st.scale = hexScale (if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22) :=
              hInv.2.2.2.2.2.2.2.2.1
            rwa [hK22] at h
          have hFrac22 : (f128Exp st.frac).toNat ≤ 16418 + 3 * (22 + if st.gottail then 1 else 0) := by
            have h : (f128Exp st.frac).toNat ≤
                16418 + 3 * ((if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22) + if st.gottail then 1 else 0) :=
              hInv.2.2.2.2.2.2.2.2.2
            rwa [hK22] at h
          prog_steps_block
          prog_branch
          · rename_i hD0
            have hDEq0 : asciiHexVal st.c = 0#32 := by simpa using hD0
            simp only [hDEq0, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hRes'
            unfold shFileMem
            prog_steps_block
            prog_branch_false
            let stNext : HexParseState :=
              { st with dc := st.dc + 1#64, gotdig := true, c := bs[curPos], consumed := st.consumed + 1 }
            have hInvNext : HexLoopInv bs pos (curPos + 1) (dcNat + 1) stNext := by
              refine ⟨by have := hInv.1; omega, by omega, by dsimp only [stNext]; have := hInv.2.2.1; omega,
                by dsimp only [stNext]; have := hInv.2.2.2.1; omega, hNextCurEnd, trivial, hDcNext,
                by have := hInv.2.2.2.2.2.2.2.1; omega, ?_⟩
              dsimp only [stNext]; rw [hK22']; exact ⟨hScale22, hFrac22⟩
            have hIH := ih (curPos + 1) (dcNat + 1) stNext vScratch (some st.frac) (by omega) hInvNext hRes'
            refine Entails.trans ?_
              (wp_B38_of_dispatch onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
                bits64 emin64 sign64 pok64 curPos stNext vScratch (some st.frac) hCurLt
                (fun hDig => by
                  have hc := asciiHex_digit_case bs[curPos] (BitVec.lt_def.mpr (by simpa [BitVec.ult] using hDig))
                  exact hIH.1 (bs[curPos].zeroExtend 64) hc.1 hc.2.1 (by dsimp only [stNext]; simp [hc.2.2.1, hc.2.2.2.1]))
                (fun hNotDig => hIH.2 hNotDig))
            unfold shFileMem; dsimp only [hexStack, slot128, stNext]; sep_perm
          · rename_i hDNz
            have hDNe0 : asciiHexVal st.c ≠ 0#32 := by simpa using hDNz
            prog_steps_block
            cases hGt : st.gottail with
            | true =>
              simp only [↓reduceIte]
              prog_branch_true
              simp only [hGt, Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte] at hRes'
              unfold shFileMem
              prog_steps_block
              prog_branch_false
              let stNext : HexParseState :=
                { st with dc := st.dc + 1#64, gotdig := true, gottail := true, c := bs[curPos], consumed := st.consumed + 1 }
              have hInvNext : HexLoopInv bs pos (curPos + 1) (dcNat + 1) stNext := by
                refine ⟨by have := hInv.1; omega, by omega, by dsimp only [stNext]; have := hInv.2.2.1; omega,
                  by dsimp only [stNext]; have := hInv.2.2.2.1; omega, hNextCurEnd, trivial, hDcNext,
                  by have := hInv.2.2.2.2.2.2.2.1; omega, ?_⟩
                dsimp only [stNext]; rw [hK22']; exact ⟨hScale22, by simpa [hGt] using hFrac22⟩
              have hIH := ih (curPos + 1) (dcNat + 1) stNext vScratch (some st.frac) (by omega) hInvNext hRes'
              have hW := wp_B38_of_dispatch onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
                bits64 emin64 sign64 pok64 curPos stNext vScratch (some st.frac) hCurLt
                (fun hDig => by
                  have hc := asciiHex_digit_case bs[curPos] (BitVec.lt_def.mpr (by simpa [BitVec.ult] using hDig))
                  exact hIH.1 (bs[curPos].zeroExtend 64) hc.1 hc.2.1 (by dsimp only [stNext]; simp [hc.2.2.1, hc.2.2.2.1]))
                (fun hNotDig => hIH.2 hNotDig)
              dsimp only [stNext] at hW
              simp only [↓reduceIte] at hW
              refine Entails.trans ?_ hW
              unfold shFileMem; dsimp only [hexStack, slot128]; sep_perm
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              prog_branch_false
              have hDNe0T : (asciiHexVal st.c ≠ 0#32) = True := eq_true hDNe0
              simp only [hGt, hDNe0T, Bool.not_false, and_self, ↓reduceIte] at hRes'
              prog_steps_block
              hex_call_emp (ext_extend pl fPtr bufPtr tp bs shcnt ab)
              refine elim_rets_v128 fun rHalf => pure_sepConj_elim_left fun hrHalf => ?_
              have hrHalf' : rHalf = f128Half := by
                have hvfp : Arm64.vfpExpandImm64 96#8 = 0x3fe0000000000000#64 := by decide
                have htr : (BitVec.zeroExtend 128 (Arm64.vfpExpandImm64 96#8)).truncate 64 =
                    Arm64.vfpExpandImm64 96#8 := by bv_omega
                rw [htr, hvfp, f128Half_eq_extend] at hrHalf; exact hrHalf
              subst hrHalf'
              prog_steps_block
              hex_call_emp (ext_mul pl fPtr bufPtr tp bs shcnt ab)
              refine elim_rets_v128 fun rHS => pure_sepConj_elim_left fun hrHS => ?_
              have hHSExp : (f128Exp (f128Mul f128Half st.scale)).toNat ≤ 16387 := by
                rw [hScale22]
                exact f128Exp_f128Mul_le (E1 := 16383) (E2 := 16383) f128Half_exp_le
                  (hexScale_exp_le (by omega)) (by omega) (by omega) (by decide)
              have hrHS' : rHS = f128Mul f128Half st.scale :=
                f128ResultEq_eq_of_not_nan (hrHS (Or.inl f128Half_lo64_zero))
                  (f128IsNaN_of_exp_lt (by omega))
              subst hrHS'
              prog_steps_block
              hex_call_emp (ext_add pl fPtr bufPtr tp bs shcnt ab)
              refine elim_rets_v128 fun rFr' => pure_sepConj_elim_left fun hrFr' => ?_
              have hFr22F : (f128Exp st.frac).toNat ≤ 16418 + 3 * 22 := by
                simpa [hGt] using hFrac22
              have hFrNextExp : (f128Exp (f128Add st.frac (f128Mul f128Half st.scale))).toNat ≤ 16418 + 3 * (22 + 1) := by
                have h := f128Exp_f128Add_le (E := 16418 + 3 * 22) hFr22F (Nat.le_trans hHSExp (by omega)) (by omega) (by omega)
                omega
              have hrFr'' : rFr' = f128Add st.frac (f128Mul f128Half st.scale) := by
                simp only [BitVec.or_self] at hrFr'
                exact f128ResultEq_eq_of_not_nan hrFr' (f128IsNaN_of_exp_lt (by omega))
              subst hrFr''
              unfold shFileMem
              prog_steps_block
              prog_branch_true
              let stNext : HexParseState :=
                { st with frac := f128Add st.frac (f128Mul f128Half st.scale), gottail := true,
                          dc := st.dc + 1#64, gotdig := true, c := bs[curPos], consumed := st.consumed + 1 }
              have hInvNext : HexLoopInv bs pos (curPos + 1) (dcNat + 1) stNext := by
                refine ⟨by have := hInv.1; omega, by omega, by dsimp only [stNext]; have := hInv.2.2.1; omega,
                  by dsimp only [stNext]; have := hInv.2.2.2.1; omega, hNextCurEnd, trivial, hDcNext,
                  by have := hInv.2.2.2.2.2.2.2.1; omega, ?_⟩
                dsimp only [stNext]; rw [hK22']; exact ⟨hScale22, hFrNextExp⟩
              have hIH := ih (curPos + 1) (dcNat + 1) stNext vScratch (some st.frac) (by omega) hInvNext hRes'
              refine Entails.trans ?_
                (wp_B38_of_dispatch onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
                  bits64 emin64 sign64 pok64 curPos stNext vScratch (some st.frac) hCurLt
                  (fun hDig => by
                    have hc := asciiHex_digit_case bs[curPos] (BitVec.lt_def.mpr (by simpa [BitVec.ult] using hDig))
                    exact hIH.1 (bs[curPos].zeroExtend 64) hc.1 hc.2.1 (by dsimp only [stNext]; simp [hc.2.2.1, hc.2.2.2.1]))
                  (fun hNotDig => hIH.2 hNotDig))
              unfold shFileMem; dsimp only [hexStack, slot128, stNext]; sep_perm
        · rename_i hLe29
          have hLt30 : st.dc.toInt < 30 :=
            Classical.byContradiction fun hNot => hLe29 (hUgt29Iff.mpr hNot)
          have hDcLt30 : dcNat < 30 := by
            have hToNat : st.dc.toNat = dcNat := by
              rw [hInv.2.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            simp only [BitVec.ult, decide_eq_true_eq, hToNat,
              show (29#64 : BitVec 64).toNat = 29 from rfl] at hLe29
            omega
          simp only [hLt30, ↓reduceIte] at hRes'
          let k : Nat := dcNat - 8
          have hkLt22 : k < 22 := by omega
          have hKEq : (if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22) = k := by
            by_cases h8 : dcNat = 8
            · simp [k, h8]
            · rw [ite_eq_right (by omega)]; exact Nat.min_eq_left (by omega)
          have hKEq' : (if dcNat + 1 ≤ 8 then 0 else Nat.min (dcNat + 1 - 8) 22) = k + 1 := by
            rw [ite_eq_right (by omega), show dcNat + 1 - 8 = k + 1 by omega]; exact Nat.min_eq_left (by omega)
          have hScaleK : st.scale = hexScale k := by
            have h : st.scale = hexScale (if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22) :=
              hInv.2.2.2.2.2.2.2.2.1
            rwa [hKEq] at h
          have hFracK : (f128Exp st.frac).toNat ≤ 16418 + 3 * (k + if st.gottail then 1 else 0) := by
            have h : (f128Exp st.frac).toNat ≤
                16418 + 3 * ((if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22) + if st.gottail then 1 else 0) :=
              hInv.2.2.2.2.2.2.2.2.2
            rwa [hKEq] at h
          prog_steps 1
          hex_call_emp (ext_floatsitf pl fPtr bufPtr tp bs shcnt ab)
          refine elim_rets_v128 fun rDF => pure_sepConj_elim_left fun hrDF => ?_
          have hrDF' : rDF = f128OfInt32 (asciiHexVal st.c) := by
            have h2 : ((asciiHexVal st.c).zeroExtend 64).truncate 32 = asciiHexVal st.c := by bv_omega
            simpa [h2] using hrDF
          subst hrDF'
          prog_steps_block
          refine Entails.trans (by sep_perm : _ ⊢ slot128 (ab 0 + 32#64) vScratch ∗ _)
            (arm64_wpOps_store_slot128 rfl rfl ?_)
          hex_call_emp (ext_floatsitf pl fPtr bufPtr tp bs shcnt ab)
          refine elim_rets_v128 fun r16 => pure_sepConj_elim_left fun hr16 => ?_
          have hr16' : r16 = f128OfInt32 16#32 := by
            simpa [show (16#64 : BitVec 64).truncate 32 = 16#32 from rfl] using hr16
          subst hr16'
          prog_steps_block
          hex_call_emp (ext_div pl fPtr bufPtr tp bs shcnt ab)
          refine elim_rets_v128 fun rSc' => pure_sepConj_elim_left fun hrSc' => ?_
          have hrSc'' : rSc' = f128Div st.scale (f128OfInt32 16#32) := by
            simp only [BitVec.or_self] at hrSc'
            rw [hScaleK] at hrSc' ⊢
            exact f128ResultEq_eq_of_not_nan (hrSc' (hexScale_div_noUnderflow hkLt22))
              (hexScale_div_not_nan hkLt22)
          subst hrSc''
          have hScNextEq : f128Div st.scale (f128OfInt32 16#32) = hexScale (k + 1) := by
            rw [hScaleK]; exact hexScale_div16 hkLt22
          prog_steps_block
          hex_call_emp (ext_mul pl fPtr bufPtr tp bs shcnt ab)
          refine elim_rets_v128 fun rTerm => pure_sepConj_elim_left fun hrTerm => ?_
          have hTermExp : (f128Exp (f128Mul (f128OfInt32 (asciiHexVal st.c)) (f128Div st.scale (f128OfInt32 16#32)))).toNat ≤ 16418 := by
            rw [hScNextEq]
            exact f128Exp_f128Mul_le (E1 := 16414) (E2 := 16383) (f128Exp_ofInt32_le _)
              (hexScale_exp_le (by omega)) (by omega) (by omega) (by decide)
          have hrTerm' : rTerm = f128Mul (f128OfInt32 (asciiHexVal st.c)) (f128Div st.scale (f128OfInt32 16#32)) := by
            simp only [BitVec.or_self] at hrTerm
            have hDom : FsMulDomain (f128OfInt32 (asciiHexVal st.c)) (f128Div st.scale (f128OfInt32 16#32)) := by
              rw [hScNextEq]; exact Or.inr (Or.inl (hexScale_lo64_zero (by omega)))
            exact f128ResultEq_eq_of_not_nan (hrTerm hDom) (f128IsNaN_of_exp_lt (by omega))
          subst hrTerm'
          prog_steps_block
          hex_call_emp (ext_add pl fPtr bufPtr tp bs shcnt ab)
          refine elim_rets_v128 fun rFr' => pure_sepConj_elim_left fun hrFr' => ?_
          have hGtBnd : (if st.gottail then 1 else 0) ≤ 1 := by cases st.gottail <;> decide
          have hFrNextExp : (f128Exp (f128Add st.frac (f128Mul (f128OfInt32 (asciiHexVal st.c)) (f128Div st.scale (f128OfInt32 16#32))))).toNat ≤
              16418 + 3 * ((k + 1) + if st.gottail then 1 else 0) := by
            have h := f128Exp_f128Add_le (E := 16418 + 3 * (k + if st.gottail then 1 else 0))
              hFracK (Nat.le_trans hTermExp (by omega)) (by omega) (by omega)
            omega
          have hrFr'' : rFr' = f128Add st.frac (f128Mul (f128OfInt32 (asciiHexVal st.c)) (f128Div st.scale (f128OfInt32 16#32))) := by
            simp only [BitVec.or_self] at hrFr'
            exact f128ResultEq_eq_of_not_nan hrFr' (f128IsNaN_of_exp_lt (by omega))
          subst hrFr''
          unfold shFileMem
          prog_steps_block
          prog_branch_true
          let stNext : HexParseState :=
            { st with
              frac := f128Add st.frac (f128Mul (f128OfInt32 (asciiHexVal st.c)) (f128Div st.scale (f128OfInt32 16#32))),
              scale := f128Div st.scale (f128OfInt32 16#32),
              dc := st.dc + 1#64, gotdig := true, c := bs[curPos], consumed := st.consumed + 1 }
          have hInvNext : HexLoopInv bs pos (curPos + 1) (dcNat + 1) stNext := by
            refine ⟨by have := hInv.1; omega, by omega, by dsimp only [stNext]; have := hInv.2.2.1; omega,
              by dsimp only [stNext]; have := hInv.2.2.2.1; omega, hNextCurEnd, trivial, hDcNext,
              by have := hInv.2.2.2.2.2.2.2.1; omega, ?_⟩
            dsimp only [stNext]; rw [hKEq']; exact ⟨hScNextEq, hFrNextExp⟩
          have hIH := ih (curPos + 1) (dcNat + 1) stNext
            (some (f128OfInt32 (asciiHexVal st.c))) (some st.frac) (by omega) hInvNext hRes'
          refine Entails.trans ?_
            (wp_B38_of_dispatch onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
              bits64 emin64 sign64 pok64 curPos stNext
              (some (f128OfInt32 (asciiHexVal st.c))) (some st.frac) hCurLt
              (fun hDig => by
                have hc := asciiHex_digit_case bs[curPos] (BitVec.lt_def.mpr (by simpa [BitVec.ult] using hDig))
                exact hIH.1 (bs[curPos].zeroExtend 64) hc.1 hc.2.1 (by dsimp only [stNext]; simp [hc.2.2.1, hc.2.2.2.1]))
              (fun hNotDig => hIH.2 hNotDig))
          unfold shFileMem; dsimp only [hexStack, slot128, stNext]; simp only [BitVec.or_self]; sep_perm
      · rename_i hNotSgt7
        have hLt8 : st.dc.toInt < 8 :=
          Classical.byContradiction fun hNot => hNotSgt7 (hDcProps.1.mpr hNot)
        simp only [hLt8, ↓reduceIte] at hRes'
        unfold shFileMem
        prog_steps_block
        prog_branch_true
        rw [BitVec.add_comm (asciiHexVal st.c) (st.mant <<< 4)]
        let stNext : HexParseState :=
          { st with mant := (st.mant <<< 4) + asciiHexVal st.c,
                    dc := st.dc + 1#64, gotdig := true, c := bs[curPos], consumed := st.consumed + 1 }
        have hKUnch : (if dcNat + 1 ≤ 8 then 0 else Nat.min (dcNat + 1 - 8) 22) =
            (if dcNat ≤ 8 then 0 else Nat.min (dcNat - 8) 22) := by
          have hDcToNat : st.dc.toNat = dcNat := by
            rw [hInv.2.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hInv.2.1; have := hInv.2.2.2.2.2.2.2.1; omega)]
          have hDcInt := BitVec.toInt_eq_toNat_cond st.dc
          by_cases h8 : dcNat < 8
          · simp [show dcNat ≤ 8 by omega, show dcNat + 1 ≤ 8 by omega]
          · have hGe63 : 2 ^ 63 ≤ dcNat := by split at hDcInt <;> omega
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            change min (dcNat + 1 - 8) 22 = min (dcNat - 8) 22
            rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
        have hInvNext : HexLoopInv bs pos (curPos + 1) (dcNat + 1) stNext := by
          refine ⟨by have := hInv.1; omega, by omega, by dsimp only [stNext]; have := hInv.2.2.1; omega,
            by dsimp only [stNext]; have := hInv.2.2.2.1; omega, hNextCurEnd, trivial, hDcNext,
            by have := hInv.2.2.2.2.2.2.2.1; omega, ?_⟩
          dsimp only [stNext]; rw [hKUnch]; exact hInv.2.2.2.2.2.2.2.2
        have hIH := ih (curPos + 1) (dcNat + 1) stNext vScratch vY (by omega) hInvNext hRes'
        refine Entails.trans ?_
          (wp_B38_of_dispatch onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
            bits64 emin64 sign64 pok64 curPos stNext vScratch vY hCurLt
            (fun hDig => by
              have hc := asciiHex_digit_case bs[curPos] (BitVec.lt_def.mpr (by simpa [BitVec.ult] using hDig))
              exact hIH.1 (bs[curPos].zeroExtend 64) hc.1 hc.2.1 (by dsimp only [stNext]; simp [hc.2.2.1, hc.2.2.2.1]))
            (fun hNotDig => hIH.2 hNotDig))
        unfold shFileMem; dsimp only [stNext]; sep_perm
    refine ⟨hB27Proof, ?_⟩
    intro hNotDig
    have hNotDigLt : ¬(st.c.zeroExtend 32 - 0x30#32 < 10#32) := by
      rw [BitVec.lt_def]
      simpa [BitVec.ult] using hNotDig
    prog_steps_block
    rw [trunc32_zext64_bv8]
    by_cases hIsDot : (st.c.zeroExtend 32 == 0x2e#32) = true
    · rw [ite_eq_left hIsDot]
      have hCEqDot : st.c = 0x2e#8 := by
        have h32 : st.c.zeroExtend 32 = 0x2e#32 := by simpa using hIsDot
        bv_omega
      prog_steps_block
      have hNeDotFalse : ((st.c.zeroExtend 64).truncate 32 != 0x2e#32) = false := by
        rw [hCEqDot]; decide
      prog_branch_false
      prog_steps_block
      cases hGr : st.gotrad with
      | true =>
        simp only [↓reduceIte]
        prog_branch_true
        have hStF : hexfloatDigits muslF128Ops st (bs.drop curPos) = st := by
          conv => lhs; rw [hDropCons, hexfloatDigits]
          simp only [hCEqDot, hGr, ↓reduceIte]
        have hRes' := hRes; rw [hStF] at hRes'
        have hB41 := hexfloatAfterDigits_eq_post (dq := dq) onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
          bits64 emin64 sign64 pok64 vScratch st.scale vY st curPos hPos hValid
          hInv.2.2.1 hInv.2.2.2.1 hInv.2.1 hInv.2.2.2.2.1 hArgs hFracExp hRes'
        simpa [hGr] using hB41
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        prog_branch_false
        unfold shFileMem
        prog_steps_block
        have hRposNe : bufPtr + BitVec.ofNat 64 curPos ≠ 0xffffffffffffffff#64 :=
          hValid.addr_ne_neg1 (by omega)
        prog_branch_true
        have hStepDigits :
            hexfloatDigits muslF128Ops st (bs.drop curPos) =
            hexfloatDigits muslF128Ops
              { st with rp := st.dc, gotrad := true, c := bs[curPos], consumed := st.consumed + 1 }
              (bs.drop (curPos + 1)) := by
          conv => lhs; rw [hDropCons, hexfloatDigits]
          simp only [hCEqDot, hGr, Bool.false_eq_true, ↓reduceIte]
        have hRes' := hRes; rw [hStepDigits] at hRes'
        have hNextCurEnd : curPos + 1 = bs.length → bs[curPos] = 0#8 := by
          intro hEqLen
          have hget : bs.getLast? = some bs[curPos] := by
            rw [List.getLast?_eq_getElem?]; simp [show curPos = bs.length - 1 by omega]
          rw [hValid.1] at hget; exact (Option.some.inj hget).symm
        let stNext : HexParseState :=
          { st with rp := st.dc, gotrad := true, c := bs[curPos], consumed := st.consumed + 1 }
        have hInvNext : HexLoopInv bs pos (curPos + 1) dcNat stNext :=
          ⟨by have := hInv.1; omega, by omega, by dsimp only [stNext]; have := hInv.2.2.1; omega,
           by dsimp only [stNext]; have := hInv.2.2.2.1; omega, hNextCurEnd, trivial,
           hInv.2.2.2.2.2.2.1, by have := hInv.2.2.2.2.2.2.2.1; omega, hInv.2.2.2.2.2.2.2.2⟩
        have hIH := ih (curPos + 1) dcNat stNext vScratch vY (by omega) hInvNext hRes'
        refine Entails.trans ?_
          (wp_B38_of_dispatch onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
            bits64 emin64 sign64 pok64 curPos stNext vScratch vY hCurLt
            (fun hDig => by
              have hc := asciiHex_digit_case bs[curPos] (BitVec.lt_def.mpr (by simpa [BitVec.ult] using hDig))
              exact hIH.1 (bs[curPos].zeroExtend 64) hc.1 hc.2.1 (by dsimp only [stNext]; simp [hc.2.2.1, hc.2.2.2.1]))
            (fun hNotDig' => hIH.2 hNotDig'))
        unfold shFileMem; dsimp only [stNext]; sep_perm
    · rw [ite_eq_right hIsDot]
      have hCNeDot : st.c ≠ 0x2e#8 := by
        intro h; rw [h] at hIsDot; exact hIsDot (by decide)
      prog_steps_block
      have hLowTr : ((st.c.zeroExtend 32 ||| 0x20#32).zeroExtend 64).truncate 32 =
          st.c.zeroExtend 32 ||| 0x20#32 := by bv_omega
      by_cases hIsAlpha : ((st.c.zeroExtend 32 ||| 0x20#32) - 0x61#32).ule 5#32 = true
      · simp only [hIsAlpha, ↓reduceIte]
        have hAlphaLe : (st.c.zeroExtend 32 ||| 0x20#32) - 0x61#32 ≤ 5#32 :=
          BitVec.le_def.mpr (by simpa [BitVec.ule] using hIsAlpha)
        have hc := asciiHex_alpha_case st.c hNotDigLt hCNeDot hAlphaLe
        prog_steps_block
        have hNeDotTrue : ((st.c.zeroExtend 64).truncate 32 != 0x2e#32) = true := by
          rw [trunc32_zext64_bv8, bne_iff_ne]
          intro h; apply hCNeDot; bv_omega
        prog_branch_true
        exact hB27Proof ((st.c.zeroExtend 32 ||| 0x20#32).zeroExtend 64) hc.1 hCNeDot
          (by rw [hLowTr]; simp [hc.2.1, hc.2.2.1])
      · rw [ite_eq_right hIsAlpha]
        have hNotAlphaLe : ¬((st.c.zeroExtend 32 ||| 0x20#32) - 0x61#32 ≤ 5#32) :=
          fun h => hIsAlpha (by simpa [BitVec.ule] using BitVec.le_def.mp h)
        have hNotHex : isAsciiHexByte st.c = false := asciiHex_none_case st.c hNotDigLt hCNeDot hNotAlphaLe
        have hStF : hexfloatDigits muslF128Ops st (bs.drop curPos) = st := by
          conv => lhs; rw [hDropCons, hexfloatDigits]
          simp only [hCNeDot, hNotHex, Bool.false_eq_true, ↓reduceIte]
        have hRes' := hRes; rw [hStF] at hRes'
        exact hexfloatAfterDigits_eq_post onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
          bits64 emin64 sign64 pok64 vScratch st.scale vY st curPos hPos hValid
          hInv.2.2.1 hInv.2.2.2.1 hInv.2.1 hInv.2.2.2.2.1 hArgs hFracExp hRes'

private theorem wp_B21
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (oldErrno : BitVec 32)
    (bits64 emin64 sign64 pok64 : BitVec 64)
    (c2 : BitVec 8) (gr2 gd2 : Bool) (rp0 : BitVec 64) (curPos : Nat)
    (hPos : 2 ≤ pos) (hValid : ShStringValid bufPtr bs pos)
    (hArgs : HexfloatArgsValid (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32))
    (hCurGe3 : 3 ≤ curPos) (hCurLe : curPos ≤ bs.length)
    (hCurEnd : curPos = bs.length → c2 = 0#8)
    (hConsGe3 : 3 ≤ curPos + 2 - pos)
    (hRes :
      let st0 : HexParseState :=
        { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
          gotrad := gr2, gotdig := gd2, gottail := false, c := c2, consumed := curPos + 2 - pos }
      hexfloatPure muslF128Ops (bs.drop pos)
        (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32) =
      hexAfterDigitsRes (bs.drop pos)
        (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32)
        (hexfloatDigits muslF128Ops st0 (bs.drop curPos))) :
    (hexRodata pl ∗
     hexStack ab (bits64.truncate 32) f128Zero none f128One none ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
        ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
          [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpBlk 21
        [.int .w64 (c2.zeroExtend 64), .int .w64 sign64, .int .w64 emin64, .int .w64 fPtr,
         .int .w64 pok64, .int .w64 (ab 0 + 80#64),
         .int .w64 (if gr2 then 1#64 else 0#64),
         .int .w64 (if gd2 then 1#64 else 0#64),
         .int .w64 rp0] := by
  let st0 : HexParseState :=
    { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
      gotrad := gr2, gotdig := gd2, gottail := false, c := c2, consumed := curPos + 2 - pos }
  have hInv0 : HexLoopInv bs pos curPos 0 st0 := by
    refine ⟨hCurGe3, hCurLe, hConsGe3, by dsimp only [st0]; omega, hCurEnd, trivial, rfl, by omega, ?_⟩
    dsimp only [st0]
    simp only [show (0 : Nat) ≤ 8 by omega, ↓reduceIte, Bool.false_eq_true]
    exact ⟨hexScale_zero.symm, Nat.le_trans f128Zero_exp_le (by omega)⟩
  have hLoop := wp_hexLoop (dq := dq) onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
    bits64 emin64 sign64 pok64 hPos hValid hArgs (bs.length - curPos) curPos 0 st0 none none rfl hInv0 hRes
  unfold hexStack
  prog_steps_block
  dsimp only [Val.decodeLE]
  rw [word128OfBytesLE_take_leBytes128, trunc32_zext64_bv8, zext64_zext32_bv8]
  prog_branch
  · rename_i hUge10
    have hNotDig : (c2.zeroExtend 32 - 0x30#32).ult 0xa#32 = false := by
      have h : (10#32 : BitVec 32).toNat ≤ (c2.zeroExtend 32 - 0x30#32).toNat := by
        simpa [BitVec.ule] using hUge10
      exact decide_eq_false (by omega)
    refine Entails.trans (by dsimp only [hexStack, st0]; sep_perm : _ ⊢ _) (hLoop.2 hNotDig)
  · rename_i hLt10
    have hDig : (c2.zeroExtend 32 - 0x30#32) < 10#32 := by
      have h : ¬((10#32 : BitVec 32).toNat ≤ (c2.zeroExtend 32 - 0x30#32).toNat) := by
        simpa [BitVec.ule] using hLt10
      exact BitVec.lt_def.mpr (by omega)
    have hc := asciiHex_digit_case c2 hDig
    prog_steps_block
    refine Entails.trans (by dsimp only [hexStack, st0]; sep_perm : _ ⊢
        hexRodata pl ∗ hexStack ab (bits64.truncate 32) f128Zero none st0.scale none ∗
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
        shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
          bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ ptsTo bufPtr dq bs) ?_
    exact hLoop.1 (c2.zeroExtend 64) hc.1 hc.2.1 (by dsimp only [st0]; simp [hc.2.2.1, hc.2.2.2.1])

private theorem ptsTo_encodeLE_w32_eq (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    ptsTo a dq (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a dq v := rfl

private theorem allocaRes_hexfloat_split (ab : AllocaId → BitVec 64) :
    allocaRes hexfloat_l2.allocas ab ⊢
      ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 12 ∗
      ptsToUninit (ab 0 + 12#64) 4 ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗
      slot128 (ab 0 + 32#64) none ∗
      ptsToUninit (ab 0 + 48#64) 16 ∗
      slot128 (ab 0 + 64#64) none := by
  change (⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 80 ∗ emp) ⊢ _
  have h80 : ptsToUninit (ab 0) 80 =
      (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗
       ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
       ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 16) := by
    have h1 := ptsToUninit_split (ab 0) 12 68 (by decide)
    have h2 := ptsToUninit_split_at (ab 0) 12 4 64 (by decide)
    have h3 := ptsToUninit_split_at (ab 0) 16 16 48 (by decide)
    have h4 := ptsToUninit_split_at (ab 0) 32 16 32 (by decide)
    have h5 := ptsToUninit_split_at (ab 0) 48 16 16 (by decide)
    change ptsToUninit (ab 0) (12 + 68) = _
    rw [h1]
    change (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 12) (4 + 64)) = _
    rw [h2]
    change (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 16) (16 + 48)) = _
    rw [h3]
    change (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗
            ptsToUninit (ab 0 + 16#64) 16 ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 32) (16 + 32)) = _
    rw [h4]
    change (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗
            ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 48) (16 + 16)) = _
    rw [h5]
  rw [h80]
  dsimp only [slot128]
  sep_perm

private theorem hfV4Spec_post_trunc32_eq
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (bits64 emin64 sign64 pok64 : BitVec 64) {dq : Dfrac} :
    (hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
      [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64] =
    (hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
      [.int .w64 fPtr, .int .w64 bits64,
       .int .w64 ((emin64.truncate 32).zeroExtend 64),
       .int .w64 ((sign64.truncate 32).zeroExtend 64),
       .int .w64 ((pok64.truncate 32).zeroExtend 64)] := by
  funext rets
  have h1 : ((emin64.truncate 32).zeroExtend 64).truncate 32 = emin64.truncate 32 := by bv_omega
  have h2 : ((sign64.truncate 32).zeroExtend 64).truncate 32 = sign64.truncate 32 := by bv_omega
  have h3 : ((pok64.truncate 32).zeroExtend 64).truncate 32 = pok64.truncate 32 := by bv_omega
  cases rets with
  | nil => rfl
  | cons r rs =>
    cases rs with
    | nil =>
      cases r <;> dsimp only [hfV4Spec]
      all_goals try rfl
      rw [h1, h2, h3]
    | cons r2 rs2 =>
      cases r <;> dsimp only [hfV4Spec]
      all_goals rfl

private theorem decfloatSkipFracZeros_ne_zero (c : BitVec 8) (rp : BitVec 64) (gd : Bool)
    (rest : List (BitVec 8)) (hNe : c ≠ 0x30#8) :
    decfloatSkipFracZeros c rp gd rest = (c, 0, rp, gd) := by
  cases rest with
  | nil => rfl
  | cons b bs => simp [decfloatSkipFracZeros, hNe]

private theorem decfloatSkipZeros_ne_zero (c : BitVec 8) (gd : Bool)
    (rest : List (BitVec 8)) (hNe : c ≠ 0x30#8) :
    decfloatSkipZeros c gd rest = (c, 0, gd) := by
  cases rest with
  | nil => rfl
  | cons b bs => simp [decfloatSkipZeros, hNe]

private theorem bs_end_eq_zero {bs : List (BitVec 8)} {i : Nat}
    (hLast : bs.getLast? = some 0#8) (hi : i < bs.length) (hEq : i + 1 = bs.length) :
    bs[i] = 0#8 := by
  have hget : bs.getLast? = some bs[i] := by
    rw [List.getLast?_eq_getElem?]; simp [show i = bs.length - 1 by omega]
  rw [hLast] at hget; exact (Option.some.inj hget).symm

private theorem hexfloatPure_eq_afterDigits (bs : List (BitVec 8)) (pos : Nat)
    (bits emin sign pok : BitVec 32) (hPosLt : pos < bs.length) :
    let b0 := bs[pos]
    let rest0 := bs.drop (pos + 1)
    let (c1, n1, gd1) := decfloatSkipZeros b0 false rest0
    let bs1 := rest0.drop n1
    let (c2, n2, rp0, gd2, gr2) :=
      if c1 = 0x2e#8 then
        match bs1 with
        | [] => (c1, 0, 0#64, gd1, true)
        | b :: rest =>
          let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
          (c', m + 1, rp', gd', true)
      else
        (c1, 0, 0#64, gd1, false)
    let st0 : HexParseState :=
      { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
        gotrad := gr2, gotdig := gd2, gottail := false, c := c2, consumed := 3 + n1 + n2 }
    hexfloatPure muslF128Ops (bs.drop pos) bits emin sign pok =
    hexAfterDigitsRes (bs.drop pos) bits emin sign pok
      (hexfloatDigits muslF128Ops st0 (bs1.drop n2)) := by
  dsimp only
  conv => lhs; rw [List.drop_eq_getElem_cons hPosLt, hexfloatPure]
  conv => rhs; rw [List.drop_eq_getElem_cons hPosLt]
  unfold hexAfterDigitsRes
  rfl

private theorem wp_B16
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (oldErrno : BitVec 32)
    (bits64 emin64 sign64 pok64 : BitVec 64)
    (hPos : 2 ≤ pos) (hValid : ShStringValid bufPtr bs pos)
    (hArgs : HexfloatArgsValid (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32)) :
    ∀ (rem curPos : Nat) (rp : BitVec 64),
      bs.length - curPos = rem →
      pos + 1 ≤ curPos →
      (hCurLt : curPos < bs.length) →
      (let (c2, n2, rp0, gd2) := decfloatSkipFracZeros bs[curPos] (rp - 1#64) true (bs.drop (curPos + 1))
       let st0 : HexParseState :=
         { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
           gotrad := true, gotdig := gd2, gottail := false, c := c2,
           consumed := curPos + 1 + n2 + 2 - pos }
       hexfloatPure muslF128Ops (bs.drop pos)
         (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32) =
       hexAfterDigitsRes (bs.drop pos)
         (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32)
         (hexfloatDigits muslF128Ops st0 (bs.drop (curPos + 1 + n2)))) →
      (hexRodata pl ∗
       hexStack ab (bits64.truncate 32) f128Zero none f128One none ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
        (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
          ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
            [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpBlk 16
          [.int .w64 sign64, .int .w64 emin64, .int .w64 fPtr, .int .w64 pok64,
           .int .w64 (ab 0 + 80#64), .int .w64 rp] := by
  intro rem
  induction rem with
  | zero => intro curPos _ hRem _ hCurLt; omega
  | succ rem ih =>
    intro curPos rp hRem hCurGe hCurLt hRes
    unfold shFileMem
    prog_steps_block
    have hRposNe : bufPtr + BitVec.ofNat 64 curPos ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    prog_branch
    · rename_i hEq0
      have hBZero : bs[curPos] = 0x30#8 := by
        have h32 : bs[curPos].zeroExtend 32 = 0x30#32 := by simpa using hEq0
        bv_omega
      have hNextLt : curPos + 1 < bs.length :=
        next_lt_of_ne_zero hValid.1 hCurLt (by rw [hBZero]; decide)
      have hStep :
          decfloatSkipFracZeros bs[curPos] (rp - 1#64) true (bs.drop (curPos + 1)) =
          let (c', m, rp', gd') :=
            decfloatSkipFracZeros bs[curPos + 1] ((rp - 1#64) - 1#64) true (bs.drop (curPos + 1 + 1))
          (c', m + 1, rp', gd') := by
        rw [List.drop_eq_getElem_cons hNextLt, hBZero, decfloatSkipFracZeros]
        simp only [↓reduceIte]
      have hRes' := hRes
      dsimp only at hRes'
      rw [hStep] at hRes'
      rcases hDec : decfloatSkipFracZeros bs[curPos + 1] ((rp - 1#64) - 1#64) true (bs.drop (curPos + 1 + 1)) with
        ⟨c', m, rp', gd'⟩
      rw [hDec] at hRes'
      dsimp only at hRes'
      rw [show curPos + 1 + (m + 1) = curPos + 1 + 1 + m by omega] at hRes'
      have hResNext :
          let (c2, n2, rp0, gd2) :=
            decfloatSkipFracZeros bs[curPos + 1] ((rp - 1#64) - 1#64) true (bs.drop (curPos + 1 + 1))
          let st0 : HexParseState :=
            { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
              gotrad := true, gotdig := gd2, gottail := false, c := c2,
              consumed := curPos + 1 + 1 + n2 + 2 - pos }
          hexfloatPure muslF128Ops (bs.drop pos)
            (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32) =
          hexAfterDigitsRes (bs.drop pos)
            (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32)
            (hexfloatDigits muslF128Ops st0 (bs.drop (curPos + 1 + 1 + n2))) := by
        rw [hDec]; exact hRes'
      refine Entails.trans (by unfold shFileMem; sep_perm)
        (ih (curPos + 1) (rp - 1#64) (by omega) (by omega) hNextLt hResNext)
    · rename_i hNe0
      have hBNeZero : bs[curPos] ≠ 0x30#8 := by
        intro h; apply hNe0; rw [h]; decide
      have hRes' := hRes
      dsimp only at hRes'
      rw [decfloatSkipFracZeros_ne_zero _ _ _ _ hBNeZero] at hRes'
      dsimp only at hRes'
      simp only [Nat.add_zero] at hRes'
      prog_steps_block
      prog_steps_block
      refine Entails.trans (by unfold shFileMem; sep_perm)
        (wp_B21 onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
          bits64 emin64 sign64 pok64 bs[curPos] true true (rp - 1#64) (curPos + 1)
          hPos hValid hArgs (by omega) (by omega)
          (bs_end_eq_zero hValid.1 hCurLt) (by omega) hRes')

private theorem wp_B13
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (oldErrno : BitVec 32)
    (bits64 emin64 sign64 pok64 : BitVec 64)
    (curPos : Nat) (gd1 : Bool)
    (hPos : 2 ≤ pos) (hValid : ShStringValid bufPtr bs pos)
    (hArgs : HexfloatArgsValid (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32))
    (hCurGe : pos + 1 ≤ curPos) (hCurLt : curPos < bs.length)
    (hRes :
      let (c2, m, rp0, gd2) := decfloatSkipFracZeros bs[curPos] 0#64 gd1 (bs.drop (curPos + 1))
      let st0 : HexParseState :=
        { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
          gotrad := true, gotdig := gd2, gottail := false, c := c2,
          consumed := curPos + 1 + m + 2 - pos }
      hexfloatPure muslF128Ops (bs.drop pos)
        (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32) =
      hexAfterDigitsRes (bs.drop pos)
        (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32)
        (hexfloatDigits muslF128Ops st0 (bs.drop (curPos + 1 + m)))) :
    (hexRodata pl ∗
     hexStack ab (bits64.truncate 32) f128Zero none f128One none ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
        ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
          [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpBlk 13
        [.int .w64 sign64, .int .w64 emin64, .int .w64 fPtr, .int .w64 pok64,
         .int .w64 (ab 0 + 80#64), .int .w64 (bufPtr + BitVec.ofNat 64 curPos),
         .int .w64 (if gd1 then 1#64 else 0#64)] := by
  unfold shFileMem
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
  prog_branch
  · rename_i hNe0
    have hBNeZero : bs[curPos] ≠ 0x30#8 := by
      intro h; rw [h] at hNe0; exact absurd hNe0 (by decide)
    have hRes' := hRes
    dsimp only at hRes'
    rw [decfloatSkipFracZeros_ne_zero _ _ _ _ hBNeZero] at hRes'
    dsimp only at hRes'
    simp only [Nat.add_zero] at hRes'
    prog_steps_block
    refine Entails.trans (by unfold shFileMem; sep_perm)
      (wp_B21 onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
        bits64 emin64 sign64 pok64 bs[curPos] true gd1 0#64 (curPos + 1)
        hPos hValid hArgs (by omega) (by omega)
        (bs_end_eq_zero hValid.1 hCurLt) (by omega) hRes')
  · rename_i hNotNe0
    have hBZero : bs[curPos] = 0x30#8 := by
      have h32 : bs[curPos].zeroExtend 32 = 0x30#32 := by
        simpa [bne_iff_ne] using hNotNe0
      bv_omega
    have hNextLt : curPos + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hCurLt (by rw [hBZero]; decide)
    have hStep :
        decfloatSkipFracZeros bs[curPos] 0#64 gd1 (bs.drop (curPos + 1)) =
        let (c', m, rp', gd') :=
          decfloatSkipFracZeros bs[curPos + 1] (0#64 - 1#64) true (bs.drop (curPos + 1 + 1))
        (c', m + 1, rp', gd') := by
      rw [List.drop_eq_getElem_cons hNextLt, hBZero, decfloatSkipFracZeros]
      simp only [↓reduceIte]
    have hRes' := hRes
    dsimp only at hRes'
    rw [hStep] at hRes'
    rcases hDec : decfloatSkipFracZeros bs[curPos + 1] (0#64 - 1#64) true (bs.drop (curPos + 1 + 1)) with
      ⟨c', m, rp', gd'⟩
    rw [hDec] at hRes'
    dsimp only at hRes'
    rw [show curPos + 1 + (m + 1) = curPos + 1 + 1 + m by omega] at hRes'
    have hResNext :
        let (c2, n2, rp0, gd2) :=
          decfloatSkipFracZeros bs[curPos + 1] (0#64 - 1#64) true (bs.drop (curPos + 1 + 1))
        let st0 : HexParseState :=
          { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
            gotrad := true, gotdig := gd2, gottail := false, c := c2,
            consumed := curPos + 1 + 1 + n2 + 2 - pos }
        hexfloatPure muslF128Ops (bs.drop pos)
          (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32) =
        hexAfterDigitsRes (bs.drop pos)
          (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32)
          (hexfloatDigits muslF128Ops st0 (bs.drop (curPos + 1 + 1 + n2))) := by
      rw [hDec]; exact hRes'
    prog_steps_block
    refine Entails.trans (by unfold shFileMem; sep_perm)
      (wp_B16 onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
        bits64 emin64 sign64 pok64 hPos hValid hArgs
        (bs.length - (curPos + 1)) (curPos + 1) 0#64 rfl (by omega) hNextLt hResNext)

private theorem wp_B5
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    {dq : Dfrac} (ab : AllocaId → BitVec 64) (oldErrno : BitVec 32)
    (bits64 emin64 sign64 pok64 : BitVec 64)
    (hPos : 2 ≤ pos) (hValid : ShStringValid bufPtr bs pos)
    (hArgs : HexfloatArgsValid (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32)) :
    ∀ (rem curPos : Nat),
      bs.length - curPos = rem →
      pos + 1 ≤ curPos →
      (hCurLt : curPos < bs.length) →
      (let (c1, n1, gd1) := decfloatSkipZeros bs[curPos] true (bs.drop (curPos + 1))
       let bs1 := bs.drop (curPos + 1 + n1)
       let (c2, n2, rp0, gd2, gr2) :=
         if c1 = 0x2e#8 then
           match bs1 with
           | [] => (c1, 0, 0#64, gd1, true)
           | b :: rest =>
             let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
             (c', m + 1, rp', gd', true)
         else
           (c1, 0, 0#64, gd1, false)
       let st0 : HexParseState :=
         { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
           gotrad := gr2, gotdig := gd2, gottail := false, c := c2,
           consumed := curPos + 1 + n1 + n2 + 2 - pos }
       hexfloatPure muslF128Ops (bs.drop pos)
         (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32) =
       hexAfterDigitsRes (bs.drop pos)
         (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32)
         (hexfloatDigits muslF128Ops st0 (bs.drop (curPos + 1 + n1 + n2)))) →
      (hexRodata pl ∗
       hexStack ab (bits64.truncate 32) f128Zero none f128One none ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 curPos) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
        (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
          ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
            [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpBlk 5
          [.int .w64 sign64, .int .w64 emin64, .int .w64 fPtr, .int .w64 pok64,
           .int .w64 (ab 0 + 80#64)] := by
  intro rem
  induction rem with
  | zero => intro curPos hRem _ hCurLt; omega
  | succ rem ih =>
    intro curPos hRem hCurGe hCurLt hRes
    unfold shFileMem
    prog_steps_block
    have hRposNe : bufPtr + BitVec.ofNat 64 curPos ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    by_cases hEq0 : (bs[curPos].zeroExtend 32 == 0x30#32) = true
    · rw [ite_eq_left hEq0]
      have hBZero : bs[curPos] = 0x30#8 := by
        have h32 : bs[curPos].zeroExtend 32 = 0x30#32 := by simpa using hEq0
        bv_omega
      have hNextLt : curPos + 1 < bs.length :=
        next_lt_of_ne_zero hValid.1 hCurLt (by rw [hBZero]; decide)
      have hStep :
          decfloatSkipZeros bs[curPos] true (bs.drop (curPos + 1)) =
          let (c', m, gd') := decfloatSkipZeros bs[curPos + 1] true (bs.drop (curPos + 1 + 1))
          (c', m + 1, gd') := by
        rw [List.drop_eq_getElem_cons hNextLt, hBZero, decfloatSkipZeros]
        simp only [↓reduceIte]
      have hRes' := hRes
      dsimp only at hRes'
      rw [hStep] at hRes'
      rcases hDec : decfloatSkipZeros bs[curPos + 1] true (bs.drop (curPos + 1 + 1)) with ⟨c1, n1, gd1⟩
      rw [hDec] at hRes'
      dsimp only at hRes'
      rw [show curPos + 1 + (n1 + 1) = curPos + 1 + 1 + n1 by omega] at hRes'
      have hResNext :
          let (c1, n1, gd1) := decfloatSkipZeros bs[curPos + 1] true (bs.drop (curPos + 1 + 1))
          let bs1 := bs.drop (curPos + 1 + 1 + n1)
          let (c2, n2, rp0, gd2, gr2) :=
            if c1 = 0x2e#8 then
              match bs1 with
              | [] => (c1, 0, 0#64, gd1, true)
              | b :: rest =>
                let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
                (c', m + 1, rp', gd', true)
            else
              (c1, 0, 0#64, gd1, false)
          let st0 : HexParseState :=
            { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
              gotrad := gr2, gotdig := gd2, gottail := false, c := c2,
              consumed := curPos + 1 + 1 + n1 + n2 + 2 - pos }
          hexfloatPure muslF128Ops (bs.drop pos)
            (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32) =
          hexAfterDigitsRes (bs.drop pos)
            (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32)
            (hexfloatDigits muslF128Ops st0 (bs.drop (curPos + 1 + 1 + n1 + n2))) := by
        rw [hDec]; exact hRes'
      refine Entails.trans (by unfold shFileMem; sep_perm)
        (ih (curPos + 1) (by omega) (by omega) hNextLt hResNext)
    · rw [ite_eq_right hEq0]
      have hBNeZero : bs[curPos] ≠ 0x30#8 := by
        intro h; apply hEq0; rw [h]; decide
      have hRes' := hRes
      dsimp only at hRes'
      rw [decfloatSkipZeros_ne_zero _ _ _ hBNeZero] at hRes'
      dsimp only at hRes'
      simp only [Nat.add_zero] at hRes'
      prog_steps_block
      rw [trunc32_zext64_bv8]
      by_cases hNeDot : (bs[curPos].zeroExtend 32 != 0x2e#32) = true
      · rw [ite_eq_left hNeDot]
        have hBNeDot : bs[curPos] ≠ 0x2e#8 := by
          intro h; rw [h] at hNeDot; exact absurd hNeDot (by decide)
        simp only [hBNeDot, ↓reduceIte, Nat.add_zero] at hRes'
        prog_steps_block
        prog_steps_block
        refine Entails.trans (by unfold shFileMem; sep_perm)
          (wp_B21 onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
            bits64 emin64 sign64 pok64 bs[curPos] false true 0#64 (curPos + 1)
            hPos hValid hArgs (by omega) (by omega)
            (bs_end_eq_zero hValid.1 hCurLt) (by omega) hRes')
      · rw [ite_eq_right hNeDot]
        have hBEqDot : bs[curPos] = 0x2e#8 := by
          have h32 : bs[curPos].zeroExtend 32 = 0x2e#32 := by
            simpa [bne_iff_ne] using hNeDot
          bv_omega
        have hNextLt : curPos + 1 < bs.length :=
          next_lt_of_ne_zero hValid.1 hCurLt (by rw [hBEqDot]; decide)
        simp only [hBEqDot, ↓reduceIte] at hRes'
        rw [List.drop_eq_getElem_cons hNextLt] at hRes'
        dsimp only at hRes'
        rcases hDec : decfloatSkipFracZeros bs[curPos + 1] 0#64 true (bs.drop (curPos + 1 + 1)) with
          ⟨c', m, rp', gd'⟩
        rw [hDec] at hRes'
        dsimp only at hRes'
        rw [show curPos + 1 + (m + 1) = curPos + 1 + 1 + m by omega] at hRes'
        have hResNext :
            let (c2, m, rp0, gd2) :=
              decfloatSkipFracZeros bs[curPos + 1] 0#64 true (bs.drop (curPos + 1 + 1))
            let st0 : HexParseState :=
              { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
                gotrad := true, gotdig := gd2, gottail := false, c := c2,
                consumed := curPos + 1 + 1 + m + 2 - pos }
            hexfloatPure muslF128Ops (bs.drop pos)
              (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32) =
            hexAfterDigitsRes (bs.drop pos)
              (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32)
              (hexfloatDigits muslF128Ops st0 (bs.drop (curPos + 1 + 1 + m))) := by
          rw [hDec]; exact hRes'
        prog_steps_block
        have hRposNe2 : bufPtr + BitVec.ofNat 64 (curPos + 1) ≠ 0xffffffffffffffff#64 :=
          hValid.addr_ne_neg1 (by omega)
        prog_branch_true
        refine Entails.trans (by unfold shFileMem; sep_perm)
          (wp_B13 onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
            bits64 emin64 sign64 pok64 (curPos + 1) true hPos hValid hArgs
            (by omega) hNextLt hResNext)

private theorem wp_hexfloat
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (bits64 emin64 sign64 pok64 : BitVec 64)
    (ab : AllocaId → BitVec 64) {dq : Dfrac}
    (hPos : 2 ≤ pos) (hValid : ShStringValid bufPtr bs pos)
    (hArgs : HexfloatArgsValid (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32)) :
    (hexRodata pl ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs ∗
     allocaRes hexfloat_l2.allocas ab) ⊢
      (HexCtx onExit pl fPtr bufPtr tp bs shcnt dq ab
        ((hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
          [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64])).wpFn
        [.int .w64 fPtr, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64, .int .w64 pok64] := by
  rw [hfV4Spec_post_trunc32_eq]
  let emin64' : BitVec 64 := (emin64.truncate 32).zeroExtend 64
  let sign64' : BitVec 64 := (sign64.truncate 32).zeroExtend 64
  let pok64' : BitVec 64 := (pok64.truncate 32).zeroExtend 64
  have hTrE : emin64'.truncate 32 = emin64.truncate 32 := by dsimp only [emin64']; bv_omega
  have hTrS : sign64'.truncate 32 = sign64.truncate 32 := by dsimp only [sign64']; bv_omega
  have hTrP : pok64'.truncate 32 = pok64.truncate 32 := by dsimp only [pok64']; bv_omega
  have hArgs' : HexfloatArgsValid (bits64.truncate 32) (emin64'.truncate 32) (sign64'.truncate 32) := by
    rw [hTrE, hTrS]; exact hArgs
  have hPosLt : pos < bs.length := hValid.2.1
  have hBaseRes := hexfloatPure_eq_afterDigits bs pos
    (bits64.truncate 32) (emin64'.truncate 32) (sign64'.truncate 32) (pok64'.truncate 32) hPosLt
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (allocaRes_hexfloat_split ab)))))) ?_
  dsimp only [HexBlockCtx.wpFn, wpFnTerm]
  unfold shFileMem
  prog_steps_block
  hex_call_emp (ext_floatsitf pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun rZero => pure_sepConj_elim_left fun hrZero => ?_
  have hrZero' : rZero = f128Zero := by
    simpa [show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl, f128OfInt32_zero] using hrZero
  subst hrZero'
  prog_steps_block
  hex_call_emp (ext_floatsitf pl fPtr bufPtr tp bs shcnt ab)
  refine elim_rets_v128 fun rOne => pure_sepConj_elim_left fun hrOne => ?_
  have hrOne' : rOne = f128One := by
    simpa [show (1#64 : BitVec 64).truncate 32 = 1#32 from rfl, f128OfInt32_one] using hrOne
  subst hrOne'
  prog_steps_block
  rw [ptsTo_encodeLE_w32_eq]
  have hRposNe0 : bufPtr + BitVec.ofNat 64 pos ≠ 0xffffffffffffffff#64 :=
    hValid.addr_ne_neg1 (by omega)
  prog_branch_false
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
  by_cases hEqDot : (bs[pos].zeroExtend 32 == 0x2e#32) = true
  · rw [ite_eq_left hEqDot]
    have hB0Dot : bs[pos] = 0x2e#8 := by
      have h32 : bs[pos].zeroExtend 32 = 0x2e#32 := by simpa using hEqDot
      bv_omega
    have hNextLt : pos + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hPosLt (by rw [hB0Dot]; decide)
    have hRes' := hBaseRes
    dsimp only at hRes'
    rw [decfloatSkipZeros_ne_zero _ _ _ (by rw [hB0Dot]; decide)] at hRes'
    dsimp only at hRes'
    simp only [hB0Dot, ↓reduceIte, List.drop_zero, Nat.add_zero] at hRes'
    rw [List.drop_eq_getElem_cons hNextLt] at hRes'
    dsimp only at hRes'
    rcases hDec : decfloatSkipFracZeros bs[pos + 1] 0#64 false (bs.drop (pos + 1 + 1)) with
      ⟨c2, m, rp0, gd2⟩
    rw [hDec] at hRes'
    dsimp only at hRes'
    rw [List.drop_succ_cons, List.drop_drop,
        show 3 + (m + 1) = pos + 1 + 1 + m + 2 - pos by omega] at hRes'
    have hResNext :
        let (c2, m, rp0, gd2) :=
          decfloatSkipFracZeros bs[pos + 1] 0#64 false (bs.drop (pos + 1 + 1))
        let st0 : HexParseState :=
          { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
            gotrad := true, gotdig := gd2, gottail := false, c := c2,
            consumed := pos + 1 + 1 + m + 2 - pos }
        hexfloatPure muslF128Ops (bs.drop pos)
          (bits64.truncate 32) (emin64'.truncate 32) (sign64'.truncate 32) (pok64'.truncate 32) =
        hexAfterDigitsRes (bs.drop pos)
          (bits64.truncate 32) (emin64'.truncate 32) (sign64'.truncate 32) (pok64'.truncate 32)
          (hexfloatDigits muslF128Ops st0 (bs.drop (pos + 1 + 1 + m))) := by
      rw [hDec]; exact hRes'
    prog_steps_block
    have hRposNe1 : bufPtr + BitVec.ofNat 64 (pos + 1) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    refine Entails.trans ?_
      (wp_B13 onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
        bits64 emin64' sign64' pok64' (pos + 1) false hPos hValid hArgs'
        (by omega) hNextLt hResNext)
    unfold shFileMem hexStack
    dsimp only [Val.encodeLE]
    sep_perm
  · rw [ite_eq_right hEqDot]
    have hB0NeDot : bs[pos] ≠ 0x2e#8 := by
      intro h; apply hEqDot; rw [h]; decide
    prog_steps_block
    rw [trunc32_zext64_bv8]
    by_cases hEqZero : (bs[pos].zeroExtend 32 == 0x30#32) = true
    · rw [ite_eq_left hEqZero]
      have hB0Zero : bs[pos] = 0x30#8 := by
        have h32 : bs[pos].zeroExtend 32 = 0x30#32 := by simpa using hEqZero
        bv_omega
      have hNextLt : pos + 1 < bs.length :=
        next_lt_of_ne_zero hValid.1 hPosLt (by rw [hB0Zero]; decide)
      have hStep :
          decfloatSkipZeros bs[pos] false (bs.drop (pos + 1)) =
          let (c', m, gd') := decfloatSkipZeros bs[pos + 1] true (bs.drop (pos + 1 + 1))
          (c', m + 1, gd') := by
        rw [List.drop_eq_getElem_cons hNextLt, hB0Zero, decfloatSkipZeros]
        simp only [↓reduceIte]
      have hRes' := hBaseRes
      dsimp only at hRes'
      rw [hStep] at hRes'
      rcases hDec : decfloatSkipZeros bs[pos + 1] true (bs.drop (pos + 1 + 1)) with ⟨c1, n1, gd1⟩
      rw [hDec] at hRes'
      dsimp only at hRes'
      rw [List.drop_drop, show pos + 1 + (n1 + 1) = pos + 1 + 1 + n1 by omega] at hRes'
      have hResNext :
          let (c1, n1, gd1) := decfloatSkipZeros bs[pos + 1] true (bs.drop (pos + 1 + 1))
          let bs1 := bs.drop (pos + 1 + 1 + n1)
          let (c2, n2, rp0, gd2, gr2) :=
            if c1 = 0x2e#8 then
              match bs1 with
              | [] => (c1, 0, 0#64, gd1, true)
              | b :: rest =>
                let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
                (c', m + 1, rp', gd', true)
            else
              (c1, 0, 0#64, gd1, false)
          let st0 : HexParseState :=
            { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
              gotrad := gr2, gotdig := gd2, gottail := false, c := c2,
              consumed := pos + 1 + 1 + n1 + n2 + 2 - pos }
          hexfloatPure muslF128Ops (bs.drop pos)
            (bits64.truncate 32) (emin64'.truncate 32) (sign64'.truncate 32) (pok64'.truncate 32) =
          hexAfterDigitsRes (bs.drop pos)
            (bits64.truncate 32) (emin64'.truncate 32) (sign64'.truncate 32) (pok64'.truncate 32)
            (hexfloatDigits muslF128Ops st0 (bs.drop (pos + 1 + 1 + n1 + n2))) := by
        rw [hDec]
        dsimp only
        rw [List.drop_drop] at hRes'
        have hEq3 : ∀ n2 : Nat, 3 + (n1 + 1) + n2 = pos + 1 + 1 + n1 + n2 + 2 - pos := by omega
        rw [hEq3] at hRes'
        exact hRes'
      refine Entails.trans ?_
        (wp_B5 onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
          bits64 emin64' sign64' pok64' hPos hValid hArgs'
          (bs.length - (pos + 1)) (pos + 1) rfl (by omega) hNextLt hResNext)
      unfold shFileMem hexStack
      dsimp only [Val.encodeLE]
      sep_perm
    · rw [ite_eq_right hEqZero]
      have hB0NeZero : bs[pos] ≠ 0x30#8 := by
        intro h; apply hEqZero; rw [h]; decide
      have hRes' := hBaseRes
      dsimp only at hRes'
      rw [decfloatSkipZeros_ne_zero _ _ _ hB0NeZero] at hRes'
      dsimp only at hRes'
      simp only [hB0NeDot, ↓reduceIte, List.drop_zero, Nat.add_zero] at hRes'
      have hConsEq : 3 = pos + 1 + 2 - pos := by omega
      rw [hConsEq] at hRes'
      prog_steps_block
      refine Entails.trans ?_
        (wp_B21 onExit pl fPtr bufPtr tp bs pos shcnt ab oldErrno
          bits64 emin64' sign64' pok64' bs[pos] false false 0#64 (pos + 1)
          hPos hValid hArgs' (by omega) (by omega)
          (bs_end_eq_zero hValid.1 hPosLt) (by omega) hRes')
      unfold shFileMem hexStack
      dsimp only [Val.encodeLE]
      sep_perm

/-! ## 3. Canonical & Template-Parameterized `AbiCallOk` Exports -/

private theorem hexfloat_of_callees_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded hexfloatCanonAtom pl)
    (hRoZero : ctx ⊢ RODataAtomLoaded hexCst16ZeroCanonAtom pl)
    (hRoMin : ctx ⊢ RODataAtomLoaded hexCst16LdblMinCanonAtom pl)
    (hRoMax : ctx ⊢ RODataAtomLoaded hexCst16LdblMaxCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded hexfloatCanonAtom pl)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (scanexpStack scalbnlStack : Nat)
    (hFloatsitf : AbiCallOk onExit (pl.symAddr "__floatsitf") ctx (fsFloatsitfSpec 32))
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fsDivSpec 320))
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fsMulSpec 256))
    (hAdd : AbiCallOk onExit (pl.symAddr "__addtf3") ctx (fsAddSpec 160))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (fsExtenddftf2Spec 32))
    {dq : Dfrac}
    (hScanexp : ∀ p : Nat, AbiCallOk onExit (pl.atomAddr scanexpCanonId) ctx
      (scanexpSpec fPtr bufPtr bs p shcnt scanexpStack dq))
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx (fsErrnoLocationSpec tp 0))
    (hShlim : ∀ rpos' : BitVec 64, AbiCallOk onExit (pl.symAddr "__shlim") ctx
      (shlimSpec fPtr rpos' 0xffffffffffffffff#64 bufPtr))
    (hGetf2 : AbiCallOk onExit (pl.symAddr "__getf2") ctx (fsCmpGeSpec 48))
    (hSub : AbiCallOk onExit (pl.symAddr "__subtf3") ctx (fsSubSpec 144))
    (hScalbn : AbiCallOk onExit (pl.symAddr "scalbn") ctx (fsScalbnSpec 0))
    (hCopysignl : AbiCallOk onExit (pl.symAddr "copysignl") ctx (fsCopysignlSpec 48))
    (hNetf2 : AbiCallOk onExit (pl.symAddr "__netf2") ctx (fsCmpLeSpec 48))
    (hFloatunsitf : AbiCallOk onExit (pl.symAddr "__floatunsitf") ctx (fsFloatunsitfSpec 32))
    (hScalbnl : AbiCallOk onExit (pl.symAddr "scalbnl") ctx (fsScalbnlSpec scalbnlStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr hexfloatCanonAtom.id)
      (V4CallSpec.toCallSpec
        { argLocs := [.x 0, .x 1, .x 2, .x 3, .x 4], retLocs := [.v 0],
          stackNeed := hexfloatStackNeed scanexpStack scalbnlStack, flavor := .sysv }
        (hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq)) := by
  have hNonTail := hexfloat_ext_nonTail_sound (onExit := onExit) (pl := pl) (ctx := ctx)
    (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (bs := bs) (shcnt := shcnt)
    (scanexpStack := scanexpStack) (scalbnlStack := scalbnlStack)
    hFloatsitf hDiv hMul hAdd hExt hScanexp hErrno hShlim hGetf2 hSub hScalbn hCopysignl
    hNetf2 hFloatunsitf
  have hLowerL1 :
      Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit (pl.atomAddr hexfloatCanonAtom.id) ctx
        (fun ab => hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab)
        hexfloat_cc (hexfloatStackNeed scanexpStack scalbnlStack) .sysv
        (FrameChunksAbLayout hexfloat_hints.frameSize hexfloat_hints.chunks) hexfloat_l1 := by
    refine arm64AtomBridge_l1_tpidrWithTailAlloca onExit hexfloatCanonAtom pl ctx
      hexfloat_ccTable hexfloat_cc (· == 18) hexfloat_hints hexfloat_l1
      (fun ab => hexfloatExt pl fPtr bufPtr tp bs shcnt dq ab)
      (Nat.max 320 (Nat.max scanexpStack scalbnlStack))
      (fun d => hexfloatStackOf scanexpStack scalbnlStack d.sym)
      (tailAllocStack := fun d => hexfloatStackOf scanexpStack scalbnlStack d.sym)
      rfl (fun _ hl => by simpa [hexfloat_cc, aapcs64CallConv] using hl)
      hCode hVen hexfloat_atom_ok (by decide) rfl
      (fun d hd => by
        simp only [hexfloat_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by decide) (by decide)
      (hStackLe := fun d hd hNot => by
        simp only [hexfloat_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hexfloatStackOf, Nat.max_def] at hNot ⊢ <;> (try split <;> try split) <;> omega)
      (hTailAllocStackLe := fun d hd hTail => by
        simp only [hexfloat_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hexfloatStackOf, Nat.max_def] at hTail ⊢ <;> (try split <;> try split) <;> omega)
      (hCalls := fun ab desc calleeCc sig spec _ hd hNot hCc hSig hCall => by
        have hCallNT : (hexfloatExtNonTail pl fPtr bufPtr tp bs shcnt dq).calls desc.sym desc.ccId spec := by
          rcases hCall with ⟨hS, _, _⟩ | hNT
          · rw [hS] at hNot; simp at hNot
          · exact hNT
        have hTarget : pl.isUndefWeakTarget desc.target = false ∧
            pl.resolveTarget desc.target desc.addend = hexfloatSymAddr pl desc.sym ∧
            desc.flavor = .sysv := by
          simp only [hexfloat_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (try simp at hNot) <;>
            exact ⟨rfl, by simp [LinkPlacement.resolveTarget, hexfloatSymAddr], rfl⟩
        refine ⟨hTarget.1, ?_⟩
        rw [hTarget.2.1]
        rw [hTarget.2.2] at hSig
        exact hNonTail desc.sym desc.ccId calleeCc sig spec hCallNT hCc hSig)
      (hTailAllocCalls := fun ab desc calleeCc sig spec _ hd hTail hCc hSig hCall => by
        simp only [hexfloat_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try simp at hTail)
        refine ⟨rfl, hfScalbnlV4Spec, ?_, ?_, ?_⟩
        · rcases hCall with ⟨_, _, rfl⟩ | hRest
          · intro args
            dsimp only [V4CallSpec.withTailAlloca]
            have hA : hexfloat_l2.allocas = hexfloat_l1.allocas := rfl
            rw [hA]
            exact bupd_frame_r _ _
          · exfalso
            simp [ProofLib.Arm64.V4.Arm64EnvCtx.withCall,
              ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam, ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hRest
        · rcases hCall with ⟨_, _, rfl⟩ | hRest
          · intro args rets; exact Entails.refl _
          · exfalso
            simp [ProofLib.Arm64.V4.Arm64EnvCtx.withCall,
              ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam, ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hRest
        · have hResEq : pl.resolveTarget (TargetRef.sym "scalbnl" false) 0 = pl.symAddr "scalbnl" := by
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [hResEq]
          have hSigEq : sig = ({ argLocs := [.x 0, .v 0], retLocs := [.v 0], stackNeed := scalbnlStack, flavor := .sysv } : CallSig) := by
            simp only [hexfloat_ccTable] at hCc
            cases hCc
            change some ({ argLocs := [.x 0, .v 0], retLocs := [.v 0], stackNeed := scalbnlStack, flavor := .sysv } : CallSig) = some sig at hSig
            cases hSig; rfl
          rw [hSigEq]
          exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 1 1 false)
            (stackNeed := scalbnlStack) (v4Spec := hfScalbnlV4Spec)
            rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hScalbnl)
      (hDataRefs := fun ab desc _ hd => by
        simp only [hexfloat_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;>
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hexfloatSymAddr, hexfloatExt,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam,
            ProofLib.Arm64.V4.Arm64EnvCtx.empty])
  refine fnSpecAt_of_l1_tpidrWithTailAlloca_l2Wp_withTpidr
    (l2Hints := ProofLib.V4.L2.L2Hints.default) (cfg := { tlsBase := tp }) (tp := tp)
    (spec := hfV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq)
    rfl ?_ hLowerL1 (by decide) ?_
    (hRo := fun _ _ h => by cases h)
    (hRaw := ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)
  · intro args
    dsimp only [hfV4Spec]
    split
    · have hDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp := by
        rw [← pers_dup (tpidrOwn .discarded tp)]; exact Entails.refl _
      exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hDup (Entails.refl _)))
        (by sep_perm)
    · exact Entails.trans (by sep_perm : ⌜False⌝ ⊢ ⌜False⌝ ∗ emp) (pure_sepConj_elim_left False.elim)
  · intro args ab _
    dsimp only [hfV4Spec]
    split
    · rename_i v0 v1 v2 v3 v4
      refine Entails.trans (by sep_perm : _ ⊢ ⌜v0 = fPtr ∧ 2 ≤ pos ∧ ShStringValid bufPtr bs pos ∧
          HexfloatArgsValid (v1.truncate 32) (v2.truncate 32) (v3.truncate 32)⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hv0, hPos, hValid, hArgs⟩ => ?_
      subst v0
      have hCtxDup : ctx ⊢ ctx ∗ ctx := by
        rw [← pers_dup ctx]; exact Entails.refl _
      have hRo : ctx ⊢ hexRodata pl := by
        unfold hexRodata
        refine Entails.trans hCtxDup (Entails.trans (sepConj_mono (Entails.refl _) hCtxDup) ?_)
        exact sepConj_mono (Entails.trans hRoZero (roData_hexCst16Zero_ptsTo pl))
          (sepConj_mono (Entails.trans hRoMin (roData_hexCst16LdblMin_ptsTo pl))
            (Entails.trans hRoMax (roData_hexCst16LdblMax_ptsTo pl)))
      refine Entails.trans (sepConj_mono hRo (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          hexRodata pl ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
          shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
            bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
          ptsTo bufPtr dq bs ∗ allocaRes hexfloat_l2.allocas ab) ?_
      exact wp_hexfloat onExit pl fPtr bufPtr tp bs pos shcnt oldErrno v1 v2 v3 v4 ab
        hPos hValid hArgs
    · exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)

end Internal

public section

/-- Verified `hexfloat(FILE *f, int bits, int emin, int sign, int pok)` over caller-supplied
    `CodeAtom`, `scanexpId`, and `HexfloatRodataBundle`, parameterized over callee `AbiCallOk`
    contracts for `scanexp`, `__shlim`, `___errno_location`, and the `12` IEEE-754 `binary128` /
    math helpers. -/
theorem hexfloat_of_callees_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hexfloatAtom : CodeAtom) (scanexpId : AtomId) (rodata : HexfloatRodataBundle)
    (hcode : ctx ⊢ CodeAtomLoaded hexfloatAtom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt hexfloatAtom.id off = none)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (scanexpStack scalbnlStack : Nat)
    (hFloatsitf : AbiCallOk onExit (pl.symAddr "__floatsitf") ctx (fsFloatsitfSpec 32))
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fsDivSpec 320))
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fsMulSpec 256))
    (hAdd : AbiCallOk onExit (pl.symAddr "__addtf3") ctx (fsAddSpec 160))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (fsExtenddftf2Spec 32))
    {dq : Dfrac}
    (hScanexp : ∀ p : Nat, AbiCallOk onExit (pl.atomAddr scanexpId) ctx
      (scanexpSpec fPtr bufPtr bs p shcnt scanexpStack dq))
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx (fsErrnoLocationSpec tp 0))
    (hShlim : ∀ rpos' : BitVec 64, AbiCallOk onExit (pl.symAddr "__shlim") ctx
      (shlimSpec fPtr rpos' 0xffffffffffffffff#64 bufPtr))
    (hGetf2 : AbiCallOk onExit (pl.symAddr "__getf2") ctx (fsCmpGeSpec 48))
    (hSub : AbiCallOk onExit (pl.symAddr "__subtf3") ctx (fsSubSpec 144))
    (hScalbn : AbiCallOk onExit (pl.symAddr "scalbn") ctx (fsScalbnSpec 0))
    (hCopysignl : AbiCallOk onExit (pl.symAddr "copysignl") ctx (fsCopysignlSpec 48))
    (hNetf2 : AbiCallOk onExit (pl.symAddr "__netf2") ctx (fsCmpLeSpec 48))
    (hFloatunsitf : AbiCallOk onExit (pl.symAddr "__floatunsitf") ctx (fsFloatunsitfSpec 32))
    (hScalbnl : AbiCallOk onExit (pl.symAddr "scalbnl") ctx (fsScalbnlSpec scalbnlStack))
    (hMatch : matchesHexfloat hexfloatAtom scanexpId rodata = true := by decide) :
    AbiCallOk onExit (pl.atomAddr hexfloatAtom.id) ctx
      (hexfloatSpec fPtr bufPtr tp bs pos shcnt oldErrno
        (hexfloatStackNeed scanexpStack scalbnlStack) dq) .sysv := by
  unfold matchesHexfloat HexfloatRodataBundle.matches at hMatch
  simp only [Bool.and_eq_true] at hMatch
  rcases hMatch with ⟨hCodeMatch, ⟨hZeroMatch, hMinMatch⟩, hMaxMatch⟩
  let idMap := hexfloatIdMap hexfloatAtom.id scanexpId rodata
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded hexfloatCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hCodeMatch)
  have hRoZero' : ctx ⊢ RODataAtomLoaded hexCst16ZeroCanonAtom pl' := by
    have hProj : rodata.loaded pl ⊢ RODataAtomLoaded rodata.cst16Zero pl := by
      unfold HexfloatRodataBundle.loaded; sep_perm
    exact Entails.trans hrodata (Entails.trans hProj
      (roDataAtomLoaded_of_matchesRODataAtomTemplate hZeroMatch))
  have hRoMin' : ctx ⊢ RODataAtomLoaded hexCst16LdblMinCanonAtom pl' := by
    have hProj : rodata.loaded pl ⊢ RODataAtomLoaded rodata.cst16LdblMin pl := by
      unfold HexfloatRodataBundle.loaded; sep_perm
    exact Entails.trans hrodata (Entails.trans hProj
      (roDataAtomLoaded_of_matchesRODataAtomTemplate hMinMatch))
  have hRoMax' : ctx ⊢ RODataAtomLoaded hexCst16LdblMaxCanonAtom pl' := by
    have hProj : rodata.loaded pl ⊢ RODataAtomLoaded rodata.cst16LdblMax pl := by
      unfold HexfloatRodataBundle.loaded; sep_perm
    exact Entails.trans hrodata (Entails.trans hProj
      (roDataAtomLoaded_of_matchesRODataAtomTemplate hMaxMatch))
  have hIdCode : idMap hexfloatCanonAtom.id = hexfloatAtom.id := by
    change idMap hexfloatCanonId = hexfloatAtom.id
    simp [idMap, hexfloatIdMap]
  have hIdScanexp : idMap scanexpCanonId = scanexpId := by
    simp [idMap, hexfloatIdMap, scanexpCanonId, hexfloatCanonId]
  have hVen' : ctx ⊢ AtomVeneersLoaded hexfloatCanonAtom pl' := by
    refine Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers fun off => ?_)
    change pl.veneerAt (idMap hexfloatCanonAtom.id) off = none
    rw [hIdCode]
    exact hven off
  have hScanexp' : ∀ p : Nat, AbiCallOk onExit (pl'.atomAddr scanexpCanonId) ctx
      (scanexpSpec fPtr bufPtr bs p shcnt scanexpStack dq) := by
    intro p
    change AbiCallOk onExit (pl.atomAddr (idMap scanexpCanonId)) ctx _ _
    rw [hIdScanexp]
    exact hScanexp p
  have hFn := hexfloat_of_callees_canon_fnSpecAt (pl := pl') hCode' hRoZero' hRoMin' hRoMax' hVen'
    fPtr bufPtr tp bs pos shcnt oldErrno scanexpStack scalbnlStack
    hFloatsitf hDiv hMul hAdd hExt hScanexp' hErrno hShlim hGetf2 hSub hScalbn hCopysignl
    hNetf2 hFloatunsitf hScalbnl
  have hAddr : pl'.atomAddr hexfloatCanonAtom.id = pl.atomAddr hexfloatAtom.id := by
    change pl.atomAddr (idMap hexfloatCanonAtom.id) = pl.atomAddr hexfloatAtom.id
    rw [hIdCode]
  rw [hAddr] at hFn
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_) hFn
  · exact Entails.refl _
  · exact Entails.refl _

/-- Symbol-addressed wrapper for `hexfloat_of_callees_codeAtom_ok`. -/
theorem hexfloat_of_callees_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {hexfloatAtom : CodeAtom} (scanexpId : AtomId) (rodata : HexfloatRodataBundle)
    (hsym : pl.symAddr "hexfloat" = pl.atomAddr hexfloatAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded hexfloatAtom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt hexfloatAtom.id off = none)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (scanexpStack scalbnlStack : Nat)
    (hFloatsitf : AbiCallOk onExit (pl.symAddr "__floatsitf") ctx (fsFloatsitfSpec 32))
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fsDivSpec 320))
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fsMulSpec 256))
    (hAdd : AbiCallOk onExit (pl.symAddr "__addtf3") ctx (fsAddSpec 160))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (fsExtenddftf2Spec 32))
    {dq : Dfrac}
    (hScanexp : ∀ p : Nat, AbiCallOk onExit (pl.atomAddr scanexpId) ctx
      (scanexpSpec fPtr bufPtr bs p shcnt scanexpStack dq))
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx (fsErrnoLocationSpec tp 0))
    (hShlim : ∀ rpos' : BitVec 64, AbiCallOk onExit (pl.symAddr "__shlim") ctx
      (shlimSpec fPtr rpos' 0xffffffffffffffff#64 bufPtr))
    (hGetf2 : AbiCallOk onExit (pl.symAddr "__getf2") ctx (fsCmpGeSpec 48))
    (hSub : AbiCallOk onExit (pl.symAddr "__subtf3") ctx (fsSubSpec 144))
    (hScalbn : AbiCallOk onExit (pl.symAddr "scalbn") ctx (fsScalbnSpec 0))
    (hCopysignl : AbiCallOk onExit (pl.symAddr "copysignl") ctx (fsCopysignlSpec 48))
    (hNetf2 : AbiCallOk onExit (pl.symAddr "__netf2") ctx (fsCmpLeSpec 48))
    (hFloatunsitf : AbiCallOk onExit (pl.symAddr "__floatunsitf") ctx (fsFloatunsitfSpec 32))
    (hScalbnl : AbiCallOk onExit (pl.symAddr "scalbnl") ctx (fsScalbnlSpec scalbnlStack))
    (hMatch : matchesHexfloat hexfloatAtom scanexpId rodata = true := by decide) :
    AbiCallOk onExit (pl.symAddr "hexfloat") ctx
      (hexfloatSpec fPtr bufPtr tp bs pos shcnt oldErrno
        (hexfloatStackNeed scanexpStack scalbnlStack) dq) .sysv := by
  rw [hsym]
  exact hexfloat_of_callees_codeAtom_ok hexfloatAtom scanexpId rodata hcode hrodata hven
    fPtr bufPtr tp bs pos shcnt oldErrno scanexpStack scalbnlStack
    hFloatsitf hDiv hMul hAdd hExt hScanexp hErrno hShlim hGetf2 hSub hScalbn hCopysignl
    hNetf2 hFloatunsitf hScalbnl hMatch

end

end VerifiedLibraries.Musl.Floatscan
