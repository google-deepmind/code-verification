/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.C25519V5Field51SqrtRatioIDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Verification of `FieldElement51::sqrt_ratio_i` (`SqrtRatio`)

Proves `0-sorry` `AbiCallOk` contract `fe51_sqrt_ratio_i_ctx_ok` for `FieldElement51::sqrt_ratio_i`
via ProofLib V5 (`C25519V5Field51SqrtRatioIDecomp`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails
  ptsTo ptsToUninit ptsToU8 ptsToU32 ptsToU64 ptsToU128 emp sepConj sepExists
  pers_dup sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Common (p25519 fpNeg fpMul fpSq fpPow sqrtM1 natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom cst16_off140Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51ToFp Fe51Wide Fe51Tight fe51SqrtM1
  fe51WeakReduce fe51Quot fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes packLimbs51ToBytes32
  fe51Zero fe51Sub fe51Sub_props fe51ToFp_zero fe51ToFp_sqrtM1 fe51SqrtM1_tight
  fe51ToFp_lt ptsTo_fe51Bytes_eq subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym fe51ToBytesSym
  sqrtRatioICallOffsets subtleBlackBoxU8Spec subtleCtEq32Spec fe51ToBytesSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  roData_fe51SqrtM1 roData_cst16_off140 p58_chain_eq iterFpSq_one
  sqrt_ratio_i_pure_spec fe51_is_negative_bit fe51Bytes_ptsToU128_lo fe51Bytes_ptsToU128_hi
  sub_bias1_0_and_mask51 sub_bias1_k_and_mask51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (fe51SqrtRatioISpec SqrtRatioIPost)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
)
open GeneratedLean.VDec.C25519V5Field51SqrtRatioIDecomp (
  c25519Field51SqrtRatioI_cc c25519Field51SqrtRatioI_ccTable c25519Field51SqrtRatioI_hints
  c25519Field51SqrtRatioI_l1 c25519Field51SqrtRatioI_atom_ok c25519Field51SqrtRatioI_no_tpidr
)

/-! ## 1. V5 Program, External Callee Specs, & Machine Linking -/

private abbrev sqrtAtom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
private abbrev sqrtM1Atom := lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom
private abbrev pow22501Atom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
private abbrev ctEqAtom :=
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom

private def sqrtSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr fe51Pow2kSym
  | 1 => pl.symAddr fe51MulSym
  | 2 => pl.atomAddr pow22501Atom.id
  | 3 => pl.symAddr fe51ToBytesSym
  | 4 => pl.atomAddr ctEqAtom.id
  | 5 => pl.atomAddr sqrtM1Atom.id
  | 6 => pl.symAddr subtleBlackBoxU8Sym
  | 7 => pl.atomAddr cst16_off140Atom.id
  | 8 => pl.atomAddr sqrtAtom.id
  | _ => 0#64

private def sqrtStackOf : SymId → Nat
  | 0 => 96
  | 1 => 224
  | 2 => 1040
  | 3 => 0
  | 4 => 64
  | 6 => 16
  | 8 => 1760
  | _ => 0

private structure Pow2kArg where
  dst : BitVec 64
  src : BitVec 64
  dIn : Dfrac
  fe : Fe51
  k : Nat

private structure MulArg where
  dst : BitVec 64
  pA : BitVec 64
  pB : BitVec 64
  dA : Dfrac
  dB : Dfrac
  a : Fe51
  b : Fe51

private structure Pow22501Arg where
  dst : BitVec 64
  src : BitVec 64
  dIn : Dfrac
  fe : Fe51

private structure ToBytesArg where
  dst : BitVec 64
  src : BitVec 64
  dIn : Dfrac
  fe : Fe51

private structure CtEqArg where
  pA : BitVec 64
  pB : BitVec 64
  dA : Dfrac
  dB : Dfrac
  bsA : List (BitVec 8)
  bsB : List (BitVec 8)

private def pow2kPre (p : Pow2kArg) (x8 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [src, kv] =>
    ⌜x8 = p.dst ∧ src = p.src ∧ kv.truncate 32 = BitVec.ofNat 32 p.k ∧
      0 < p.k ∧ p.k < 2 ^ 32 ∧ Fe51Wide p.fe ∧
      p.dst.toNat + 40 ≤ 2 ^ 64 ∧ p.src.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit p.dst 40 ∗ ptsTo p.src p.dIn (fe51Bytes p.fe)
  | _ => ⌜False⌝

private def pow2kPost (p : Pow2kArg) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  (sepExists fun out : Fe51 =>
    ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq p.k (fe51ToFp p.fe)⌝ ∗
    ptsTo p.dst .full (fe51Bytes out)) ∗
  ptsTo p.src p.dIn (fe51Bytes p.fe)

private def mulPre (p : MulArg) (x8 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [pA, pB] =>
    ⌜x8 = p.dst ∧ pA = p.pA ∧ pB = p.pB ∧ Fe51Wide p.a ∧ Fe51Wide p.b ∧
      p.dst.toNat + 40 ≤ 2 ^ 64 ∧ p.pA.toNat + 40 ≤ 2 ^ 64 ∧ p.pB.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit p.dst 40 ∗
    ptsTo p.pA p.dA (fe51Bytes p.a) ∗
    ptsTo p.pB p.dB (fe51Bytes p.b)
  | _ => ⌜False⌝

private def mulPost (p : MulArg) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  (sepExists fun out : Fe51 =>
    ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp p.a) (fe51ToFp p.b)⌝ ∗
    ptsTo p.dst .full (fe51Bytes out)) ∗
  ptsTo p.pA p.dA (fe51Bytes p.a) ∗
  ptsTo p.pB p.dB (fe51Bytes p.b)

private def pow22501Pre (p : Pow22501Arg) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [dst, src] =>
    ⌜dst = p.dst ∧ src = p.src ∧ Fe51Wide p.fe ∧
      p.dst.toNat + 80 ≤ 2 ^ 64 ∧ p.src.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit p.dst 80 ∗ ptsTo p.src p.dIn (fe51Bytes p.fe)
  | _ => ⌜False⌝

private def pow22501Post (p : Pow22501Arg) (_ _ : List (BitVec 64)) : SepProp :=
  (sepExists fun t19 : Fe51 => sepExists fun t3 : Fe51 =>
    ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧
      fe51ToFp t19 = fpPow (fe51ToFp p.fe) (2 ^ 250 - 1) ∧
      fe51ToFp t3 = fpPow (fe51ToFp p.fe) 11⌝ ∗
    ptsTo p.dst .full (fe51Bytes t19) ∗ ptsTo (p.dst + 40#64) .full (fe51Bytes t3)) ∗
  ptsTo p.src p.dIn (fe51Bytes p.fe)

private def toBytesPre (p : ToBytesArg) (x8 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [src] =>
    ⌜x8 = p.dst ∧ src = p.src ∧ Fe51Wide p.fe ∧
      p.dst.toNat + 32 ≤ 2 ^ 64 ∧ p.src.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit p.dst 32 ∗ ptsTo p.src p.dIn (fe51Bytes p.fe)
  | _ => ⌜False⌝

private def toBytesPost (p : ToBytesArg) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  ptsTo p.dst .full (natToLeBytes 32 (fe51ToFp p.fe)) ∗
  ptsTo p.src p.dIn (fe51Bytes p.fe)

private def ctEqPre (p : CtEqArg) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [pA, pB] =>
    ⌜pA = p.pA ∧ pB = p.pB ∧ p.bsA.length = 32 ∧ p.bsB.length = 32 ∧
      p.pA.toNat + 32 ≤ 2 ^ 64 ∧ p.pB.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo p.pA p.dA p.bsA ∗ ptsTo p.pB p.dB p.bsB
  | _ => ⌜False⌝

private def ctEqPost (p : CtEqArg) (_ rs : List (BitVec 64)) : SepProp :=
  match rs with
  | [r0] =>
    ⌜r0 = if p.bsA == p.bsB then 1#64 else 0#64⌝ ∗
    ptsTo p.pA p.dA p.bsA ∗ ptsTo p.pB p.dB p.bsB
  | _ => ⌜False⌝

private def bbPre (_ : List (BitVec 64)) : SepProp := emp

private def bbPost (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [x0], [r0] => ⌜r0 = (x0.truncate 8).zeroExtend 64⌝
  | _, _ => ⌜False⌝

private def sqrtExt (pl : LinkPlacement) : Arm64EnvCtx :=
  ((((((Arm64EnvCtx.empty (sqrtSymAddr pl) c25519Field51SqrtRatioI_ccTable)
    |>.withCallFam 0 1 (fun p : Pow2kArg => mkV4SretSpec 1 2 (pow2kPre p) (pow2kPost p)))
    |>.withCallFam 1 1 (fun p : MulArg => mkV4SretSpec 1 2 (mulPre p) (mulPost p)))
    |>.withCallFam 2 2 (fun p : Pow22501Arg => mkV4GprSpec 2 2 0 (pow22501Pre p) (pow22501Post p)))
    |>.withCallFam 3 3 (fun p : ToBytesArg => mkV4SretSpec 3 1 (toBytesPre p) (toBytesPost p)))
    |>.withCallFam 4 4 (fun p : CtEqArg => mkV4GprSpec 4 2 1 (ctEqPre p) (ctEqPost p)))
    |>.withCall 6 5 (mkV4GprSpec 5 1 1 bbPre bbPost)

private def sqrtProg : MidProg :=
  MidProg.add MidProg.empty 8
    { fn := c25519Field51SqrtRatioI_l1, cc := 0,
      abPred := FrameChunksAbLayout c25519Field51SqrtRatioI_hints.frameSize
        c25519Field51SqrtRatioI_hints.chunks }

private theorem sqrtProgLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hven : ∀ off ∈ sqrtRatioICallOffsets, pl.veneerAt sqrtAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_ok : ∀ dst src dIn fe,
      AbiCallOk onExit (pl.atomAddr pow22501Atom.id) ctx (fe51Pow22501Spec dst src dIn fe))
    (htobytes_ok : ∀ dst src dIn fe,
      AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dIn fe))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit (pl.atomAddr ctEqAtom.id) ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    Arm64ProgLinked onExit ctx sqrtProg (sqrtExt pl) sqrtStackOf .sysv := by
  have hExt0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (sqrtSymAddr pl) c25519Field51SqrtRatioI_ccTable) sqrtStackOf .sysv :=
    arm64ExtSound_empty _ _ _
  have hExt1 := arm64ExtSound_withCallFam_sret hExt0 (sym := 0) (ccId := 1) (nArgs := 2)
    (abiSpec := fun p : Pow2kArg => fe51Pow2kSpec p.dst p.src p.dIn p.fe p.k)
    (preFn := pow2kPre) (postFn := pow2kPost) rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun p => hpow2k_ok p.dst p.src p.dIn p.fe p.k)
  have hExt2 := arm64ExtSound_withCallFam_sret hExt1 (sym := 1) (ccId := 1) (nArgs := 2)
    (abiSpec := fun p : MulArg => fe51MulSpec p.dst p.pA p.pB p.dA p.dB p.a p.b)
    (preFn := mulPre) (postFn := mulPost) rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun p => hmul_ok p.dst p.pA p.pB p.dA p.dB p.a p.b)
  have hExt3 := arm64ExtSound_withCallFam_abiCallOk_gpr hExt2 (sym := 2) (ccId := 2)
    (nArgs := 2) (nRets := 0)
    (abiSpec := fun p : Pow22501Arg => fe51Pow22501Spec p.dst p.src p.dIn p.fe)
    (preFn := pow22501Pre) (postFn := pow22501Post) rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun p => hpow22501_ok p.dst p.src p.dIn p.fe)
  have hExt4 := arm64ExtSound_withCallFam_sret hExt3 (sym := 3) (ccId := 3) (nArgs := 1)
    (abiSpec := fun p : ToBytesArg => fe51ToBytesSpec p.dst p.src p.dIn p.fe)
    (preFn := toBytesPre) (postFn := toBytesPost) rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun p => htobytes_ok p.dst p.src p.dIn p.fe)
  have hExt5 := arm64ExtSound_withCallFam_abiCallOk_gpr hExt4 (sym := 4) (ccId := 4)
    (nArgs := 2) (nRets := 1)
    (abiSpec := fun p : CtEqArg => subtleCtEq32Spec p.pA p.pB p.dA p.dB p.bsA p.bsB)
    (preFn := ctEqPre) (postFn := ctEqPost) rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun p => hct_eq_ok p.pA p.pB p.dA p.dB p.bsA p.bsB)
  have hExt6 := arm64ExtSound_withCall_abiCallOk_gpr hExt5 (sym := 6) (ccId := 5)
    (nArgs := 1) (nRets := 1) (abiSpec := subtleBlackBoxU8Spec)
    (preFn := bbPre) (postFn := bbPost) rfl (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hbb_ok
  have hcov : ∀ r ∈ sqrtAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ sqrtRatioICallOffsets := by decide +kernel
  have hVenLoaded : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded sqrtAtom pl :=
    Entails.trans (by sep_cancel)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs (fun r hr hk => hven _ (hcov _ hr hk)))
  have hExtSym : (sqrtExt pl).symAddr = sqrtSymAddr pl := rfl
  refine (arm64ProgLinked_empty hExt6).add (sym := 8) (cc := c25519Field51SqrtRatioI_cc) rfl ?_
  intro envCtx hSym _ hConv hEnv
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit sqrtAtom pl ctx
    c25519Field51SqrtRatioI_ccTable c25519Field51SqrtRatioI_cc c25519Field51SqrtRatioI_hints
    c25519Field51SqrtRatioI_l1 envCtx 1040 (fun d => sqrtStackOf d.sym)
    rfl (fun _ h => h) hcode hVenLoaded c25519Field51SqrtRatioI_atom_ok c25519Field51SqrtRatioI_no_tpidr
    (by intro d hd; simp only [c25519Field51SqrtRatioI_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (fun desc calleeCc sig spec hd hLk hSig hCall => ?_)
    (hDataRefs := fun desc hd => ?_)
    (hSyms := fun desc hd => ?_)
  · simp only [c25519Field51SqrtRatioI_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨rfl, ?_⟩
      have h := hEnv _ _ calleeCc sig spec hLk hSig hCall
      rw [hExtSym] at h
      dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase]
      simp only [show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      exact h
  · simp only [c25519Field51SqrtRatioI_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    rw [hSym, hExtSym]
    dsimp only [sqrtSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
      AtomSep.ObjLink.LinkPlacement.targetBase]
    simp only [show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
    rfl
  · simp only [c25519Field51SqrtRatioI_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    rw [hSym, hExtSym]
    dsimp only [sqrtSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
      AtomSep.ObjLink.LinkPlacement.targetBase]
    simp only [show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
    rfl

private theorem sqrtExt_pow2k (pl : LinkPlacement) (p : Pow2kArg) :
    (sqrtExt pl).calls 0 1 (mkV4SretSpec 1 2 (pow2kPre p) (pow2kPost p)) :=
  Arm64EnvCtx.withCall_prev <| Arm64EnvCtx.withCallFam_prev <| Arm64EnvCtx.withCallFam_prev <|
    Arm64EnvCtx.withCallFam_prev <| Arm64EnvCtx.withCallFam_prev <|
      Arm64EnvCtx.withCallFam_self _ _ _ _ p

private theorem sqrtExt_mul (pl : LinkPlacement) (p : MulArg) :
    (sqrtExt pl).calls 1 1 (mkV4SretSpec 1 2 (mulPre p) (mulPost p)) :=
  Arm64EnvCtx.withCall_prev <| Arm64EnvCtx.withCallFam_prev <| Arm64EnvCtx.withCallFam_prev <|
    Arm64EnvCtx.withCallFam_prev <| Arm64EnvCtx.withCallFam_self _ _ _ _ p

private theorem sqrtExt_pow22501 (pl : LinkPlacement) (p : Pow22501Arg) :
    (sqrtExt pl).calls 2 2 (mkV4GprSpec 2 2 0 (pow22501Pre p) (pow22501Post p)) :=
  Arm64EnvCtx.withCall_prev <| Arm64EnvCtx.withCallFam_prev <| Arm64EnvCtx.withCallFam_prev <|
    Arm64EnvCtx.withCallFam_self _ _ _ _ p

private theorem sqrtExt_toBytes (pl : LinkPlacement) (p : ToBytesArg) :
    (sqrtExt pl).calls 3 3 (mkV4SretSpec 3 1 (toBytesPre p) (toBytesPost p)) :=
  Arm64EnvCtx.withCall_prev <| Arm64EnvCtx.withCallFam_prev <|
    Arm64EnvCtx.withCallFam_self _ _ _ _ p

private theorem sqrtExt_ctEq (pl : LinkPlacement) (p : CtEqArg) :
    (sqrtExt pl).calls 4 4 (mkV4GprSpec 4 2 1 (ctEqPre p) (ctEqPost p)) :=
  Arm64EnvCtx.withCall_prev <| Arm64EnvCtx.withCallFam_self _ _ _ _ p

private theorem sqrtExt_bb (pl : LinkPlacement) :
    (sqrtExt pl).calls 6 5 (mkV4GprSpec 5 1 1 bbPre bbPost) :=
  Arm64EnvCtx.withCall_self _ _ _ _

private theorem roData_sqrt_ent (pl : LinkPlacement) :
    (RODataAtomLoaded sqrtM1Atom pl ∗ RODataAtomLoaded cst16_off140Atom pl) ⊢
      ⌜(pl.atomAddr sqrtM1Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
      ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0) := by
  refine Entails.trans (AtomSep.sepConj_mono (roData_fe51SqrtM1 pl) (roData_cst16_off140 pl)) ?_
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨_, hb1⟩
  rw [AtomSep.sepConj_left_comm]; apply pure_sepConj_elim_left; intro _
  refine pure_sepConj_intro_left (Nat.le_trans hb1 (by decide +kernel)) ?_
  sep_perm

private theorem ab_slot_bnd {base : BitVec 64} {total off sz : Nat}
    (hb : base.toNat + total ≤ 2 ^ 64)
    (ho : off + sz ≤ total := by decide +kernel) (hsz : 0 < sz := by decide +kernel) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have h1 : off < 2 ^ 64 := by omega
  have h2 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
    exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem sep_pull_pure_lhs {φ : Prop} {P Q R : SepProp}
    (hPull : P ⊢ ⌜φ⌝ ∗ Q) (hCont : φ → Q ⊢ R) : P ⊢ R :=
  Entails.trans hPull (pure_sepConj_elim_left hCont)

private theorem sep_pull_fe51_post {α : Type _} {P : α → SepProp} {F Q : SepProp}
    (h : ∀ x, (P x ∗ F) ⊢ Q) : (sepExists P ∗ F) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

private theorem bupd_ptsTo_to_uninit (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hlen : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hlen; exact AtomSep.ptsTo_uninit_of_full p bs

private theorem fe51_reclaim (p : BitVec 64) (fe : Fe51) :
    ptsTo p .full (fe51Bytes fe) ⊢ |==> ptsToUninit p 40 :=
  bupd_ptsTo_to_uninit p (fe51Bytes fe) 40 (by simp [fe51Bytes])

private theorem v5_bupd_step {P A B F R : SepProp}
    [hAbs : AtomSep.IPM.ElimBupd (L := AtomSep.IPM.instIpmLogicAtomSep) R]
    (hUpd : A ⊢ |==> B) (hPull : P ⊢ A ∗ F) (hCont : (B ∗ F) ⊢ R) : P ⊢ R :=
  Entails.trans hPull <| Entails.trans (sepConj_mono_left F hUpd) <|
    Entails.trans (AtomSep.bupd_frame_r B F) <|
    Entails.trans (AtomSep.bupd_mono hCont) hAbs.elim_bupd

local macro "v5_bupd " h:term : tactic =>
  `(tactic| refine v5_bupd_step $h (by sep_frame; exact Entails.refl _) ?_)

private theorem fe51_join_uninit40 (p : BitVec 64) (fe : Fe51) :
    (ptsTo p .full (fe51Bytes fe) ∗ ptsToUninit (p + 40#64) 40) ⊢ |==> ptsToUninit p 80 := by
  refine Entails.trans (sepConj_mono_left _ (fe51_reclaim p fe))
    (Entails.trans (AtomSep.bupd_frame_r _ _) ?_)
  rw [← @AtomSep.ptsToUninit_add p 40 40 (by decide +kernel)]
  exact Entails.refl _

private theorem fe51_cells_at (base : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (base + BitVec.ofNat 64 off) dq (fe51Bytes fe) =
      (ptsToU64 (base + BitVec.ofNat 64 off) dq fe.l0 ∗
       ptsToU64 (base + BitVec.ofNat 64 (off + 8)) dq fe.l1 ∗
       ptsToU64 (base + BitVec.ofNat 64 (off + 16)) dq fe.l2 ∗
       ptsToU64 (base + BitVec.ofNat 64 (off + 24)) dq fe.l3 ∗
       ptsToU64 (base + BitVec.ofNat 64 (off + 32)) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq]; dsimp only [Field51Base.fe51PtsTo]
  have h1 : base + BitVec.ofNat 64 off + 8#64 = base + BitVec.ofNat 64 (off + 8) := by bv_omega
  have h2 : base + BitVec.ofNat 64 off + 16#64 = base + BitVec.ofNat 64 (off + 16) := by bv_omega
  have h3 : base + BitVec.ofNat 64 off + 24#64 = base + BitVec.ofNat 64 (off + 24) := by bv_omega
  have h4 : base + BitVec.ofNat 64 off + 32#64 = base + BitVec.ofNat 64 (off + 32) := by bv_omega
  rw [h1, h2, h3, h4]

private theorem zext64_trunc32_ushr51 (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (x >>> 51)) = x >>> 51 := by bv_solve

private theorem trunc8_zext64_32 (x : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x) = BitVec.truncate 8 x := by bv_solve

private theorem trunc8_trunc32 (x : BitVec 64) :
    BitVec.truncate 8 (BitVec.truncate 32 x) = BitVec.truncate 8 x := by bv_solve

private theorem val_encodeLE_w8 (b : BitVec 8) : Val.encodeLE .w8 (.int .w8 b) = [b] := rfl
private theorem val_encodeLE_w64 (x : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 x) = AsmCore.leBytes64 x := rfl
private theorem val_encodeLE_w32 (x : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 x) = AsmCore.leBytes32 x := rfl

private theorem ptsTo_bytes8_eq (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1] ∗ ptsTo (p + 2#64) .full [b2] ∗
     ptsTo (p + 3#64) .full [b3] ∗ ptsTo (p + 4#64) .full [b4] ∗ ptsTo (p + 5#64) .full [b5] ∗
     ptsTo (p + 6#64) .full [b6] ∗ ptsTo (p + 7#64) .full [b7]) =
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h1 : ∀ (q : BitVec 64) (x : BitVec 8) (xs : List (BitVec 8)), xs.length + 1 ≤ 2 ^ 64 →
      ptsTo q .full (x :: xs) = (ptsTo q .full [x] ∗ ptsTo (q + 1#64) .full xs) := fun q x xs hlen =>
    AtomSep.ptsTo_append (addr := q) (dq := .full) (bs1 := [x]) (bs2 := xs) (by simpa [Nat.add_comm] using hlen)
  symm
  rw [h1 p b0 _ (by simp), h1 _ b1 _ (by simp), h1 _ b2 _ (by simp), h1 _ b3 _ (by simp),
      h1 _ b4 _ (by simp), h1 _ b5 _ (by simp), h1 _ b6 _ (by simp)]
  simp only [BitVec.add_assoc]; rfl

private theorem ptsTo_bytes8_at (base : BitVec 64) (off : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsTo (base + BitVec.ofNat 64 off) .full [b0] ∗
     ptsTo (base + BitVec.ofNat 64 (off + 1)) .full [b1] ∗
     ptsTo (base + BitVec.ofNat 64 (off + 2)) .full [b2] ∗
     ptsTo (base + BitVec.ofNat 64 (off + 3)) .full [b3] ∗
     ptsTo (base + BitVec.ofNat 64 (off + 4)) .full [b4] ∗
     ptsTo (base + BitVec.ofNat 64 (off + 5)) .full [b5] ∗
     ptsTo (base + BitVec.ofNat 64 (off + 6)) .full [b6] ∗
     ptsTo (base + BitVec.ofNat 64 (off + 7)) .full [b7]) =
    ptsTo (base + BitVec.ofNat 64 off) .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h1 : base + BitVec.ofNat 64 (off + 1) = base + BitVec.ofNat 64 off + 1#64 := by bv_omega
  have h2 : base + BitVec.ofNat 64 (off + 2) = base + BitVec.ofNat 64 off + 2#64 := by bv_omega
  have h3 : base + BitVec.ofNat 64 (off + 3) = base + BitVec.ofNat 64 off + 3#64 := by bv_omega
  have h4 : base + BitVec.ofNat 64 (off + 4) = base + BitVec.ofNat 64 off + 4#64 := by bv_omega
  have h5 : base + BitVec.ofNat 64 (off + 5) = base + BitVec.ofNat 64 off + 5#64 := by bv_omega
  have h6 : base + BitVec.ofNat 64 (off + 6) = base + BitVec.ofNat 64 off + 6#64 := by bv_omega
  have h7 : base + BitVec.ofNat 64 (off + 7) = base + BitVec.ofNat 64 off + 7#64 := by bv_omega
  rw [h1, h2, h3, h4, h5, h6, h7]
  exact ptsTo_bytes8_eq (base + BitVec.ofNat 64 off) b0 b1 b2 b3 b4 b5 b6 b7

private theorem byte_mask51_shr (k : Nat) (x : BitVec 64) (hk : k + 8 ≤ 51) :
    ((x &&& mask51) >>> k).truncate 8 = (x >>> k).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, hi,
    decide_true, Bool.true_and]
  have hlt : k + i < 51 := by omega
  have hlt64 : k + i < 64 := by omega
  have hm : mask51.getLsbD (k + i) = true := by
    have : mask51 = BitVec.ofNat 64 (2 ^ 51 - 1) := rfl
    rw [this, BitVec.getLsbD_ofNat]
    simp only [hlt64, decide_true, Bool.true_and]
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt
  simp [hlt64, hm]

private theorem byte_cross6 (u0 u1 : BitVec 64) :
    BitVec.truncate 8 (bvInsertBits 3 29 (BitVec.truncate 32 (u0 >>> 48)) (BitVec.truncate 32 u1)) =
      BitVec.truncate 8 ((u0 &&& mask51) >>> 48 ||| (u1 &&& mask51) <<< 3) := by
  dsimp only [bvInsertBits, mask51]; bv_solve

private theorem byte_cross12 (u1 u2 : BitVec 64) :
    BitVec.truncate 8 (BitVec.truncate 32 (u1 >>> 45 &&& 63#64) ||| BitVec.truncate 32 u2 <<< 6) =
      BitVec.truncate 8 ((u1 &&& mask51) >>> 45 ||| (u2 &&& mask51) <<< 6) := by
  dsimp only [mask51]; bv_solve

private theorem byte_cross19 (u2 u3 : BitVec 64) :
    BitVec.truncate 8 (BitVec.truncate 32 (u2 >>> 50 &&& 1#64) ||| BitVec.truncate 32 u3 <<< 1) =
      BitVec.truncate 8 ((u2 &&& mask51) >>> 50 ||| (u3 &&& mask51) <<< 1) := by
  dsimp only [mask51]; bv_solve

private theorem byte_cross25 (u3 u4 : BitVec 64) :
    BitVec.truncate 8 (BitVec.truncate 32 (u3 >>> 47 &&& 15#64) ||| BitVec.truncate 32 u4 <<< 4) =
      BitVec.truncate 8 ((u3 &&& mask51) >>> 47 ||| (u4 &&& mask51) <<< 4) := by
  dsimp only [mask51]; bv_solve

private theorem byte_cross31 (u4 : BitVec 64) :
    BitVec.truncate 8 (u4 >>> 44 &&& 127#64) = BitVec.truncate 8 ((u4 &&& mask51) >>> 44) := by
  dsimp only [mask51]; bv_solve

private theorem fe51_to_bytes_v5_fold_at (base : BitVec 64) (off : Nat) (u0 u1 u2 u3 u4 : BitVec 64) :
    (ptsTo (base + BitVec.ofNat 64 off) .full
       [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
        (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
        (bvInsertBits 3 29 (BitVec.truncate 32 (u0 >>> 48)) (BitVec.truncate 32 u1)).truncate 8,
        (u1 >>> 5).truncate 8] ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) .full
       [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
        (BitVec.truncate 32 (u1 >>> 45 &&& 63#64) ||| BitVec.truncate 32 u2 <<< 6).truncate 8,
        (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ∗
     ptsTo (base + BitVec.ofNat 64 (off + 16)) .full
       [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
        (BitVec.truncate 32 (u2 >>> 50 &&& 1#64) ||| BitVec.truncate 32 u3 <<< 1).truncate 8,
        (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ∗
     ptsTo (base + BitVec.ofNat 64 (off + 24)) .full
       [(u3 >>> 39).truncate 8,
        (BitVec.truncate 32 (u3 >>> 47 &&& 15#64) ||| BitVec.truncate 32 u4 <<< 4).truncate 8,
        (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
        (u4 >>> 36).truncate 8, (u4 >>> 44 &&& 127#64).truncate 8]) =
    ptsTo (base + BitVec.ofNat 64 off) .full (packLimbs51ToBytes32
      ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩) := by
  have hj : ∀ (q : BitVec 64) (a b : List (BitVec 8)), a.length = 8 → b.length + 8 ≤ 2 ^ 64 →
      (ptsTo q .full a ∗ ptsTo (q + 8#64) .full b) = ptsTo q .full (a ++ b) := fun q a b ha hb => by
    have h := AtomSep.ptsTo_append (addr := q) (dq := .full) (bs1 := a) (bs2 := b) (by omega)
    rw [ha] at h; exact h.symm
  have h8 : base + BitVec.ofNat 64 (off + 8) = base + BitVec.ofNat 64 off + 8#64 := by bv_omega
  have h16 : base + BitVec.ofNat 64 (off + 16) = base + BitVec.ofNat 64 off + 8#64 + 8#64 := by bv_omega
  have h24 : base + BitVec.ofNat 64 (off + 24) = base + BitVec.ofNat 64 off + 8#64 + 8#64 + 8#64 := by bv_omega
  rw [h24, h16, h8, hj _ _ _ rfl (by simp), hj _ _ _ rfl (by simp), hj _ _ _ rfl (by simp)]
  congr 1
  unfold packLimbs51ToBytes32
  have h0 : (u0 &&& mask51).truncate 8 = u0.truncate 8 := by dsimp only [mask51]; bv_solve
  simp only [List.cons_append, List.nil_append, h0, byte_cross6, byte_cross12, byte_cross19,
    byte_cross25, byte_cross31]
  simp (discharger := omega) only [byte_mask51_shr]

private theorem len_natToLeBytes32 (n : Nat) : (natToLeBytes 32 n).length = 32 := by simp [natToLeBytes]

private theorem fe51Bytes_ptsTo16_raw (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsTo ptr dq (AsmCore.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (ptr + 16#64) dq (AsmCore.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsTo (ptr + 32#64) dq (AsmCore.leBytes64 fe.l4)) := fe51Bytes_ptsToU128_lo ptr dq fe

private theorem fe51Bytes_ptsTo16_at (base : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (base + BitVec.ofNat 64 off) dq (fe51Bytes fe) =
      (ptsTo (base + BitVec.ofNat 64 off) dq (AsmCore.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 16)) dq (AsmCore.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 32)) dq (AsmCore.leBytes64 fe.l4)) := by
  rw [fe51Bytes_ptsTo16_raw]
  have h1 : base + BitVec.ofNat 64 off + 16#64 = base + BitVec.ofNat 64 (off + 16) := by bv_omega
  have h2 : base + BitVec.ofNat 64 off + 32#64 = base + BitVec.ofNat 64 (off + 32) := by bv_omega
  rw [h1, h2]

private theorem fe51Bytes_ptsTo16_hi_raw (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsTo ptr dq (AsmCore.leBytes64 fe.l0) ∗
       ptsTo (ptr + 8#64) dq (AsmCore.leBytes128 (fe.l2 ++ fe.l1)) ∗
       ptsTo (ptr + 24#64) dq (AsmCore.leBytes128 (fe.l4 ++ fe.l3))) := fe51Bytes_ptsToU128_hi ptr dq fe

private theorem fe51Bytes_ptsTo16_hi_at (base : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (base + BitVec.ofNat 64 off) dq (fe51Bytes fe) =
      (ptsTo (base + BitVec.ofNat 64 off) dq (AsmCore.leBytes64 fe.l0) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 8)) dq (AsmCore.leBytes128 (fe.l2 ++ fe.l1)) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 24)) dq (AsmCore.leBytes128 (fe.l4 ++ fe.l3))) := by
  rw [fe51Bytes_ptsTo16_hi_raw]
  have h1 : base + BitVec.ofNat 64 off + 8#64 = base + BitVec.ofNat 64 (off + 8) := by bv_omega
  have h2 : base + BitVec.ofNat 64 off + 24#64 = base + BitVec.ofNat 64 (off + 24) := by bv_omega
  rw [h1, h2]

local macro "v5_pow2k " pl:ident dst:term:max src:term:max dIn:term:max fe:term:max k:term:max
    " => " out:ident ht:ident hfp:ident " by " pf:term : tactic =>
  `(tactic| (
    prog_ext_call! (sqrtExt_pow2k $pl ⟨$dst, $src, $dIn, $fe, $k⟩) => _
    focus (dsimp only; exact $pf)
    dsimp only [pow2kPost]
    rw [AtomSep.sepConj_assoc]
    refine sep_pull_fe51_post fun $out => ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨$ht, $hfp⟩ => ?_))

local macro "v5_mul " pl:ident dst:term:max pA:term:max pB:term:max dA:term:max dB:term:max
    a:term:max b:term:max " => " out:ident ht:ident hfp:ident " by " pf:term : tactic =>
  `(tactic| (
    prog_ext_call! (sqrtExt_mul $pl ⟨$dst, $pA, $pB, $dA, $dB, $a, $b⟩) => _
    focus (dsimp only; exact $pf)
    dsimp only [mulPost]
    rw [AtomSep.sepConj_assoc]
    refine sep_pull_fe51_post fun $out => ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨$ht, $hfp⟩ => ?_))

local macro "v5_pow22501 " pl:ident dst:term:max src:term:max dIn:term:max fe:term:max
    " => " t19:ident t3:ident ht19:ident ht3:ident hfp19:ident hfp3:ident " by " pf:term : tactic =>
  `(tactic| (
    prog_ext_call! (sqrtExt_pow22501 $pl ⟨$dst, $src, $dIn, $fe⟩) => _
    focus (dsimp only; exact $pf)
    dsimp only [pow22501Post]
    rw [AtomSep.sepConj_assoc]
    refine sep_pull_fe51_post fun $t19 => ?_
    refine sep_pull_fe51_post fun $t3 => ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨$ht19, $ht3, $hfp19, $hfp3⟩ => ?_))

local macro "v5_toBytes " pl:ident dst:term:max src:term:max dIn:term:max fe:term:max
    " by " pf:term : tactic =>
  `(tactic| (
    prog_ext_call! (sqrtExt_toBytes $pl ⟨$dst, $src, $dIn, $fe⟩) => _
    focus (dsimp only; exact $pf)
    dsimp only [toBytesPost]))

local macro "v5_ctEq " pl:ident pA:term:max pB:term:max dA:term:max dB:term:max
    bsA:term:max bsB:term:max " => " c:ident hc:ident " by " pf:term : tactic =>
  `(tactic| (
    prog_ext_call! (sqrtExt_ctEq $pl ⟨$pA, $pB, $dA, $dB, $bsA, $bsB⟩) => $c
    focus (dsimp only; exact $pf)
    dsimp only [ctEqPost]
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun $hc => ?_))

local macro "v5_bb " pl:ident " => " r:ident hr:ident : tactic =>
  `(tactic| (
    prog_ext_call! (sqrtExt_bb $pl) => $r
    try dsimp only [bbPost]
    refine pure_sepConj_elim_left fun $hr => ?_))

local macro "v5_fold_bytes " base:term:max off:num u0:ident u1:ident u2:ident u3:ident u4:ident : tactic =>
  `(tactic| (
    sep_rw [ptsTo_bytes8_at $base $off, ptsTo_bytes8_at $base ($off + 8),
      ptsTo_bytes8_at $base ($off + 16), ptsTo_bytes8_at $base ($off + 24),
      fe51_to_bytes_v5_fold_at $base $off $u0 $u1 $u2 $u3 $u4]))

local macro "sr_canon_vars " fe:ident r:ident hr:ident q:ident hq:ident
    u0:ident hu0:ident u1:ident hu1:ident u2:ident hu2:ident u3:ident hu3:ident u4:ident hu4:ident
    hr0:ident hr1:ident hr2:ident hr3:ident hr4:ident hqe:ident : tactic =>
  `(tactic| (
    obtain ⟨$r, $hr⟩ : ∃ x, fe51WeakReduce ($fe).l0 ($fe).l1 ($fe).l2 ($fe).l3 ($fe).l4 = x := ⟨_, rfl⟩
    obtain ⟨$q, $hq⟩ : ∃ x, fe51Quot $r = x := ⟨_, rfl⟩
    obtain ⟨$u0, $hu0⟩ : ∃ x, ($r).l0 + $q * 19#64 = x := ⟨_, rfl⟩
    obtain ⟨$u1, $hu1⟩ : ∃ x, ($r).l1 + ($u0 >>> 51) = x := ⟨_, rfl⟩
    obtain ⟨$u2, $hu2⟩ : ∃ x, ($r).l2 + ($u1 >>> 51) = x := ⟨_, rfl⟩
    obtain ⟨$u3, $hu3⟩ : ∃ x, ($r).l3 + ($u2 >>> 51) = x := ⟨_, rfl⟩
    obtain ⟨$u4, $hu4⟩ : ∃ x, ($r).l4 + ($u3 >>> 51) = x := ⟨_, rfl⟩
    have $hr0 : (($fe).l0 &&& 2251799813685247#64) + (($fe).l4 >>> 51) * 19#64 = ($r).l0 := by rw [← $hr]; rfl
    have $hr1 : (($fe).l1 &&& 2251799813685247#64) + ($fe).l0 >>> 51 = ($r).l1 := by rw [← $hr]; rfl
    have $hr2 : (($fe).l2 &&& 2251799813685247#64) + ($fe).l1 >>> 51 = ($r).l2 := by rw [← $hr]; rfl
    have $hr3 : (($fe).l3 &&& 2251799813685247#64) + ($fe).l2 >>> 51 = ($r).l3 := by rw [← $hr]; rfl
    have $hr4 : (($fe).l4 &&& 2251799813685247#64) + ($fe).l3 >>> 51 = ($r).l4 := by rw [← $hr]; rfl
    have $hqe : (($r).l4 + (($r).l3 + (($r).l2 + (($r).l1 + (($r).l0 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51) >>> 51 = $q := by
      rw [← $hq]; rfl))

private theorem fe51Sub_zero_limbs (x : Fe51) :
    let n := fe51Sub fe51Zero x
    (((36028797018963664#64 - x.l0) &&& 2251799813685247#64) + (36028797018963952#64 - x.l4) >>> 51 * 19#64 = n.l0) ∧
    (((36028797018963952#64 - x.l1) &&& 2251799813685247#64) + (36028797018963664#64 - x.l0) >>> 51 = n.l1) ∧
    (((36028797018963952#64 - x.l2) &&& 2251799813685247#64) + (36028797018963952#64 - x.l1) >>> 51 = n.l2) ∧
    (((36028797018963952#64 - x.l3) &&& 2251799813685247#64) + (36028797018963952#64 - x.l2) >>> 51 = n.l3) ∧
    (((36028797018963952#64 - x.l4) &&& 2251799813685247#64) + (36028797018963952#64 - x.l3) >>> 51 = n.l4) := by
  dsimp only [fe51Sub, fe51Zero, fe51WeakReduce]
  simp only [show (2251799813685247#64 : BitVec 64) = mask51 from rfl,
    show (36028797018963664#64 : BitVec 64) = bias16_0 from rfl,
    show (36028797018963952#64 : BitVec 64) = bias16_k from rfl, BitVec.zero_add, and_self]

private theorem progArch_symAddr_5 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    (progArch arm64V4Arch .erased sqrtProg (sqrtExt pl) { } (fun o _ => onExit o)).symAddr (sqrtExt pl) 5 =
      pl.atomAddr sqrtM1Atom.id := rfl

private theorem progArch_symAddr_7 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    (progArch arm64V4Arch .erased sqrtProg (sqrtExt pl) { } (fun o _ => onExit o)).symAddr (sqrtExt pl) 7 =
      pl.atomAddr cst16_off140Atom.id := rfl

private abbrev sqrtWpBlk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased sqrtProg (sqrtExt pl) { } (fun o _ => onExit o))
    .erased (sqrtExt pl) { } c25519Field51SqrtRatioI_l1 ab post post (fun o _ => onExit o) bid args

private theorem bupd_join_uninit {p : BitVec 64} {m n : Nat}
    {P Q : SepProp} (hP : P ⊢ |==> ptsToUninit p m)
    (hQ : Q ⊢ |==> ptsToUninit (p + BitVec.ofNat 64 m) n)
    (hmn : m + n ≤ 2 ^ 64 := by decide +kernel) :
    (P ∗ Q) ⊢ |==> ptsToUninit p (m + n) := by
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hP hQ) ?_
  rw [← AtomSep.ptsToUninit_add (addr := p) (m := m) (n := n) hmn]
  exact Entails.refl _

private theorem sqrtWpBlk_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {bid : BlockId} {args : List Val}
    [hAbs : BlockAbsorbsBupd c25519Field51SqrtRatioI_l1 bid false]
    {P Q : SepProp} (hU : P ⊢ |==> Q) (hC : Q ⊢ sqrtWpBlk onExit pl ab post bid args) :
    P ⊢ sqrtWpBlk onExit pl ab post bid args :=
  Entails.trans hU (Entails.trans (AtomSep.bupd_mono hC)
    (@instElimBupdWpBlockTermProg _ arm64V4Arch sqrtProg (sqrtExt pl) { }
      c25519Field51SqrtRatioI_l1 ab post post (fun o _ => onExit o) bid args _ hAbs).elim_bupd)

private theorem bv128_and_append (a1 a0 b1 b0 : BitVec 64) :
    (a1 ++ a0) &&& (b1 ++ b0) = (a1 &&& b1) ++ (a0 &&& b0) := by bv_solve

private theorem bupd_u64_uninit (p v : BitVec 64) :
    ptsTo p .full (AsmCore.leBytes64 v) ⊢ |==> ptsToUninit p 8 :=
  bupd_ptsTo_to_uninit p (AsmCore.leBytes64 v) 8 (leBytes64_len v)

private theorem bupd_u32_uninit (p : BitVec 64) (v : BitVec 32) :
    ptsTo p .full (AsmCore.leBytes32 v) ⊢ |==> ptsToUninit p 4 :=
  bupd_ptsTo_to_uninit p (AsmCore.leBytes32 v) 4 (leBytes32_len v)

private theorem bupd_u128_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (AsmCore.leBytes128 v) ⊢ |==> ptsToUninit p 16 :=
  bupd_ptsTo_to_uninit p (AsmCore.leBytes128 v) 16 (by simp [AsmCore.leBytes128])

private theorem bupd_uninit_self (p : BitVec 64) (n : Nat) :
    ptsToUninit p n ⊢ |==> ptsToUninit p n :=
  AtomSep.bupd_intro _

private theorem bupd_reclaim_228 (p : BitVec 64)
    (v8 v16 : BitVec 64) (v28 : BitVec 32)
    (v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 : BitVec 64)
    (v132 : BitVec 32)
    (v136 v144 v152 v160 v176 v192 v208 : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsTo (p + 8#64) .full (AsmCore.leBytes64 v8) ∗
     ptsTo (p + 16#64) .full (AsmCore.leBytes64 v16) ∗ ptsToUninit (p + 24#64) 4 ∗
     ptsTo (p + 28#64) .full (AsmCore.leBytes32 v28) ∗ ptsTo (p + 32#64) .full (AsmCore.leBytes64 v32) ∗
     ptsTo (p + 40#64) .full (AsmCore.leBytes64 v40) ∗ ptsTo (p + 48#64) .full (AsmCore.leBytes64 v48) ∗
     ptsTo (p + 56#64) .full (AsmCore.leBytes64 v56) ∗ ptsTo (p + 64#64) .full (AsmCore.leBytes64 v64) ∗
     ptsTo (p + 72#64) .full (AsmCore.leBytes64 v72) ∗ ptsTo (p + 80#64) .full (AsmCore.leBytes64 v80) ∗
     ptsTo (p + 88#64) .full (AsmCore.leBytes64 v88) ∗ ptsTo (p + 96#64) .full (AsmCore.leBytes64 v96) ∗
     ptsTo (p + 104#64) .full (AsmCore.leBytes64 v104) ∗ ptsTo (p + 112#64) .full (AsmCore.leBytes64 v112) ∗
     ptsTo (p + 120#64) .full (AsmCore.leBytes64 v120) ∗ ptsToUninit (p + 128#64) 4 ∗
     ptsTo (p + 132#64) .full (AsmCore.leBytes32 v132) ∗ ptsTo (p + 136#64) .full (AsmCore.leBytes64 v136) ∗
     ptsTo (p + 144#64) .full (AsmCore.leBytes64 v144) ∗ ptsTo (p + 152#64) .full (AsmCore.leBytes64 v152) ∗
     ptsTo (p + 160#64) .full (AsmCore.leBytes64 v160) ∗ ptsToUninit (p + 168#64) 8 ∗
     ptsTo (p + 176#64) .full (AsmCore.leBytes64 v176) ∗ ptsToUninit (p + 184#64) 8 ∗
     ptsTo (p + 192#64) .full (AsmCore.leBytes64 v192) ∗ ptsToUninit (p + 200#64) 8 ∗
     ptsTo (p + 208#64) .full (AsmCore.leBytes64 v208) ∗ ptsToUninit (p + 216#64) 8 ∗
     ptsToUninit (p + 224#64) 4) ⊢ |==> ptsToUninit p 228 := by
  have step : ∀ (off d : Nat) {A B : SepProp},
      (A ⊢ |==> ptsToUninit (p + BitVec.ofNat 64 off) d) →
      (B ⊢ |==> ptsToUninit (p + BitVec.ofNat 64 (off + d)) (228 - (off + d))) →
      off + d ≤ 228 →
      (A ∗ B) ⊢ |==> ptsToUninit (p + BitVec.ofNat 64 off) (228 - off) := fun off d A B hA hB hle => by
    have heq : p + BitVec.ofNat 64 (off + d) = p + BitVec.ofNat 64 off + BitVec.ofNat 64 d := by bv_omega
    rw [heq] at hB
    have hsum : d + (228 - (off + d)) = 228 - off := by omega
    rw [← hsum]
    exact bupd_join_uninit hA hB (by omega)
  have h0 : p = p + BitVec.ofNat 64 0 := by simp
  conv => rhs; rw [h0]; change |==> ptsToUninit (p + BitVec.ofNat 64 0) (228 - 0)
  refine step 0 8 (by rw [← h0]; exact bupd_uninit_self p 8) ?_ (by decide +kernel)
  refine step 8 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 16 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 24 4 (bupd_uninit_self _ 4) ?_ (by decide +kernel)
  refine step 28 4 (bupd_u32_uninit _ _) ?_ (by decide +kernel)
  refine step 32 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 40 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 48 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 56 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 64 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 72 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 80 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 88 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 96 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 104 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 112 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 120 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 128 4 (bupd_uninit_self _ 4) ?_ (by decide +kernel)
  refine step 132 4 (bupd_u32_uninit _ _) ?_ (by decide +kernel)
  refine step 136 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 144 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 152 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 160 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 168 8 (bupd_uninit_self _ 8) ?_ (by decide +kernel)
  refine step 176 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 184 8 (bupd_uninit_self _ 8) ?_ (by decide +kernel)
  refine step 192 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 200 8 (bupd_uninit_self _ 8) ?_ (by decide +kernel)
  refine step 208 8 (bupd_u64_uninit _ _) ?_ (by decide +kernel)
  refine step 216 8 (bupd_uninit_self _ 8) ?_ (by decide +kernel)
  exact bupd_uninit_self _ 4

private theorem sqrt_b1_to_b6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (a1 : BitVec 64) (dqU : Dfrac) (u check r0_sq : Fe51)
    (postBody : List Val → SepProp) (Frame : SepProp)
    (hab : (ab 0).toNat + 624 ≤ 2 ^ 64)
    (hro_bnd : (pl.atomAddr sqrtM1Atom.id).toNat + 40 ≤ 2 ^ 64)
    (hu_w : Fe51Wide u) (hu_bnd : a1.toNat + 40 ≤ 2 ^ 64)
    (hchk_t : Fe51Tight check)
    (hNext : ∀ (nu nui : Fe51) (c1 c2 : BitVec 64),
      Fe51Tight nu →
      fe51ToFp nu = VerifiedLibraries.Common.fpSub (fe51ToFp fe51Zero) (fe51ToFp u) →
      Fe51Tight nui →
      fe51ToFp nui = fpMul (fe51ToFp nu) (fe51ToFp fe51SqrtM1) →
      c1 = (if (fe51ToBytesPure check == natToLeBytes 32 (fe51ToFp u)) then 1#64 else 0#64) →
      c2 = (if (fe51ToBytesPure check == fe51ToBytesPure nu) then 1#64 else 0#64) →
      let cr := fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4
      let cq := fe51Quot cr
      let cu0 := cr.l0 + cq * 19#64
      let cu1 := cr.l1 + cu0 >>> 51
      (ptsTo (ab 0 + 440#64) .full (fe51Bytes check) ∗
       ptsTo a1 dqU (fe51Bytes u) ∗
       ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
       ptsToUninit (ab 0) 228 ∗
       ptsTo (ab 0 + 228#64) .full (AsmCore.leBytes32 (BitVec.truncate 32 c1)) ∗
       ptsTo (ab 0 + 480#64) .full (fe51Bytes nui) ∗
       ptsToUninit (ab 0 + 528#64) 40 ∗
       Frame) ⊢
      sqrtWpBlk onExit pl ab (fun rets => |==> postBody rets) 6
        [.int .w64 (ab 0 + 400#64), .int .w64 cr.l4, .int .w64 cr.l2, .int .w64 cu1,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 c2)), .int .w64 (ab 0 + 624#64),
         .int .w64 cr.l3, .int .w64 (cu0 >>> 8), .int .w64 cu0,
         .int .w64 (pl.atomAddr sqrtM1Atom.id), .int .w64 19#64, .int .w64 (cu0 >>> 16)]) :
    (ptsTo (ab 0 + 440#64) .full (fe51Bytes check) ∗
     ptsTo a1 dqU (fe51Bytes u) ∗
     ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
     ptsToUninit (ab 0) 228 ∗
     ptsToUninit (ab 0 + 228#64) 4 ∗
     ptsToUninit (ab 0 + 480#64) 40 ∗
     ptsTo (ab 0 + 528#64) .full (fe51Bytes r0_sq) ∗
     Frame) ⊢
    sqrtWpBlk onExit pl ab (fun rets => |==> postBody rets) 1
      [.int .w64 check.l4, .int .w64 check.l0, .int .w64 check.l1,
       .int .w64 a1, .int .w64 (ab 0 + 624#64)] := by
  sep_rw [fe51_cells_at (ab 0) 440 .full check]
  prog_alloca_split (ab 0) into
    [8, 8, 8, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4]
  prog_alloca_split (ab 0 + 480#64) into
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps_block 256
  sr_canon_vars check cr hcr_def cq hcq_def cu0 hcu0_def cu1 hcu1_def cu2 hcu2_def cu3 hcu3_def cu4 hcu4_def
    hcr0 hcr1 hcr2 hcr3 hcr4 hcq
  simp only [zext64_trunc32_ushr51, hcr0, hcr1, hcr2, hcr3, hcr4]
  simp only [hcq, hcu0_def, hcu1_def, hcu2_def, hcu3_def, hcu4_def]
  prog_enter
  prog_steps_block 256
  simp only [val_encodeLE_w8, val_encodeLE_w64, val_encodeLE_w32, trunc8_zext64_32]
  v5_fold_bytes (ab 0) 480 cu0 cu1 cu2 cu3 cu4
  have hchk_bytes_eq : packLimbs51ToBytes32
      ⟨cu0 &&& mask51, cu1 &&& mask51, cu2 &&& mask51, cu3 &&& mask51, cu4 &&& mask51⟩ =
      fe51ToBytesPure check := by
    rw [← hcu4_def, ← hcu3_def, ← hcu2_def, ← hcu1_def, ← hcu0_def, ← hcq_def, ← hcr_def]; rfl
  rw [hchk_bytes_eq]
  refine v5_bupd_step (hAbs := instElimBupdWpOpsProgCall arm64V4Arch sqrtProg (sqrtExt pl) { } ab
      (fun o _ => onExit o) 3 3 _ _ _ _)
    (fe51_reclaim (ab 0 + 528#64) r0_sq) (by sep_frame; exact Entails.refl _) ?_
  prog_alloca_split (ab 0 + 528#64) into [32, 8]
  v5_toBytes pl (ab 0 + 528#64) a1 dqU u by
    ⟨rfl, rfl, hu_w, ab_slot_bnd hab (off := 528) (sz := 32), hu_bnd⟩
  prog_steps_block
  have hchk_len : (fe51ToBytesPure check).length = 32 := by
    rw [fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide, len_natToLeBytes32]
  v5_ctEq pl (ab 0 + 480#64) (ab 0 + 528#64) .full .full
      (fe51ToBytesPure check) (natToLeBytes 32 (fe51ToFp u)) => c1 hc1_eq by
    ⟨rfl, rfl, hchk_len, len_natToLeBytes32 _,
     ab_slot_bnd hab (off := 480) (sz := 32), ab_slot_bnd hab (off := 528) (sz := 32)⟩
  v5_bupd (bupd_ptsTo_to_uninit (ab 0 + 480#64) (fe51ToBytesPure check) 32 hchk_len)
  v5_bupd (bupd_ptsTo_to_uninit (ab 0 + 528#64) (natToLeBytes 32 (fe51ToFp u)) 32 (len_natToLeBytes32 _))
  prog_alloca_split (ab 0 + 480#64) into
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  prog_alloca_split (ab 0 + 528#64) into
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [ptsTo_fe51Bytes_eq a1 dqU u]; dsimp only [Field51Base.fe51PtsTo]
  prog_steps_block 256
  prog_enter
  prog_steps_block 256
  obtain ⟨nu, hnu_def⟩ : ∃ x, fe51Sub fe51Zero u = x := ⟨_, rfl⟩
  have hzero_w : Fe51Wide fe51Zero := ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  have ⟨hnu_t, hnu_fp⟩ := hnu_def ▸ fe51Sub_props (a := fe51Zero) (b := u) hzero_w hu_w
  sr_canon_vars nu nr hnr_def nq hnq_def nu0 hnu0_def nu1 hnu1_def nu2 hnu2_def nu3 hnu3_def nu4 hnu4_def
    hnr0 hnr1 hnr2 hnr3 hnr4 hnq
  have ⟨hnu_l0, hnu_l1, hnu_l2, hnu_l3, hnu_l4⟩ := hnu_def ▸ fe51Sub_zero_limbs u
  simp only [zext64_trunc32_ushr51, hnu_l0, hnu_l1, hnu_l2, hnu_l3, hnu_l4]
  prog_enter
  prog_steps_block 256
  simp only [zext64_trunc32_ushr51, hnr0, hnr1, hnr2, hnr3, hnr4]
  simp only [hnq, hnu0_def, hnu1_def, hnu2_def, hnu3_def, hnu4_def]
  prog_enter
  prog_steps_block 256
  simp only [val_encodeLE_w8, trunc8_zext64_32]
  v5_fold_bytes (ab 0) 528 nu0 nu1 nu2 nu3 nu4
  v5_fold_bytes (ab 0) 480 cu0 cu1 cu2 cu3 cu4
  have hnu_bytes_eq : packLimbs51ToBytes32
      ⟨nu0 &&& mask51, nu1 &&& mask51, nu2 &&& mask51, nu3 &&& mask51, nu4 &&& mask51⟩ =
      fe51ToBytesPure nu := by
    rw [← hnu4_def, ← hnu3_def, ← hnu2_def, ← hnu1_def, ← hnu0_def, ← hnq_def, ← hnr_def]; rfl
  rw [hchk_bytes_eq, hnu_bytes_eq]
  have hnu_len : (fe51ToBytesPure nu).length = 32 := by
    rw [fe51ToBytesPure_eq_natToLeBytes hnu_t.toWide, len_natToLeBytes32]
  v5_ctEq pl (ab 0 + 480#64) (ab 0 + 528#64) .full .full
      (fe51ToBytesPure check) (fe51ToBytesPure nu) => c2 hc2_eq by
    ⟨rfl, rfl, hchk_len, hnu_len,
     ab_slot_bnd hab (off := 480) (sz := 32), ab_slot_bnd hab (off := 528) (sz := 32)⟩
  v5_bupd (bupd_ptsTo_to_uninit (ab 0 + 480#64) (fe51ToBytesPure check) 32 hchk_len)
  v5_bupd (bupd_ptsTo_to_uninit (ab 0 + 528#64) (fe51ToBytesPure nu) 32 hnu_len)
  sep_rw [← @AtomSep.ptsToUninit_add (ab 0 + 480#64) 32 8 (by decide +kernel)]
  prog_alloca_split (ab 0 + 528#64) into [8, 8, 8, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block 256
  simp only [val_encodeLE_w64, progArch_symAddr_5]
  sep_rw [← fe51_cells_at (ab 0) 528 .full nu]
  v5_mul pl (ab 0 + 480#64) (ab 0 + 528#64) (pl.atomAddr sqrtM1Atom.id) .full .discarded nu fe51SqrtM1 => nui hnui_t hnui_fp by
    ⟨rfl, rfl, rfl, hnu_t.toWide, fe51SqrtM1_tight.toWide,
     ab_slot_bnd hab (off := 480) (sz := 40), ab_slot_bnd hab (off := 528) (sz := 40), hro_bnd⟩
  prog_steps_block 256
  simp only [zext64_trunc32_ushr51, hcr0, hcr1, hcr2, hcr3, hcr4]
  simp only [hcq, hcu0_def, hcu1_def]
  sep_rw [← fe51_cells_at (ab 0) 440 .full check]
  have huf : (ptsToU64 a1 dqU u.l0 ∗ ptsToU64 (a1 + 8#64) dqU u.l1 ∗
      ptsToU64 (a1 + 16#64) dqU u.l2 ∗ ptsToU64 (a1 + 24#64) dqU u.l3 ∗
      ptsToU64 (a1 + 32#64) dqU u.l4) = ptsTo a1 dqU (fe51Bytes u) :=
    (ptsTo_fe51Bytes_eq a1 dqU u).symm
  sep_rw [huf]
  have hcont := hNext nu nui c1 c2 hnu_t hnu_fp hnui_t hnui_fp hc1_eq hc2_eq
  dsimp only [] at hcont
  rw [hcr_def, hcq_def, hcu0_def, hcu1_def] at hcont
  have : BlockAbsorbsBupd c25519Field51SqrtRatioI_l1 6 false := ⟨by decide +kernel⟩
  refine sqrtWpBlk_bupd (Q :=
      ptsTo (ab 0 + 440#64) .full (fe51Bytes check) ∗
      ptsTo a1 dqU (fe51Bytes u) ∗
      ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
      ptsToUninit (ab 0) 228 ∗
      ptsTo (ab 0 + 228#64) .full (AsmCore.leBytes32 (BitVec.truncate 32 c1)) ∗
      ptsTo (ab 0 + 480#64) .full (fe51Bytes nui) ∗
      ptsToUninit (ab 0 + 528#64) 40 ∗
      Frame) ?_ hcont
  have h228 := bupd_reclaim_228 (ab 0)
    (cu4 >>> 12) (cu4 >>> 4)
    (BitVec.truncate 32 (cu3 >>> 47 &&& 15#64) ||| BitVec.truncate 32 cu4 <<< 4)
    (cu1 >>> 13) (cu1 >>> 21) (cu3 >>> 39) (cu3 >>> 23) (cu3 >>> 15) (cu3 >>> 31)
    (cu1 >>> 5) (cu0 >>> 40) (cu3 >>> 7) (cu0 >>> 24) (cu0 >>> 16) (cu2 >>> 18)
    (BitVec.truncate 32 (cu2 >>> 50 &&& 1#64) ||| BitVec.truncate 32 cu3 <<< 1)
    (cu2 >>> 10) (cu2 >>> 26) (cu2 >>> 34) (cu0 >>> 32) (cu2 >>> 42) (cu2 >>> 2) (cu0 >>> 8)
  have hPair := ProofLib.Arm64.V5.bupd_pair h228 (fe51_reclaim (ab 0 + 528#64) nu)
  have hDedup : (ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
      ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1)) ⊢
      |==> ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) :=
    Entails.trans (Entails.of_eq (pers_dup _).symm) (AtomSep.bupd_intro _)
  have hPair3 := ProofLib.Arm64.V5.bupd_pair hPair hDedup
  let F :=
    ptsTo (ab 0 + 440#64) .full (fe51Bytes check) ∗
    ptsTo a1 dqU (fe51Bytes u) ∗
    ptsTo (ab 0 + 228#64) .full (AsmCore.leBytes32 (BitVec.truncate 32 c1)) ∗
    ptsTo (ab 0 + 480#64) .full (fe51Bytes nui) ∗
    Frame
  refine Entails.trans (show _ ⊢ _ ∗ F by dsimp only [F]; sep_perm)
    (Entails.trans (sepConj_mono_left F hPair3)
      (Entails.trans (AtomSep.bupd_frame_r _ F) (AtomSep.bupd_mono (by dsimp only [F]; sep_perm))))

private theorem mapSimdLanes_dup64 (x : BitVec 64) :
    AsmCore.mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& (1#128 <<< 64 - 1#128)) = x ++ x := by
  rw [AtomSep.mapSimdLanes_true_64]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil]
  bv_solve

private theorem wpOps_isaRaw_umov_d1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased sqrtProg (sqrtExt pl) { } (fun o _ => onExit o))
      .erased (sqrtExt pl) { } ab (fun o _ => onExit o) rest (.int .w64 (vn.extractLsb' 64 64) :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased sqrtProg (sqrtExt pl) { } (fun o _ => onExit o))
      .erased (sqrtExt pl) { } ab (fun o _ => onExit o) (.isaRaw 5511 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpOps_isaRaw_umov true false 24#5 7#4 rfl hIns ?_
  have heq : (AsmCore.getSimdLane vn (simdInsDupEsize 24#5) (simdInsDupDstIdx 24#5)).truncate 64 =
      vn.extractLsb' 64 64 := by
    dsimp only [AsmCore.getSimdLane, simdInsDupEsize, simdInsDupDstIdx]
    bv_solve
  simpa [heq] using hCont

private theorem v5_bsl_sel_bool (b : Bool) (a c : BitVec 128) :
    (((a ^^^ c) &&& ((0#64 - (if b then 1#64 else 0#64)) ++ (0#64 - (if b then 1#64 else 0#64)))) ^^^ c) =
      if b then a else c := by
  cases b <;> bv_solve

private theorem v5_bif_sel_bool (b : Bool) (a c : BitVec 128) :
    (a ^^^ ((a ^^^ c) &&& ~~~((0#64 - (if b then 1#64 else 0#64)) ++ (0#64 - (if b then 1#64 else 0#64))))) =
      if b then a else c := by
  cases b <;> bv_solve

private theorem bool_or_bv64 (a b : Bool) :
    ((BitVec.truncate 32 (if a then 1#64 else 0#64) |||
      BitVec.truncate 32 (if b then 1#64 else 0#64)).zeroExtend 64) =
    if (a || b) then 1#64 else 0#64 := by cases a <;> cases b <;> decide +kernel

private theorem zext32_bool_bv64 (b : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if b then 1#64 else 0#64)) =
    if b then 1#64 else 0#64 := by cases b <;> decide +kernel

private theorem zext8_bool_bv64 (b : Bool) :
    ((if b then 1#64 else 0#64).truncate 8).zeroExtend 64 = if b then 1#64 else 0#64 := by
  cases b <;> decide +kernel

private theorem ite_apply {α β : Type} (b : Bool) (x y : α) (f : α → β) :
    (if b then f x else f y) = f (if b then x else y) := by cases b <;> rfl

private theorem ite_fe51_tight (b : Bool) {x y : Fe51} (hx : Fe51Tight x) (hy : Fe51Tight y) :
    Fe51Tight (if b then x else y) := by cases b <;> assumption

private theorem fpSub_zero_eq_fpNeg (x : Nat) (hx : x < p25519) :
    VerifiedLibraries.Common.fpSub 0 x = fpNeg x := by
  unfold VerifiedLibraries.Common.fpSub fpNeg p25519 at *; simp [Nat.mod_eq_of_lt hx]

private theorem sqrt_post_of_chain {u v v2 v3 v6 v7 uv3 uv7 t250 t252 p58 r0 r0_sq check nu nui r1 r_sel r_neg r_final : Fe51}
    {b1 b2 b3 : Bool}
    (hchk_t : Fe51Tight check) (hnu_t : Fe51Tight nu) (hnui_t : Fe51Tight nui)
    (hv2_fp : fe51ToFp v2 = iterFpSq 1 (fe51ToFp v)) (hv3_fp : fe51ToFp v3 = fpMul (fe51ToFp v2) (fe51ToFp v))
    (hv6_fp : fe51ToFp v6 = iterFpSq 1 (fe51ToFp v3)) (hv7_fp : fe51ToFp v7 = fpMul (fe51ToFp v6) (fe51ToFp v))
    (huv3_fp : fe51ToFp uv3 = fpMul (fe51ToFp u) (fe51ToFp v3)) (huv7_fp : fe51ToFp uv7 = fpMul (fe51ToFp u) (fe51ToFp v7))
    (ht250_fp : fe51ToFp t250 = fpPow (fe51ToFp uv7) (2 ^ 250 - 1))
    (ht252_fp : fe51ToFp t252 = iterFpSq 2 (fe51ToFp t250)) (hp58_fp : fe51ToFp p58 = fpMul (fe51ToFp uv7) (fe51ToFp t252))
    (hr0_fp : fe51ToFp r0 = fpMul (fe51ToFp uv3) (fe51ToFp p58)) (hr0_sq_fp : fe51ToFp r0_sq = iterFpSq 1 (fe51ToFp r0))
    (hchk_fp : fe51ToFp check = fpMul (fe51ToFp v) (fe51ToFp r0_sq))
    (hnu_fp : fe51ToFp nu = VerifiedLibraries.Common.fpSub (fe51ToFp fe51Zero) (fe51ToFp u))
    (hnui_fp : fe51ToFp nui = fpMul (fe51ToFp nu) (fe51ToFp fe51SqrtM1))
    (hr1_fp : fe51ToFp r1 = fpMul (fe51ToFp fe51SqrtM1) (fe51ToFp r0))
    (hb1_def : (fe51ToBytesPure check == natToLeBytes 32 (fe51ToFp u)) = b1)
    (hb2_def : (fe51ToBytesPure check == fe51ToBytesPure nu) = b2)
    (hb3_def : (fe51ToBytesPure check == fe51ToBytesPure nui) = b3)
    (hrsel_def : (if (b3 || b2) then r1 else r0) = r_sel)
    (hr_neg_fp : fe51ToFp r_neg = VerifiedLibraries.Common.fpSub (fe51ToFp fe51Zero) (fe51ToFp r_sel))
    (hrfin_def : (if (fe51ToFp r_sel % 2 == 1) then r_neg else r_sel) = r_final) :
    SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (b2 || b1) (fe51ToFp r_final) := by
  have hp := sqrt_ratio_i_pure_spec (fe51ToFp_lt u) (fe51ToFp_lt v)
  have hnu_eq : fe51ToFp nu = fpNeg (fe51ToFp u) := by
    rw [hnu_fp, fe51ToFp_zero]; exact fpSub_zero_eq_fpNeg _ (fe51ToFp_lt u)
  have hrneg_eq : fe51ToFp r_neg = fpNeg (fe51ToFp r_sel) := by
    rw [hr_neg_fp, fe51ToFp_zero]; exact fpSub_zero_eq_fpNeg _ (fe51ToFp_lt r_sel)
  have hp58_eq := p58_chain_eq _ _ _ _ ht250_fp ht252_fp hp58_fp
  dsimp only at hp
  rw [← hrfin_def, ← ite_apply _ r_neg r_sel fe51ToFp, hrneg_eq,
      ← hrsel_def, ← ite_apply _ r1 r0 fe51ToFp, hr1_fp, fe51ToFp_sqrtM1,
      ← hb1_def, ← hb2_def, ← hb3_def,
      fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide, fe51ToBytesPure_eq_natToLeBytes hnu_t.toWide,
      fe51ToBytesPure_eq_natToLeBytes hnui_t.toWide, hnui_fp, hnu_eq, fe51ToFp_sqrtM1,
      hchk_fp, hr0_sq_fp, hr0_fp, huv3_fp, hp58_eq, huv7_fp, hv7_fp, hv6_fp, hv3_fp, hv2_fp,
      iterFpSq_one, iterFpSq_one, iterFpSq_one]
  exact hp

private theorem bv128_trunc64_append (hi lo : BitVec 64) :
    BitVec.truncate 64 (hi ++ lo) = lo := by bv_solve

private theorem val_encodeLE_w128 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = AsmCore.leBytes128 v := rfl

private theorem adrp_add_self (a : BitVec 64) :
    (a &&& 18446744073709547520#64) + (a &&& 4095#64) = a := by bv_solve

private theorem is_neg_bit_zext (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 x &&& 1#32) = x &&& 1#64 := by bv_solve

private theorem and_ff_bool_bv64 (b : Bool) :
    ((if b then 1#64 else 0#64) &&& 255#64) = if b then 1#64 else 0#64 := by cases b <;> decide +kernel

private theorem trunc8_bool_bv64 (b : Bool) :
    BitVec.truncate 8 (if b = true then 1#64 else 0#64) = if b = true then 1#8 else 0#8 := by
  cases b <;> decide +kernel

private theorem trunc8_zext64_8 (x : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x) = x := by bv_solve

private theorem bv64_sel_bool (b : Bool) (x y : BitVec 64) :
    ((x &&& (0#64 - (if b then 1#64 else 0#64))) ||| (y &&& ((if b then 1#64 else 0#64) - 1#64))) =
    if b then x else y := by cases b <;> bv_solve

private theorem bias1_0_lit_eq :
    bvInsertBits 48 16 (18446744073709551312#64) (7#64) = 0x0007fffffffffed0#64 := by decide +kernel

private theorem fe51Sub_zero_bias1 (x : Fe51) :
    let n := fe51Sub fe51Zero x
    (((0x0007fffffffffed0#64 - x.l0) &&& 2251799813685247#64) + (bias16_k - x.l4) >>> 51 * 19#64 = n.l0) ∧
    (((0x0007fffffffffff0#64 - x.l1) &&& 2251799813685247#64) + (bias16_0 - x.l0) >>> 51 = n.l1) ∧
    (((0x0007fffffffffff0#64 - x.l2) &&& 2251799813685247#64) + (bias16_k - x.l1) >>> 51 = n.l2) ∧
    (((0x0007fffffffffff0#64 - x.l3) &&& 2251799813685247#64) + (bias16_k - x.l2) >>> 51 = n.l3) ∧
    (((0x0007fffffffffff0#64 - x.l4) &&& 2251799813685247#64) + (bias16_k - x.l3) >>> 51 = n.l4) := by
  dsimp only [fe51Sub, fe51Zero, fe51WeakReduce]
  simp only [show (2251799813685247#64 : BitVec 64) = mask51 from rfl,
    sub_bias1_0_and_mask51, sub_bias1_k_and_mask51, BitVec.zero_add, and_self]

private theorem zipSimdLanes_sub_2d (a1 a0 b1 b0 : BitVec 64) :
    AsmCore.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun x y => x - y) = (a1 - b1) ++ (a0 - b0) := by
  rw [AtomSep.zipSimdLanes_true_64]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil]
  bv_solve

private theorem wpOps_isaRaw_sub2d {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a1 a0 b1 b0 : BitVec 64}
    (hIns : envGetList env argVars = [.v128 (a1 ++ a0), .v128 (b1 ++ b0)])
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased sqrtProg (sqrtExt pl) { } (fun o _ => onExit o))
      .erased (sqrtExt pl) { } ab (fun o _ => onExit o) rest (.v128 ((a1 - b1) ++ (a0 - b0)) :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased sqrtProg (sqrtExt pl) { } (fun o _ => onExit o))
      .erased (sqrtExt pl) { } ab (fun o _ => onExit o) (.isaRaw 1008 argVars :: rest) env k := by
  have hEv : arm64RawSimdEval 1008 [.v128 (a1 ++ a0), .v128 (b1 ++ b0)] =
      some [.v128 ((a1 - b1) ++ (a0 - b0))] := by
    rw [← arm64RawSimdRel_iff_eval 1008 _ _ (by decide +kernel)]
    change arm64RawSimdRel (SimdRawKey.threeSame true true 3#2 16#5).toRawId _ _
    rw [arm64RawSimdRel_threeSame true true 3#2 16#5 rfl rfl rfl]
    refine ⟨a1 ++ a0, b1 ++ b0, (a1 - b1) ++ (a0 - b0), rfl, ?_, rfl⟩
    change some (AsmCore.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a - b)) =
      some ((a1 - b1) ++ (a0 - b0))
    congr 1
    exact zipSimdLanes_sub_2d a1 a0 b1 b0
  exact ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (by decide +kernel) (by decide +kernel)
    rfl hIns hEv hCont

private theorem wpOps_isaRaw_usra2d_51 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {d1 d0 n1 n0 : BitVec 64}
    (hIns : envGetList env argVars = [.v128 (d1 ++ d0), .v128 (n1 ++ n0)])
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased sqrtProg (sqrtExt pl) { } (fun o _ => onExit o))
      .erased (sqrtExt pl) { } ab (fun o _ => onExit o) rest
      (.v128 ((d1 + (n1 >>> 51)) ++ (d0 + (n0 >>> 51))) :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased sqrtProg (sqrtExt pl) { } (fun o _ => onExit o))
      .erased (sqrtExt pl) { } ab (fun o _ => onExit o) (.isaRaw 31138 argVars :: rest) env k := by
  have hEv : arm64RawSimdEval 31138 [.v128 (d1 ++ d0), .v128 (n1 ++ n0)] =
      some [.v128 ((d1 + (n1 >>> 51)) ++ (d0 + (n0 >>> 51)))] := by
    rw [← arm64RawSimdRel_iff_eval 31138 _ _ (by decide +kernel)]
    change arm64RawSimdRel (SimdRawKey.immShift true true 9#4 5#3 2#5).toRawId _ _
    rw [arm64RawSimdRel_immShift_readsRd_iff (q := true) (op := true) (immh := 9#4) (immb := 5#3) (opc := 2#5)
      rfl rfl]
    refine ⟨(d1 + (n1 >>> 51)) ++ (d0 + (n0 >>> 51)), ?_, rfl⟩
    change (AsmCore.evalSimdImmShiftNonZeroExt true true 9#4 5#3 2#5 (d1 ++ d0) (n1 ++ n0)).toOption =
      some ((d1 + (n1 >>> 51)) ++ (d0 + (n0 >>> 51)))
    have hz : AsmCore.evalSimdImmShiftNonZeroExt true true 9#4 5#3 2#5 (d1 ++ d0) (n1 ++ n0) =
        .ok (AsmCore.zipSimdLanes true 64 (n1 ++ n0) (d1 ++ d0)
          (fun lane acc => acc + AsmCore.intToSimdLane 64 (AsmCore.aslRShr (AsmCore.simdLaneUInt 64 lane) 51 false))) := rfl
    rw [hz]
    change some _ = some _
    congr 1
    rw [AtomSep.zipSimdLanes_usra_2d]
    have hv : ∀ v : BitVec 128, v = AtomSep.Pure.lane64 v 1 ++ AtomSep.Pure.lane64 v 0 := fun v => by
      dsimp only [AtomSep.Pure.lane64]; bv_solve
    have h0 : AtomSep.Pure.lane64 (d1 ++ d0) 0 = d0 := by dsimp [AtomSep.Pure.lane64]; bv_solve
    have h1 : AtomSep.Pure.lane64 (d1 ++ d0) 1 = d1 := by dsimp [AtomSep.Pure.lane64]; bv_solve
    have h2 : AtomSep.Pure.lane64 (n1 ++ n0) 0 = n0 := by dsimp [AtomSep.Pure.lane64]; bv_solve
    have h3 : AtomSep.Pure.lane64 (n1 ++ n0) 1 = n1 := by dsimp [AtomSep.Pure.lane64]; bv_solve
    rw [hv (AtomSep.Pure.simdUsra64 (d1 ++ d0) (n1 ++ n0) 51),
      AtomSep.Pure.lane64_simdUsra64 _ _ _ (by decide +kernel),
      AtomSep.Pure.lane64_simdUsra64 _ _ _ (by decide +kernel), h0, h1, h2, h3]
  exact ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (by decide +kernel) (by decide +kernel)
    rfl hIns hEv hCont

private theorem sqrt_b6_to_b9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (check nui r0 : Fe51) (b2 : Bool)
    (postBody : List Val → SepProp) (Frame : SepProp)
    (hab : (ab 0).toNat + 624 ≤ 2 ^ 64)
    (hro_bnd : (pl.atomAddr sqrtM1Atom.id).toNat + 40 ≤ 2 ^ 64)
    (hchk_t : Fe51Tight check) (hnui_t : Fe51Tight nui) (hr0_t : Fe51Tight r0)
    (hNext : ∀ (r1 r_sel : Fe51) (b3 : Bool),
      Fe51Tight r1 →
      fe51ToFp r1 = fpMul (fe51ToFp fe51SqrtM1) (fe51ToFp r0) →
      (fe51ToBytesPure check == fe51ToBytesPure nui) = b3 →
      (if (b3 || b2) then r1 else r0) = r_sel →
      (ptsTo (ab 0 + 320#64) .full (fe51Bytes r0) ∗
       ptsTo (ab 0 + 528#64) .full (fe51Bytes r1) ∗
       ptsToU128 (ab 0 + 208#64) .full (r_sel.l1 ++ r_sel.l0) ∗
       ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
       ptsToUninit (ab 0 + 360#64) 40 ∗
       ptsToUninit (ab 0 + 400#64) 40 ∗
       ptsToUninit (ab 0 + 480#64) 40 ∗
       Frame) ⊢
      sqrtWpBlk onExit pl ab (fun rets => |==> postBody rets) 9
        [.int .w64 (r_sel.l4 >>> 51), .int .w64 (if b2 then 1#64 else 0#64),
         .int .w64 r_sel.l3, .int .w64 r_sel.l0, .int .w64 r_sel.l4, .int .w64 19#64,
         .v128 ((0#64 - (if (b3 || b2) then 1#64 else 0#64)) ++ (0#64 - (if (b3 || b2) then 1#64 else 0#64))),
         .v128 (r_sel.l2 ++ r_sel.l1), .v128 (r1.l3 ++ r1.l2), .v128 (r_sel.l4 ++ r_sel.l3)]) :
    let cr := fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4
    let cq := fe51Quot cr
    let cu0 := cr.l0 + cq * 19#64
    let cu1 := cr.l1 + cu0 >>> 51
    (ptsTo (ab 0 + 480#64) .full (fe51Bytes nui) ∗
     ptsTo (ab 0 + 320#64) .full (fe51Bytes r0) ∗
     ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
     ptsToUninit (ab 0 + 208#64) 16 ∗
     ptsToUninit (ab 0 + 360#64) 40 ∗
     ptsToUninit (ab 0 + 400#64) 40 ∗
     ptsToUninit (ab 0 + 528#64) 40 ∗
     Frame) ⊢
    sqrtWpBlk onExit pl ab (fun rets => |==> postBody rets) 6
      [.int .w64 (ab 0 + 400#64), .int .w64 cr.l4, .int .w64 cr.l2, .int .w64 cu1,
       .int .w64 (if b2 then 1#64 else 0#64), .int .w64 (ab 0 + 624#64),
       .int .w64 cr.l3, .int .w64 (cu0 >>> 8), .int .w64 cu0,
       .int .w64 (pl.atomAddr sqrtM1Atom.id), .int .w64 19#64, .int .w64 (cu0 >>> 16)] := by
  dsimp only []
  obtain ⟨cr, hcr_def⟩ : ∃ x, fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4 = x := ⟨_, rfl⟩
  obtain ⟨cq, hcq_def⟩ : ∃ x, fe51Quot cr = x := ⟨_, rfl⟩
  obtain ⟨cu0, hcu0_def⟩ : ∃ x, cr.l0 + cq * 19#64 = x := ⟨_, rfl⟩
  obtain ⟨cu1, hcu1_def⟩ : ∃ x, cr.l1 + cu0 >>> 51 = x := ⟨_, rfl⟩
  obtain ⟨cu2, hcu2_def⟩ : ∃ x, cr.l2 + cu1 >>> 51 = x := ⟨_, rfl⟩
  obtain ⟨cu3, hcu3_def⟩ : ∃ x, cr.l3 + cu2 >>> 51 = x := ⟨_, rfl⟩
  obtain ⟨cu4, hcu4_def⟩ : ∃ x, cr.l4 + cu3 >>> 51 = x := ⟨_, rfl⟩
  rw [hcr_def, hcq_def, hcu0_def, hcu1_def]
  sep_rw [fe51_cells_at (ab 0) 480 .full nui]
  prog_alloca_split (ab 0 + 360#64) into
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1, 8]
  prog_alloca_split (ab 0 + 400#64) into
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps_block 256
  sr_canon_vars nui nir hnir_def niq hniq_def niu0 hniu0_def niu1 hniu1_def niu2 hniu2_def niu3 hniu3_def niu4 hniu4_def
    hnir0 hnir1 hnir2 hnir3 hnir4 hniq
  simp only [zext64_trunc32_ushr51, hnir0, hnir1, hnir2, hnir3, hcu2_def, hcu3_def]
  prog_enter
  prog_steps_block 256
  simp only [zext64_trunc32_ushr51, hnir4, hcu4_def]
  simp only [hniq, hniu0_def, hniu1_def, hniu2_def, hniu3_def, hniu4_def]
  prog_enter
  prog_steps_block 256
  simp only [val_encodeLE_w8, trunc8_zext64_32]
  v5_fold_bytes (ab 0) 400 niu0 niu1 niu2 niu3 niu4
  v5_fold_bytes (ab 0) 360 cu0 cu1 cu2 cu3 cu4
  have hchk_bytes_eq : packLimbs51ToBytes32
      ⟨cu0 &&& mask51, cu1 &&& mask51, cu2 &&& mask51, cu3 &&& mask51, cu4 &&& mask51⟩ =
      fe51ToBytesPure check := by
    rw [← hcu4_def, ← hcu3_def, ← hcu2_def, ← hcu1_def, ← hcu0_def, ← hcq_def, ← hcr_def]; rfl
  have hnui_bytes_eq : packLimbs51ToBytes32
      ⟨niu0 &&& mask51, niu1 &&& mask51, niu2 &&& mask51, niu3 &&& mask51, niu4 &&& mask51⟩ =
      fe51ToBytesPure nui := by
    rw [← hniu4_def, ← hniu3_def, ← hniu2_def, ← hniu1_def, ← hniu0_def, ← hniq_def, ← hnir_def]; rfl
  rw [hchk_bytes_eq, hnui_bytes_eq]
  have hchk_len : (fe51ToBytesPure check).length = 32 := by
    rw [fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide, len_natToLeBytes32]
  have hnui_len : (fe51ToBytesPure nui).length = 32 := by
    rw [fe51ToBytesPure_eq_natToLeBytes hnui_t.toWide, len_natToLeBytes32]
  v5_ctEq pl (ab 0 + 360#64) (ab 0 + 400#64) .full .full
      (fe51ToBytesPure check) (fe51ToBytesPure nui) => c3 hc3_eq by
    ⟨rfl, rfl, hchk_len, hnui_len,
     ab_slot_bnd hab (off := 360) (sz := 32), ab_slot_bnd hab (off := 400) (sz := 32)⟩
  sep_rw [← fe51_cells_at (ab 0) 480 .full nui]
  v5_bupd (bupd_ptsTo_to_uninit (ab 0 + 360#64) (fe51ToBytesPure check) 32 hchk_len)
  v5_bupd (bupd_ptsTo_to_uninit (ab 0 + 400#64) (fe51ToBytesPure nui) 32 hnui_len)
  v5_bupd (fe51_reclaim (ab 0 + 480#64) nui)
  have h360_add : ab 0 + 392#64 = ab 0 + 360#64 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h400_add : ab 0 + 432#64 = ab 0 + 400#64 + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [h360_add, h400_add]
  sep_rw [← @AtomSep.ptsToUninit_add (ab 0 + 360#64) 32 8 (by decide +kernel),
          ← @AtomSep.ptsToUninit_add (ab 0 + 400#64) 32 8 (by decide +kernel)]
  prog_steps_block 256
  v5_mul pl (ab 0 + 528#64) (pl.atomAddr sqrtM1Atom.id) (ab 0 + 320#64) .discarded .full fe51SqrtM1 r0 => r1 hr1_t hr1_fp by
    ⟨rfl, rfl, rfl, fe51SqrtM1_tight.toWide, hr0_t.toWide,
     ab_slot_bnd hab (off := 528) (sz := 40), hro_bnd, ab_slot_bnd hab (off := 320) (sz := 40)⟩
  prog_steps_block 256
  v5_bb pl => rotMask hrot_eq
  sep_rw [fe51Bytes_ptsTo16_hi_raw (ab 0 + 320#64) .full r0,
          fe51Bytes_ptsTo16_hi_raw (ab 0 + 528#64) .full r1]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block 11
  sep_rw [← fe51Bytes_ptsTo16_hi_raw (ab 0 + 320#64) .full r0,
          ← fe51Bytes_ptsTo16_hi_raw (ab 0 + 528#64) .full r1,
          fe51Bytes_ptsTo16_raw (ab 0 + 320#64) .full r0,
          fe51Bytes_ptsTo16_raw (ab 0 + 528#64) .full r1]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block 8
  apply wpOps_isaRaw_umov_d1; · rfl
  prog_steps_block 10
  sep_rw [← fe51Bytes_ptsTo16_at (ab 0) 320 .full r0,
          ← fe51Bytes_ptsTo16_at (ab 0) 528 .full r1]
  obtain ⟨b3, hb3_def⟩ : ∃ x, (fe51ToBytesPure check == fe51ToBytesPure nui) = x := ⟨_, rfl⟩
  obtain ⟨r_sel, hrsel_def⟩ : ∃ x, (if (b3 || b2) then r1 else r0) = x := ⟨_, rfl⟩
  have hrot_simp : rotMask = if (b3 || b2) then 1#64 else 0#64 := by
    rw [hrot_eq, hc3_eq, hb3_def, bool_or_bv64, zext8_bool_bv64]
  have hsel10 : (if (b3 || b2) then r1.l1 ++ r1.l0 else r0.l1 ++ r0.l0) = r_sel.l1 ++ r_sel.l0 :=
    hrsel_def ▸ ite_apply (b3 || b2) r1 r0 (fun x => x.l1 ++ x.l0)
  have hsel21 : (if (b3 || b2) then r1.l2 ++ r1.l1 else r0.l2 ++ r0.l1) = r_sel.l2 ++ r_sel.l1 :=
    hrsel_def ▸ ite_apply (b3 || b2) r1 r0 (fun x => x.l2 ++ x.l1)
  have hsel43 : (if (b3 || b2) then r1.l4 ++ r1.l3 else r0.l4 ++ r0.l3) = r_sel.l4 ++ r_sel.l3 :=
    hrsel_def ▸ ite_apply (b3 || b2) r1 r0 (fun x => x.l4 ++ x.l3)
  simp only [hrot_simp, zext8_bool_bv64, mapSimdLanes_dup64, BitVec.or_self,
    v5_bsl_sel_bool, v5_bif_sel_bool, hsel10, hsel21, hsel43,
    SqrtRatioMath.extractLsb_hi64, bv128_trunc64_append, val_encodeLE_w128]
  have hDedup : (ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
      ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1)) ⊢
      ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) :=
    Entails.of_eq (pers_dup _).symm
  let F :=
    ptsTo (ab 0 + 320#64) .full (fe51Bytes r0) ∗
    ptsTo (ab 0 + 528#64) .full (fe51Bytes r1) ∗
    ptsToU128 (ab 0 + 208#64) .full (r_sel.l1 ++ r_sel.l0) ∗
    ptsToUninit (ab 0 + 360#64) 40 ∗
    ptsToUninit (ab 0 + 400#64) 40 ∗
    ptsToUninit (ab 0 + 480#64) 40 ∗
    Frame
  refine Entails.trans (show _ ⊢ _ ∗ F by dsimp only [F, ptsToU128]; sep_perm)
    (Entails.trans (sepConj_mono_left F hDedup)
      (Entails.trans (show _ ⊢ _ by dsimp only [F]; sep_perm)
        (hNext r1 r_sel b3 hr1_t hr1_fp hb3_def hrsel_def)))

private theorem sqrt_b9_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (a0 : BitVec 64) (r0 r1 r_sel : Fe51) (b1 b2 b3 : Bool)
    (postBody : List Val → SepProp) (Frame : SepProp)
    (hr_sel_t : Fe51Tight r_sel)
    (hrsel_def : (if (b3 || b2) then r1 else r0) = r_sel)
    (hRet : ∀ (r_neg r_final : Fe51),
      Fe51Tight r_neg →
      fe51ToFp r_neg = VerifiedLibraries.Common.fpSub (fe51ToFp fe51Zero) (fe51ToFp r_sel) →
      (if (fe51ToFp r_sel % 2 == 1) then r_neg else r_sel) = r_final →
      (ptsToU8 a0 .full (if (b2 || b1) then 1#8 else 0#8) ∗
       ptsToUninit (a0 + 1#64) 7 ∗
       ptsTo (a0 + 8#64) .full (fe51Bytes r_final) ∗
       ptsToUninit (ab 0 + 160#64) 64 ∗
       ptsToUninit (ab 0 + 228#64) 12 ∗
       ptsToUninit (ab 0 + 320#64) 40 ∗
       ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0) ∗
       Frame) ⊢
      |==> postBody []) :
    (ptsTo (ab 0 + 320#64) .full (fe51Bytes r0) ∗
     ptsToU128 (ab 0 + 208#64) .full (r_sel.l1 ++ r_sel.l0) ∗
     ptsToUninit (ab 0 + 160#64) 48 ∗
     ptsTo (ab 0 + 228#64) .full (AsmCore.leBytes32 (BitVec.truncate 32 (if b1 then 1#64 else 0#64))) ∗
     ptsTo (ab 0 + 232#64) .full (AsmCore.leBytes64 a0) ∗
     ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0) ∗
     ptsToUninit a0 48 ∗
     Frame) ⊢
    sqrtWpBlk onExit pl ab (fun rets => |==> postBody rets) 9
      [.int .w64 (r_sel.l4 >>> 51), .int .w64 (if b2 then 1#64 else 0#64),
       .int .w64 r_sel.l3, .int .w64 r_sel.l0, .int .w64 r_sel.l4, .int .w64 19#64,
       .v128 ((0#64 - (if (b3 || b2) then 1#64 else 0#64)) ++ (0#64 - (if (b3 || b2) then 1#64 else 0#64))),
       .v128 (r_sel.l2 ++ r_sel.l1), .v128 (r1.l3 ++ r1.l2), .v128 (r_sel.l4 ++ r_sel.l3)] := by
  prog_alloca_split (ab 0 + 160#64) into [16, 16, 16]
  sep_rw [fe51Bytes_ptsTo16_at (ab 0) 320 .full r0]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps_block 1
  apply wpOps_isaRaw_umov_d1; · rfl
  prog_steps_block 64
  have hsel32 : (if (b3 || b2) then r1.l3 ++ r1.l2 else r0.l3 ++ r0.l2) = r_sel.l3 ++ r_sel.l2 :=
    hrsel_def ▸ ite_apply (b3 || b2) r1 r0 (fun x => x.l3 ++ x.l2)
  simp only [SqrtRatioMath.extractLsb_hi64, v5_bsl_sel_bool, hsel32, bv128_trunc64_append,
    zext64_trunc32_ushr51, is_neg_bit_zext]
  have hisneg := fe51_is_negative_bit hr_sel_t.toWide
  dsimp only [fe51WeakReduce, fe51Quot, mask51] at hisneg
  rw [hisneg]
  v5_bb pl => negMask hneg_eq
  sep_rw [← fe51Bytes_ptsTo16_at (ab 0) 320 .full r0]
  v5_bupd (fe51_reclaim (ab 0 + 320#64) r0)
  prog_alloca_split (ab 0 + 320#64) into [8, 16, 16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, val_encodeLE_w128]
  prog_steps_block 6
  simp only [progArch_symAddr_7, mapSimdLanes_dup64]
  prog_steps_block 6
  simp only [mapSimdLanes_dup64, hneg_eq, zext8_bool_bv64, and_ff_bool_bv64]
  apply wpOps_isaRaw_sub2d; · rfl
  apply wpOps_isaRaw_sub2d; · rfl
  apply wpOps_isaRaw_sub2d; · rfl
  prog_steps_block 3
  apply wpOps_isaRaw_sub2d; · rfl
  prog_steps_block 4
  simp only [bv128_and_append, mapSimdLanes_dup64]
  apply wpOps_isaRaw_usra2d_51; · rfl
  prog_steps_block 2
  apply wpOps_isaRaw_usra2d_51; · rfl
  prog_steps_block 20
  prog_enter
  obtain ⟨r_neg, hrneg_def⟩ : ∃ x, fe51Sub fe51Zero r_sel = x := ⟨_, rfl⟩
  have hzero_w : Fe51Wide fe51Zero := ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  have ⟨hrneg_t, hrneg_fp⟩ := hrneg_def ▸ fe51Sub_props (a := fe51Zero) (b := r_sel) hzero_w hr_sel_t.toWide
  obtain ⟨r_final, hrfin_def⟩ : ∃ x, (if (fe51ToFp r_sel % 2 == 1) then r_neg else r_sel) = x := ⟨_, rfl⟩
  have ⟨hneg_l0, hneg_l1, hneg_l2, hneg_l3, hneg_l4⟩ := hrneg_def ▸ fe51Sub_zero_bias1 r_sel
  have hfin_l0 := hrfin_def ▸ ite_apply (fe51ToFp r_sel % 2 == 1) r_neg r_sel Fe51.l0
  have hfin21 := hrfin_def ▸ ite_apply (fe51ToFp r_sel % 2 == 1) r_neg r_sel (fun x => x.l2 ++ x.l1)
  have hfin43 := hrfin_def ▸ ite_apply (fe51ToFp r_sel % 2 == 1) r_neg r_sel (fun x => x.l4 ++ x.l3)
  simp only [show (36028797018963952#64 : BitVec 64) = bias16_k from rfl,
    zext64_trunc32_ushr51, hneg_l0, hneg_l1, hneg_l2, hneg_l3, hneg_l4,
    BitVec.or_self, v5_bsl_sel_bool, v5_bif_sel_bool, bv64_sel_bool,
    hfin_l0, hfin21, hfin43, val_encodeLE_w64, val_encodeLE_w128]
  prog_steps_block 10
  v5_bb pl => okMask hok_eq
  sep_rw [← fe51Bytes_ptsTo16_hi_at (ab 0) 320 .full r_final,
          fe51Bytes_ptsTo16_at (ab 0) 320 .full r_final]
  prog_alloca_split a0 into [1, 7, 16, 16, 8]
  prog_steps_block 32
  simp only [hok_eq, bool_or_bv64, trunc8_bool_bv64, trunc8_zext64_8, val_encodeLE_w8, val_encodeLE_w64, val_encodeLE_w128]
  sep_rw [← fe51Bytes_ptsTo16_at a0 8 .full r_final,
          ← fe51Bytes_ptsTo16_at (ab 0) 320 .full r_final]
  have h160 : (ptsTo (ab 0 + 160#64) .full (AsmCore.leBytes128 (r_sel.l3 ++ r_sel.l2)) ∗
      ptsTo (ab 0 + 176#64) .full (AsmCore.leBytes128 (r_sel.l4 ++ r_sel.l3)) ∗
      ptsTo (ab 0 + 192#64) .full (AsmCore.leBytes128 (r_sel.l2 ++ r_sel.l1)) ∗
      ptsToU128 (ab 0 + 208#64) .full (r_sel.l1 ++ r_sel.l0)) ⊢ |==> ptsToUninit (ab 0 + 160#64) 64 := by
    have h1 : ab 0 + 176#64 = ab 0 + 160#64 + 16#64 := by rw [BitVec.add_assoc]; rfl
    have h2 : ab 0 + 192#64 = ab 0 + 160#64 + 32#64 := by rw [BitVec.add_assoc]; rfl
    have h3 : ab 0 + 208#64 = ab 0 + 160#64 + 32#64 + 16#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    have h12 : (ptsTo (ab 0 + 160#64) .full (AsmCore.leBytes128 (r_sel.l3 ++ r_sel.l2)) ∗
        ptsTo (ab 0 + 176#64) .full (AsmCore.leBytes128 (r_sel.l4 ++ r_sel.l3))) ⊢
        |==> ptsToUninit (ab 0 + 160#64) 32 := by
      rw [h1]; exact bupd_join_uninit (bupd_u128_uninit _ _) (bupd_u128_uninit _ _)
    have h34 : (ptsTo (ab 0 + 192#64) .full (AsmCore.leBytes128 (r_sel.l2 ++ r_sel.l1)) ∗
        ptsToU128 (ab 0 + 208#64) .full (r_sel.l1 ++ r_sel.l0)) ⊢
        |==> ptsToUninit (ab 0 + 160#64 + 32#64) 32 := by
      rw [h2, h3]; exact bupd_join_uninit (bupd_u128_uninit _ _) (bupd_u128_uninit _ _)
    exact Entails.trans (by sep_perm) (bupd_join_uninit h12 h34)
  have h228 : (ptsTo (ab 0 + 228#64) .full (AsmCore.leBytes32 (BitVec.truncate 32 (if b1 then 1#64 else 0#64))) ∗
      ptsTo (ab 0 + 232#64) .full (AsmCore.leBytes64 a0)) ⊢ |==> ptsToUninit (ab 0 + 228#64) 12 := by
    have h1 : ab 0 + 232#64 = ab 0 + 228#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
    rw [h1]; exact bupd_join_uninit (bupd_u32_uninit _ _) (bupd_u64_uninit _ _)
  have hUpd := ProofLib.Arm64.V5.bupd_pair
    (ProofLib.Arm64.V5.bupd_pair h160 h228) (fe51_reclaim (ab 0 + 320#64) r_final)
  let F :=
    ptsToU8 a0 .full (if (b2 || b1) then 1#8 else 0#8) ∗
    ptsToUninit (a0 + 1#64) 7 ∗
    ptsTo (a0 + 8#64) .full (fe51Bytes r_final) ∗
    ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0) ∗
    Frame
  refine Entails.trans (show _ ⊢ _ ∗ F by dsimp only [F, ptsToU8]; sep_perm)
    (Entails.trans (sepConj_mono_left F hUpd)
      (Entails.trans (AtomSep.bupd_frame_r _ F)
        (Entails.trans (AtomSep.bupd_mono (show _ ⊢ |==> postBody [] from
          Entails.trans (show _ ⊢ _ by dsimp only [F]; sep_perm)
            (hRet r_neg r_final hrneg_t hrneg_fp hrfin_def)))
          (Entails.of_eq (AtomSep.bupd_trans _)))))

private theorem bupd_reclaim_624 (p : BitVec 64) (check r1 : Fe51) :
    (ptsToUninit p 160 ∗
     ptsToUninit (p + 160#64) 64 ∗
     ptsToUninit (p + 224#64) 4 ∗
     ptsToUninit (p + 228#64) 12 ∗
     ptsToUninit (p + 240#64) 40 ∗
     ptsToUninit (p + 280#64) 40 ∗
     ptsToUninit (p + 320#64) 40 ∗
     ptsToUninit (p + 360#64) 40 ∗
     ptsToUninit (p + 400#64) 40 ∗
     ptsTo (p + 440#64) .full (fe51Bytes check) ∗
     ptsToUninit (p + 480#64) 40 ∗
     ptsToUninit (p + 520#64) 8 ∗
     ptsTo (p + 528#64) .full (fe51Bytes r1) ∗
     ptsToUninit (p + 568#64) 40 ∗
     ptsToUninit (p + 608#64) 16) ⊢ |==> ptsToUninit p 624 := by
  have step : ∀ (off d : Nat) {A B : SepProp},
      (A ⊢ |==> ptsToUninit (p + BitVec.ofNat 64 off) d) →
      (B ⊢ |==> ptsToUninit (p + BitVec.ofNat 64 (off + d)) (624 - (off + d))) →
      off + d ≤ 624 →
      (A ∗ B) ⊢ |==> ptsToUninit (p + BitVec.ofNat 64 off) (624 - off) := fun off d A B hA hB hle => by
    have heq : p + BitVec.ofNat 64 (off + d) = p + BitVec.ofNat 64 off + BitVec.ofNat 64 d := by bv_omega
    rw [heq] at hB
    have hsum : d + (624 - (off + d)) = 624 - off := by omega
    rw [← hsum]
    exact bupd_join_uninit hA hB (by omega)
  have h0 : p = p + BitVec.ofNat 64 0 := by simp
  conv => rhs; rw [h0]; change |==> ptsToUninit (p + BitVec.ofNat 64 0) (624 - 0)
  refine step 0 160 (by rw [← h0]; exact bupd_uninit_self p 160) ?_ (by decide +kernel)
  refine step 160 64 (bupd_uninit_self _ 64) ?_ (by decide +kernel)
  refine step 224 4 (bupd_uninit_self _ 4) ?_ (by decide +kernel)
  refine step 228 12 (bupd_uninit_self _ 12) ?_ (by decide +kernel)
  refine step 240 40 (bupd_uninit_self _ 40) ?_ (by decide +kernel)
  refine step 280 40 (bupd_uninit_self _ 40) ?_ (by decide +kernel)
  refine step 320 40 (bupd_uninit_self _ 40) ?_ (by decide +kernel)
  refine step 360 40 (bupd_uninit_self _ 40) ?_ (by decide +kernel)
  refine step 400 40 (bupd_uninit_self _ 40) ?_ (by decide +kernel)
  refine step 440 40 (fe51_reclaim _ check) ?_ (by decide +kernel)
  refine step 480 40 (bupd_uninit_self _ 40) ?_ (by decide +kernel)
  refine step 520 8 (bupd_uninit_self _ 8) ?_ (by decide +kernel)
  refine step 528 40 (fe51_reclaim _ r1) ?_ (by decide +kernel)
  refine step 568 40 (bupd_uninit_self _ 40) ?_ (by decide +kernel)
  exact bupd_uninit_self _ 16

/-! ## 2. Top-Level `AbiCallOk` Contract (`fe51_sqrt_ratio_i_ctx_ok`) -/

/-- Persistent-context `AbiCallOk` contract for `FieldElement51::sqrt_ratio_i`. -/
theorem fe51_sqrt_ratio_i_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v : Fe51)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom pl)
    (hro_sqrt : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (hven : ∀ off ∈ sqrtRatioICallOffsets, pl.veneerAt
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_ok : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dIn fe))
    (htobytes_ok : ∀ dst src dIn fe,
      AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dIn fe))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id)
      ctx (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v) := by
  have hLinked := sqrtProgLinked hcode hven hmul_ok hpow2k_ok hpow22501_ok htobytes_ok hct_eq_ok hbb_ok
  refine abiCallOk_of_wpProgCall_gpr (P := sqrtProg) (ext := sqrtExt pl) (tp := 0#64)
    (stackOf := sqrtStackOf) (sym := 8) (ccId := 0) (nArgs := 3) (nRets := 0)
    (abiSpec := fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a0 = outPtr ∧ a1 = uPtr ∧ a2 = vPtr ∧ Fe51Wide u ∧ Fe51Wide v ∧
          outPtr.toNat + 48 ≤ 2 ^ 64 ∧ uPtr.toNat + 40 ≤ 2 ^ 64 ∧ vPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
        ptsToUninit outPtr 48 ∗ ptsTo uPtr dqU (fe51Bytes u) ∗ ptsTo vPtr dqV (fe51Bytes v)
      | _ => ⌜False⌝)
    (fun _ _ =>
      (sepExists fun ok : Bool => sepExists fun r : Fe51 =>
        ⌜Fe51Tight r ∧ SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) ok (fe51ToFp r)⌝ ∗
        ptsToU8 outPtr .full (if ok then 1#8 else 0#8) ∗
        ptsToUninit (outPtr + 1#64) 7 ∗
        ptsTo (outPtr + 8#64) .full (fe51Bytes r)) ∗
      ptsTo uPtr dqU (fe51Bytes u) ∗ ptsTo vPtr dqV (fe51Bytes v))
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hLen
  match xs, hLen with
  | [a0, a1, a2], _ =>
    prog_inline
    intro ab habLayout
    have hCtxRo : ctx ⊢
        ⌜(pl.atomAddr sqrtM1Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
        ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0) :=
      Entails.trans (Entails.of_eq (pers_dup ctx))
        (Entails.trans (AtomSep.sepConj_mono hro_sqrt hro_cst140) (roData_sqrt_ent pl))
    dsimp only []
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hCtxRo)) ?_
    refine Entails.trans (show _ ⊢
      ⌜(pl.atomAddr sqrtM1Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ⌜a0 = outPtr ∧ a1 = uPtr ∧ a2 = vPtr ∧ Fe51Wide u ∧ Fe51Wide v ∧
        outPtr.toNat + 48 ≤ 2 ^ 64 ∧ uPtr.toNat + 40 ≤ 2 ^ 64 ∧ vPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      (ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
       ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0) ∗
       ptsToUninit outPtr 48 ∗ ptsTo uPtr dqU (fe51Bytes u) ∗ ptsTo vPtr dqV (fe51Bytes v) ∗
       midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519Field51SqrtRatioI_l1.allocas ab) by sep_perm) ?_
    refine pure_sepConj_elim_left fun hro_bnd => pure_sepConj_elim_left
      fun ⟨rfl, rfl, rfl, hu_w, hv_w, hout_bnd, hu_bnd, hv_bnd⟩ => ?_
    prog_alloca_split (ab 0) into [228, 4, 8, 40, 40, 40, 40, 40, 40, 40, 8, 40, 40, 16]
    refine sep_pull_pure_lhs (φ := (ab 0).toNat + 624 ≤ 2 ^ 64)
      (by dsimp only [AllocaSlot.size]; sep_perm) fun hab => ?_
    have sb (off : Nat) (ho : off + 40 ≤ 624 := by decide +kernel) :=
      ab_slot_bnd hab (off := off) (sz := 40) ho
    prog_enter
    prog_steps_block
    v5_pow2k pl (ab 0 + 528#64) a2 dqV v 1 => v2 hv2_t hv2_fp by
      ⟨rfl, rfl, rfl, by omega, by omega, hv_w, sb 528, hv_bnd⟩
    prog_steps_block
    v5_mul pl (ab 0 + 240#64) (ab 0 + 528#64) a2 .full dqV v2 v => v3 hv3_t hv3_fp by
      ⟨rfl, rfl, rfl, hv2_t.toWide, hv_w, sb 240, sb 528, hv_bnd⟩
    prog_steps_block
    v5_pow2k pl (ab 0 + 528#64) (ab 0 + 240#64) .full v3 1 => v6 hv6_t hv6_fp by
      ⟨rfl, rfl, rfl, by omega, by omega, hv3_t.toWide, sb 528, sb 240⟩
    prog_steps_block
    v5_mul pl (ab 0 + 280#64) (ab 0 + 528#64) a2 .full dqV v6 v => v7 hv7_t hv7_fp by
      ⟨rfl, rfl, rfl, hv6_t.toWide, hv_w, sb 280, sb 528, hv_bnd⟩
    prog_steps_block
    v5_mul pl (ab 0 + 360#64) a1 (ab 0 + 240#64) dqU .full u v3 => uv3 huv3_t huv3_fp by
      ⟨rfl, rfl, rfl, hu_w, hv3_t.toWide, sb 360, hu_bnd, sb 240⟩
    prog_steps_block
    v5_mul pl (ab 0 + 440#64) a1 (ab 0 + 280#64) dqU .full u v7 => uv7 huv7_t huv7_fp by
      ⟨rfl, rfl, rfl, hu_w, hv7_t.toWide, sb 440, hu_bnd, sb 280⟩
    prog_steps_block
    v5_bupd (fe51_join_uninit40 (ab 0 + 528#64) v6)
    v5_pow22501 pl (ab 0 + 528#64) (ab 0 + 440#64) .full uv7 => t250 t11 ht250_t _ht11_t ht250_fp _ht11_fp by
      ⟨rfl, rfl, huv7_t.toWide, ab_slot_bnd hab (off := 528) (sz := 80), sb 440⟩
    sep_rw [fe51Bytes_ptsTo16_raw (ab 0 + 528#64) .full t250]
    prog_alloca_split (ab 0 + 480#64) into [16, 16, 8]
    prog_steps_block
    sep_rw [← fe51Bytes_ptsTo16_raw (ab 0 + 528#64) .full t250,
            ← fe51Bytes_ptsTo16_raw (ab 0 + 480#64) .full t250]
    v5_pow2k pl (ab 0 + 528#64) (ab 0 + 480#64) .full t250 2 => t252 ht252_t ht252_fp by
      ⟨rfl, rfl, rfl, by omega, by omega, ht250_t.toWide, sb 528, sb 480⟩
    prog_steps_block
    v5_mul pl (ab 0 + 400#64) (ab 0 + 440#64) (ab 0 + 528#64) .full .full uv7 t252 => p58 hp58_t hp58_fp by
      ⟨rfl, rfl, rfl, huv7_t.toWide, ht252_t.toWide, sb 400, sb 440, sb 528⟩
    prog_steps_block
    v5_mul pl (ab 0 + 320#64) (ab 0 + 360#64) (ab 0 + 400#64) .full .full uv3 p58 => r0 hr0_t hr0_fp by
      ⟨rfl, rfl, rfl, huv3_t.toWide, hp58_t.toWide, sb 320, sb 360, sb 400⟩
    prog_steps_block
    v5_pow2k pl (ab 0 + 528#64) (ab 0 + 320#64) .full r0 1 => r0_sq hr0_sq_t hr0_sq_fp by
      ⟨rfl, rfl, rfl, by omega, by omega, hr0_t.toWide, sb 528, sb 320⟩
    prog_steps_block
    have h568 : ab 0 + 528#64 + 40#64 = ab 0 + 568#64 := by rw [BitVec.add_assoc]; rfl
    rw [h568]
    v5_bupd (fe51_reclaim (ab 0 + 240#64) v3)
    v5_bupd (fe51_reclaim (ab 0 + 280#64) v7)
    v5_bupd (fe51_reclaim (ab 0 + 360#64) uv3)
    v5_bupd (fe51_reclaim (ab 0 + 400#64) p58)
    v5_bupd (fe51_reclaim (ab 0 + 480#64) t250)
    v5_bupd (fe51_reclaim (ab 0 + 568#64) t11)
    v5_mul pl (ab 0 + 440#64) a2 (ab 0 + 528#64) dqV .full v r0_sq => check hchk_t hchk_fp by
      ⟨rfl, rfl, rfl, hv_w, hr0_sq_t.toWide, sb 440, hv_bnd, sb 528⟩
    -- Block 0 tail: load check.l4, check.l0, check.l1 and branch to Block 1
    sep_rw [fe51_cells_at (ab 0) 440 .full check]
    prog_steps_block
    sep_rw [← fe51_cells_at (ab 0) 440 .full check]
    let F0 :=
      ptsTo (ab 0 + 320#64) .full (fe51Bytes r0) ∗
      ptsTo (ab 0 + 232#64) .full (AsmCore.leBytes64 a0) ∗
      ptsTo a2 dqV (fe51Bytes v) ∗
      ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0) ∗
      ptsToUninit a0 48 ∗
      ptsToUninit (ab 0 + 240#64) 40 ∗
      ptsToUninit (ab 0 + 280#64) 40 ∗
      ptsToUninit (ab 0 + 360#64) 40 ∗
      ptsToUninit (ab 0 + 400#64) 40 ∗
      ptsToUninit (ab 0 + 520#64) 8 ∗
      ptsToUninit (ab 0 + 568#64) 40 ∗
      ptsToUninit (ab 0 + 608#64) 16
    refine Entails.trans (show _ ⊢ _ by dsimp only [F0]; sep_perm)
      (sqrt_b1_to_b6 ab a1 dqU u check r0_sq _ F0 hab hro_bnd hu_w hu_bnd hchk_t ?_)
    intro nu nui c1 c2 hnu_t hnu_fp hnui_t hnui_fp hc1_eq hc2_eq
    dsimp only []
    obtain ⟨b1, hb1_def⟩ : ∃ x, (fe51ToBytesPure check == natToLeBytes 32 (fe51ToFp u)) = x := ⟨_, rfl⟩
    obtain ⟨b2, hb2_def⟩ : ∃ x, (fe51ToBytesPure check == fe51ToBytesPure nu) = x := ⟨_, rfl⟩
    have hc1_b : c1 = if b1 then 1#64 else 0#64 := by rw [hc1_eq, hb1_def]
    have hc2_b : c2 = if b2 then 1#64 else 0#64 := by rw [hc2_eq, hb2_def]
    rw [hc1_b, hc2_b, zext32_bool_bv64]
    have h228_split : ptsToUninit (ab 0) 228 =
        (ptsToUninit (ab 0) 160 ∗ ptsToUninit (ab 0 + 160#64) 48 ∗
         ptsToUninit (ab 0 + 208#64) 16 ∗ ptsToUninit (ab 0 + 224#64) 4) := by
      have s1 : ptsToUninit (ab 0) 228 = (ptsToUninit (ab 0) 160 ∗ ptsToUninit (ab 0 + 160#64) 68) :=
        @AtomSep.ptsToUninit_add (ab 0) 160 68 (by decide +kernel)
      have s2 : ptsToUninit (ab 0 + 160#64) 68 = (ptsToUninit (ab 0 + 160#64) 48 ∗ ptsToUninit (ab 0 + 208#64) 20) := by
        have ha : ab 0 + 160#64 + 48#64 = ab 0 + 208#64 := by rw [BitVec.add_assoc]; rfl
        rw [← ha]; exact @AtomSep.ptsToUninit_add (ab 0 + 160#64) 48 20 (by decide +kernel)
      have s3 : ptsToUninit (ab 0 + 208#64) 20 = (ptsToUninit (ab 0 + 208#64) 16 ∗ ptsToUninit (ab 0 + 224#64) 4) := by
        have ha : ab 0 + 208#64 + 16#64 = ab 0 + 224#64 := by rw [BitVec.add_assoc]; rfl
        rw [← ha]; exact @AtomSep.ptsToUninit_add (ab 0 + 208#64) 16 4 (by decide +kernel)
      rw [s1, s2, s3]
    rw [h228_split]
    let F6 :=
      ptsTo (ab 0 + 440#64) .full (fe51Bytes check) ∗
      ptsTo a1 dqU (fe51Bytes u) ∗
      ptsTo a2 dqV (fe51Bytes v) ∗
      ptsTo (ab 0 + 228#64) .full (AsmCore.leBytes32 (BitVec.truncate 32 (if b1 then 1#64 else 0#64))) ∗
      ptsTo (ab 0 + 232#64) .full (AsmCore.leBytes64 a0) ∗
      ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0) ∗
      ptsToUninit a0 48 ∗
      ptsToUninit (ab 0) 160 ∗
      ptsToUninit (ab 0 + 160#64) 48 ∗
      ptsToUninit (ab 0 + 224#64) 4 ∗
      ptsToUninit (ab 0 + 240#64) 40 ∗
      ptsToUninit (ab 0 + 280#64) 40 ∗
      ptsToUninit (ab 0 + 520#64) 8 ∗
      ptsToUninit (ab 0 + 568#64) 40 ∗
      ptsToUninit (ab 0 + 608#64) 16
    refine Entails.trans (show _ ⊢ _ by dsimp only [F0, F6]; sep_perm)
      (sqrt_b6_to_b9 ab check nui r0 b2 _ F6 hab hro_bnd hchk_t hnui_t hr0_t ?_)
    intro r1 r_sel b3 hr1_t hr1_fp hb3_def hrsel_def
    have hr_sel_t : Fe51Tight r_sel := hrsel_def ▸ ite_fe51_tight (b3 || b2) hr1_t hr0_t
    let F9 :=
      ptsTo (ab 0 + 440#64) .full (fe51Bytes check) ∗
      ptsTo (ab 0 + 528#64) .full (fe51Bytes r1) ∗
      ptsTo a1 dqU (fe51Bytes u) ∗
      ptsTo a2 dqV (fe51Bytes v) ∗
      ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
      ptsToUninit (ab 0) 160 ∗
      ptsToUninit (ab 0 + 224#64) 4 ∗
      ptsToUninit (ab 0 + 240#64) 40 ∗
      ptsToUninit (ab 0 + 280#64) 40 ∗
      ptsToUninit (ab 0 + 360#64) 40 ∗
      ptsToUninit (ab 0 + 400#64) 40 ∗
      ptsToUninit (ab 0 + 480#64) 40 ∗
      ptsToUninit (ab 0 + 520#64) 8 ∗
      ptsToUninit (ab 0 + 568#64) 40 ∗
      ptsToUninit (ab 0 + 608#64) 16
    refine Entails.trans (show _ ⊢ _ by dsimp only [F6, F9]; sep_perm)
      (sqrt_b9_to_ret ab a0 r0 r1 r_sel b1 b2 b3 _ F9 hr_sel_t hrsel_def ?_)
    intro r_neg r_final hrneg_t hrneg_fp hrfin_def
    have hrfin_t : Fe51Tight r_final := hrfin_def ▸ ite_fe51_tight (fe51ToFp r_sel % 2 == 1) hrneg_t hr_sel_t
    have hpost := sqrt_post_of_chain hchk_t hnu_t hnui_t hv2_fp hv3_fp hv6_fp hv7_fp huv3_fp huv7_fp
      ht250_fp ht252_fp hp58_fp hr0_fp hr0_sq_fp hchk_fp hnu_fp hnui_fp hr1_fp
      hb1_def hb2_def hb3_def hrsel_def hrneg_fp hrfin_def
    have hRec624 := bupd_reclaim_624 (ab 0) check r1
    let KRet :=
      ptsToU8 a0 .full (if (b2 || b1) then 1#8 else 0#8) ∗
      ptsToUninit (a0 + 1#64) 7 ∗
      ptsTo (a0 + 8#64) .full (fe51Bytes r_final) ∗
      ptsTo a1 dqU (fe51Bytes u) ∗
      ptsTo a2 dqV (fe51Bytes v) ∗
      ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
      ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0)
    refine Entails.trans (show _ ⊢ _ ∗ KRet by dsimp only [F9, KRet]; sep_perm)
      (Entails.trans (sepConj_mono_left KRet hRec624)
        (Entails.trans (AtomSep.bupd_frame_r _ KRet) (AtomSep.bupd_mono ?_)))
    dsimp only [KRet, matchGprList, c25519Field51SqrtRatioI_l1, midAllocaRes, midAllocaResAux,
      AtomSep.IPM.instIpmLogicAtomSep, AllocaSlot.size]
    refine Entails.trans (show _ ⊢
        (⌜(ab 0).toNat + 624 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 624 ∗ emp) ∗
        ((⌜Fe51Tight r_final ∧ SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (b2 || b1) (fe51ToFp r_final)⌝ ∗
          ptsToU8 a0 .full (if (b2 || b1) then 1#8 else 0#8) ∗
          ptsToUninit (a0 + 1#64) 7 ∗
          ptsTo (a0 + 8#64) .full (fe51Bytes r_final)) ∗
         ptsTo a1 dqU (fe51Bytes u) ∗ ptsTo a2 dqV (fe51Bytes v)) by
        refine Entails.trans (show _ ⊢
            ptsToUninit (ab 0) 624 ∗
            ptsToU8 a0 .full (if (b2 || b1) then 1#8 else 0#8) ∗
            ptsToUninit (a0 + 1#64) 7 ∗
            ptsTo (a0 + 8#64) .full (fe51Bytes r_final) ∗
            ptsTo a1 dqU (fe51Bytes u) ∗ ptsTo a2 dqV (fe51Bytes v) by sep_cancel) ?_
        have hpure : Fe51Tight r_final ∧ SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (b2 || b1) (fe51ToFp r_final) :=
          ⟨hrfin_t, hpost⟩
        refine Entails.trans (pure_sepConj_intro_left hab (Entails.refl _)) ?_
        refine Entails.trans (pure_sepConj_intro_left hpure (Entails.refl _)) ?_
        sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans
        (sepExists_intro (fun r : Fe51 =>
          ⌜Fe51Tight r ∧ SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (b2 || b1) (fe51ToFp r)⌝ ∗
          ptsToU8 a0 .full (if (b2 || b1) then 1#8 else 0#8) ∗
          ptsToUninit (a0 + 1#64) 7 ∗
          ptsTo (a0 + 8#64) .full (fe51Bytes r)) r_final)
        (sepExists_intro (fun ok : Bool => sepExists fun r : Fe51 =>
          ⌜Fe51Tight r ∧ SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) ok (fe51ToFp r)⌝ ∗
          ptsToU8 a0 .full (if ok then 1#8 else 0#8) ∗
          ptsToUninit (a0 + 1#64) 7 ∗
          ptsTo (a0 + 8#64) .full (fe51Bytes r)) (b2 || b1))))

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio
