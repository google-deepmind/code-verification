/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.C25519V5EdDecompressDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath
import ProofLib.Arm64.V5

/-!
# Verification of `CompressedEdwardsY::decompress` (`EdwardsDecompCompress`)

Proves `0-sorry` `AbiCallOk` contract `decompress_ctx_ok` for
`curve25519_dalek::edwards::CompressedEdwardsY::decompress` in `LibsignalBinary`,
via ProofLib V5 (`GeneratedLean.VDec.C25519V5EdDecompressDecomp`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCompress

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit ptsTo_uninit_of_full ptsToUninit_add
  sepConj_mono sepConj_mono_right pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (edD fpAdd fpSub fpNeg fpMul fpSq EdPoint decodeEdDalek leBytesToNat)
open LibsignalBinary.Generated.Crypto (
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom cst16_off180Atom cst16_off190Atom cst16_off1a0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes length_fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq
  fe51ToFp Fe51Tight Fe51Wide
  fe51One fe51One_tight fe51ToFp_one fe51WeakReduce fe51Add fe51Add_wide_of_tight
  fe51Sub fe51Sub_props fe51Neg fe51Neg_props fe51FromBytes fe51FromBytes_tight
  subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym subtleBlackBoxU8Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  ptsToU128_pair64 fe51Bytes_ptsToU128_lo fe51Bytes_ptsToU128_hi
  sub_bias1_0_and_mask51 iterFpSq_one
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Ed51Valid ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq SqrtRatioIPost fe51SqrtRatioISpec
  optEd51PtsTo decompressSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec decompressCallOffsets
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (
  fe51EdD fe51EdD_tight fe51ToFp_edD roData_fe51EdD roData_cst16_off180 roData_cst16_off190
  roData_cst16_off1a0 decompress_sign_eq_top_bit decompress_some_valid decompress_none_eq
)
open GeneratedLean.VDec.C25519V5EdDecompressDecomp (
  c25519EdDecompress_ccTable c25519EdDecompress_hints
  c25519EdDecompress_l2 c25519EdDecompress_lowerSoundWith
)
open ProofLib.V4 (SymId AllocaId Val wpOps)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ExtSound_withCallFam_sret arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_sret_first mkV4SretSpec
)

abbrev decompressAtom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom

/-! ## 1. V5 `MidProg` Linking, External Callees, & Pure Helpers -/

private def decompressSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr fe51Pow2kSym
  | 1 => pl.atomAddr cst16_off180Atom.id
  | 2 => pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id
  | 3 => pl.symAddr fe51MulSym
  | 4 => pl.atomAddr cst16_off190Atom.id
  | 5 => pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId
  | 6 => pl.symAddr subtleBlackBoxU8Sym
  | 7 => pl.atomAddr cst16_off1a0Atom.id
  | 8 => pl.atomAddr decompressAtom.id
  | _ => 0#64

private def decompressStackOf : SymId → Nat
  | 0 => 96 | 3 => 224 | 5 => 1760 | 6 => 16 | 8 => 2240 | _ => 0

private def pow2kPre (p : BitVec 64 × BitVec 64 × Dfrac × Fe51 × Nat) (sret : BitVec 64) :
    List (BitVec 64) → SepProp
  | [a0, a1] =>
      ⌜sret = p.1 ∧ a0 = p.2.1 ∧ a1.truncate 32 = BitVec.ofNat 32 p.2.2.2.2 ∧
        0 < p.2.2.2.2 ∧ p.2.2.2.2 < 2 ^ 32 ∧ Fe51Wide p.2.2.2.1 ∧
        p.1.toNat + 40 ≤ 2 ^ 64 ∧ p.2.1.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit p.1 40 ∗ ptsTo p.2.1 p.2.2.1 (fe51Bytes p.2.2.2.1)
  | _ => ⌜False⌝

private def pow2kPost (p : BitVec 64 × BitVec 64 × Dfrac × Fe51 × Nat)
    (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  (AtomSep.sepExists fun out : Fe51 =>
    ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq p.2.2.2.2 (fe51ToFp p.2.2.2.1)⌝ ∗
    ptsTo p.1 .full (fe51Bytes out)) ∗ ptsTo p.2.1 p.2.2.1 (fe51Bytes p.2.2.2.1)

private def mulPre (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Fe51 × Fe51)
    (sret : BitVec 64) : List (BitVec 64) → SepProp
  | [a0, a1] =>
      ⌜sret = p.1 ∧ a0 = p.2.1 ∧ a1 = p.2.2.1 ∧ Fe51Wide p.2.2.2.2.2.1 ∧ Fe51Wide p.2.2.2.2.2.2 ∧
        p.1.toNat + 40 ≤ 2 ^ 64 ∧ p.2.1.toNat + 40 ≤ 2 ^ 64 ∧ p.2.2.1.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit p.1 40 ∗ ptsTo p.2.1 p.2.2.2.1 (fe51Bytes p.2.2.2.2.2.1) ∗
      ptsTo p.2.2.1 p.2.2.2.2.1 (fe51Bytes p.2.2.2.2.2.2)
  | _ => ⌜False⌝

private def mulPost (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Fe51 × Fe51)
    (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  (AtomSep.sepExists fun out : Fe51 =>
    ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp p.2.2.2.2.2.1) (fe51ToFp p.2.2.2.2.2.2)⌝ ∗
    ptsTo p.1 .full (fe51Bytes out)) ∗
  ptsTo p.2.1 p.2.2.2.1 (fe51Bytes p.2.2.2.2.2.1) ∗ ptsTo p.2.2.1 p.2.2.2.2.1 (fe51Bytes p.2.2.2.2.2.2)

private def sqrtPre (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Fe51 × Fe51) :
    List (BitVec 64) → SepProp
  | [a0, a1, a2] =>
      ⌜a0 = p.1 ∧ a1 = p.2.1 ∧ a2 = p.2.2.1 ∧ Fe51Wide p.2.2.2.2.2.1 ∧ Fe51Wide p.2.2.2.2.2.2 ∧
        p.1.toNat + 48 ≤ 2 ^ 64 ∧ p.2.1.toNat + 40 ≤ 2 ^ 64 ∧ p.2.2.1.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit p.1 48 ∗ ptsTo p.2.1 p.2.2.2.1 (fe51Bytes p.2.2.2.2.2.1) ∗
      ptsTo p.2.2.1 p.2.2.2.2.1 (fe51Bytes p.2.2.2.2.2.2)
  | _ => ⌜False⌝

private def sqrtPost (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Fe51 × Fe51)
    (_ _ : List (BitVec 64)) : SepProp :=
  (AtomSep.sepExists fun ok : Bool => AtomSep.sepExists fun r : Fe51 =>
    ⌜Fe51Tight r ∧ SqrtRatioIPost (fe51ToFp p.2.2.2.2.2.1) (fe51ToFp p.2.2.2.2.2.2) ok (fe51ToFp r)⌝ ∗
    ptsToU8 p.1 .full (if ok then 1#8 else 0#8) ∗ ptsToUninit (p.1 + 1#64) 7 ∗
    ptsTo (p.1 + 8#64) .full (fe51Bytes r)) ∗
  ptsTo p.2.1 p.2.2.2.1 (fe51Bytes p.2.2.2.2.2.1) ∗ ptsTo p.2.2.1 p.2.2.2.2.1 (fe51Bytes p.2.2.2.2.2.2)

private def bbPre (_ : List (BitVec 64)) : SepProp := emp
private def bbPost : List (BitVec 64) → List (BitVec 64) → SepProp
  | [a0], [r0] => ⌜r0 = (a0.truncate 8).zeroExtend 64⌝ | _, _ => ⌜False⌝

private def decompressExt (pl : LinkPlacement) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (decompressSymAddr pl) c25519EdDecompress_ccTable)
    |>.withCallFam 0 1 (fun p => mkV4SretSpec 1 2 (pow2kPre p) (pow2kPost p)))
    |>.withCallFam 3 1 (fun p => mkV4SretSpec 1 2 (mulPre p) (mulPost p)))
    |>.withCallFam 5 2 (fun p => mkV4GprSpec 2 3 0 (sqrtPre p) (sqrtPost p)))
    |>.withCall 6 3 (mkV4GprSpec 3 1 1 bbPre bbPost)

private def decompressProg : MidProg :=
  MidProg.empty.add 8 {
    cc := 0, fn := c25519EdDecompress_l2,
    abPred := FrameChunksAbLayout c25519EdDecompress_hints.frameSize c25519EdDecompress_hints.chunks
  }

private theorem call_pow2k (pl : LinkPlacement) (p : BitVec 64 × BitVec 64 × Dfrac × Fe51 × Nat) :
    (decompressExt pl).calls 0 1 (mkV4SretSpec 1 2 (pow2kPre p) (pow2kPost p)) :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ p)))

private theorem call_mul (pl : LinkPlacement)
    (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Fe51 × Fe51) :
    (decompressExt pl).calls 3 1 (mkV4SretSpec 1 2 (mulPre p) (mulPost p)) :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ _ _ _ p))

private theorem call_sqrt (pl : LinkPlacement)
    (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Fe51 × Fe51) :
    (decompressExt pl).calls 5 2 (mkV4GprSpec 2 3 0 (sqrtPre p) (sqrtPost p)) :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ p)

private theorem call_bb (pl : LinkPlacement) :
    (decompressExt pl).calls 6 3 (mkV4GprSpec 3 1 1 bbPre bbPost) :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _

private theorem unpack_exists_pure {α : Sort _} {Φ : α → Prop} {Ψ : α → SepProp} {R S Q : SepProp}
    (h : ∀ x, Φ x → (Ψ x ∗ R ∗ S) ⊢ Q) :
    (((AtomSep.sepExists fun x => ⌜Φ x⌝ ∗ Ψ x) ∗ R) ∗ S) ⊢ Q := by
  rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun x => ?_
  rw [AtomSep.sepConj_assoc]
  exact AtomSep.pure_sepConj_elim_left (h x)

private theorem fe51_reclaim (ptr : BitVec 64) (fe : Fe51) :
    ptsTo ptr .full (fe51Bytes fe) ⊢ |==> ptsToUninit ptr 40 := by
  simpa [length_fe51Bytes] using ptsTo_uninit_of_full ptr (fe51Bytes fe)

private theorem ab_slot_bnd {base : BitVec 64} (hab : base.toNat + 416 ≤ 2 ^ 64)
    {off sz : Nat} (hle : off + sz ≤ 416 := by decide +kernel) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  bv_omega

private theorem simd_dup2d (x : BitVec 64) :
    (AsmCore.mapSimdLanes true 64 0#128 fun _ =>
      BitVec.zeroExtend 128 x &&& 1#128 <<< 64 - 1#128) = x ++ x := by
  rw [AtomSep.mapSimdLanes_true_64]; simp only [List.range, List.range.loop, List.foldl]; bv_solve

private theorem simd_add2d (a1 a0 b1 b0 : BitVec 64) :
    AsmCore.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0)
      (fun a b => if false = true then a - b else a + b) = (a1 + b1) ++ (a0 + b0) := by
  rw [AtomSep.zipSimdLanes_true_64]; simp only [List.range, List.range.loop, List.foldl, Bool.false_eq_true, ↓reduceIte]; bv_solve

private theorem simd_sub2d (a1 a0 b1 b0 : BitVec 64) :
    AsmCore.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a - b) =
      (a1 - b1) ++ (a0 - b0) := by
  rw [AtomSep.zipSimdLanes_true_64]; simp only [List.range, List.range.loop, List.foldl]; bv_solve

private theorem simd_and2d (a1 a0 b1 b0 : BitVec 64) :
    ((a1 ++ a0) &&& (b1 ++ b0) : BitVec 128) = (a1 &&& b1) ++ (a0 &&& b0) := by
  bv_solve

private theorem simd_ext_8 (a1 a0 b1 b0 : BitVec 64) :
    ProofLib.Arm64.V4.evalSimdExtVal true 8#4 (a1 ++ a0) (b1 ++ b0) = b0 ++ a1 := by
  dsimp only [ProofLib.Arm64.V4.evalSimdExtVal]
  bv_solve

private theorem simd_umov_d1 (a1 a0 : BitVec 64) :
    BitVec.truncate 64 (AsmCore.getSimdLane (a1 ++ a0) 64 1) = a1 := by
  dsimp only [AsmCore.getSimdLane]
  bv_solve

private theorem simd_trunc64_append (a1 a0 : BitVec 64) :
    BitVec.truncate 64 (a1 ++ a0) = a0 := by
  bv_solve

private theorem simd_bit16b_sel (c : Bool) (a1 a0 b1 b0 : BitVec 64) :
    (a1 ++ a0) ^^^ (((a1 ++ a0) ^^^ (b1 ++ b0)) &&&
      ((if c then 0xffffffffffffffff#64 else 0#64) ++ (if c then 0xffffffffffffffff#64 else 0#64))) =
      (if c then b1 else a1) ++ (if c then b0 else a0) := by
  cases c <;> bv_solve

private theorem intToSimdLane_aslRShr_51 (lane : BitVec 128) :
    AsmCore.intToSimdLane 64 (AsmCore.aslRShr (AsmCore.simdLaneUInt 64 lane) 51 false) =
      ((lane &&& 0xffffffffffffffff#128) >>> 51) := by
  dsimp only [AsmCore.intToSimdLane, AsmCore.aslRShr, AsmCore.simdLaneUInt]
  rw [show (1#128 <<< 64) - 1#128 = 0xffffffffffffffff#128 from rfl,
      show (1 <<< 51 : Nat) = 2 ^ 51 from rfl,
      show (51 == 0) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (BitVec.ofNat 128 ((lane &&& 0xffffffffffffffff#128).toNat / 2 ^ 51)) &&&
    0xffffffffffffffff#128 = _
  have hlt : (lane &&& 0xffffffffffffffff#128).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
  have hsh : ((lane &&& 0xffffffffffffffff#128) >>> 51).toNat =
      (lane &&& 0xffffffffffffffff#128).toNat / 2 ^ 51 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hdiv_lt : (lane &&& 0xffffffffffffffff#128).toNat / 2 ^ 51 < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsh]
  have hmask : (0xffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 64 - 1 := rfl
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hdiv_lt]

private theorem arm64RawSimdEval_usra2d_51 (d1 d0 n1 n0 : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 31138 [.v128 (d1 ++ d0), .v128 (n1 ++ n0)] =
      some [.v128 ((d1 + (n1 >>> 51)) ++ (d0 + (n0 >>> 51)))] := by
  rw [show (31138 : Nat) = (ProofLib.Arm64.V4.SimdRawKey.immShift true true 9#4 5#3 2#5).toRawId from rfl]
  dsimp only [ProofLib.Arm64.V4.arm64RawSimdEval]
  rw [ProofLib.Arm64.V4.SimdRawKey.ofRawId?_toRawId]
  dsimp only [ProofLib.Arm64.V4.evalSimdImmShiftVal, AsmCore.evalSimdImmShiftNonZeroExt]
  rw [show ProofLib.Arm64.V4.simdImmShiftValid true true 9#4 2#5 = true from rfl,
      show ProofLib.Arm64.V4.simdImmShiftReadsRd true true 2#5 = true from rfl,
      show (9#4 == 0#4) = false from rfl,
      show (!true && 2#5 == 10#5 && !((9#4).getLsbD 3 && !true)) = false from rfl,
      show (true && 2#5 == 20#5 && !(9#4).getLsbD 3) = false from rfl,
      show (true && 2#5 == 0#5 && !((9#4).getLsbD 3 && !true)) = false from rfl,
      show (true && (2#5 == 8#5 || 2#5 == 10#5) && !((9#4).getLsbD 3 && !true)) = false from rfl,
      show ((2#5 == 0#5 || 2#5 == 2#5 || 2#5 == 4#5 || 2#5 == 6#5) && !((9#4).getLsbD 3 && !true)) = true from rfl,
      show (2#5 == 4#5 || 2#5 == 6#5) = false from rfl,
      show (2#5 == 2#5 || 2#5 == 6#5) = true from rfl,
      show (9#4 ++ 5#3 : BitVec 7).toNat = 77 from rfl,
      show (if 77 ≥ 64 then 64 else if 77 ≥ 32 then 32 else if 77 ≥ 16 then 16 else 8) = 64 from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, Except.toOption, Option.map_some]
  rw [show (2 * 64 - 77 : Nat) = 51 from rfl, AtomSep.zipSimdLanes_true_64]
  simp only [List.range, List.range.loop, List.foldl, intToSimdLane_aslRShr_51]
  apply congrArg (fun v => some [Val.v128 v])
  bv_solve

private theorem wpOps_isaRaw_usra2d_51
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre : SepProp} {d1 d0 n1 n0 : BitVec 64}
    (hIns : ProofLib.V4.envGetList env argVars = [.v128 (d1 ++ d0), .v128 (n1 ++ n0)])
    (hCont : Pre ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) rest
      (.v128 ((d1 + (n1 >>> 51)) ++ (d0 + (n0 >>> 51))) :: env) k) :
    Pre ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.isaRaw 31138 argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1
    (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns
    (arm64RawSimdEval_usra2d_51 d1 d0 n1 n0) hCont

private theorem trunc32_zext64_ushr51 (x : BitVec 64) :
    ((x >>> 51).truncate 32).zeroExtend 64 = x >>> 51 := by
  bv_solve

private theorem neg_mask64_of_bool (c : Bool) :
    0#64 - ((if c then (1#64 : BitVec 64) else 0#64) &&& 0xff#64) =
      if c then 0xffffffffffffffff#64 else 0#64 := by cases c <;> rfl

private theorem bv64_sel_neg_sub1 (c : Bool) (a b : BitVec 64) :
    ((b &&& (if c then 0xffffffffffffffff#64 else 0#64)) |||
     (a &&& (((if c then 1#64 else 0#64) &&& 0xff#64) - 1#64))) = if c then b else a := by
  cases c <;> simp [BitVec.and_zero, BitVec.or_zero, BitVec.zero_or]

private theorem bb_top_bit_eq (b : BitVec 8) :
    ((((((b.zeroExtend 32) >>> 7).zeroExtend 64).truncate 8).zeroExtend 64) : BitVec 64) =
      if (b.toNat / 128 == 1) then 1#64 else 0#64 := by
  have hb := b.isLt
  have hsh : ((b.zeroExtend 32) >>> 7).toNat = b.toNat / 128 := by
    rw [BitVec.toNat_ushiftRight, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32), Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : b.toNat / 128 = 0 ∨ b.toNat / 128 = 1) with h0 | h1
  · simp only [h0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hsh]; rfl
  · simp only [h1, beq_self_eq_true, ↓reduceIte,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hsh]; rfl

private theorem roData_decompress_ent (pl : LinkPlacement) :
    (RODataAtomLoaded cst16_off180Atom pl ∗
     RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl ∗
     RODataAtomLoaded cst16_off190Atom pl ∗
     RODataAtomLoaded cst16_off1a0Atom pl) ⊢
      (⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
       ptsToU128 (pl.atomAddr cst16_off180Atom.id) .discarded (bias16_k ++ (bias16_0 - 1#64)) ∗
       ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id) .discarded (fe51Bytes fe51EdD) ∗
       ptsToU128 (pl.atomAddr cst16_off190Atom.id) .discarded (0#64 ++ 1#64) ∗
       ptsToU128 (pl.atomAddr cst16_off1a0Atom.id) .discarded (bias16_k ++ bias16_0)) := by
  have h1' := Entails.trans (roData_cst16_off180 pl) (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)
  have h2' := Entails.trans (roData_fe51EdD pl) (AtomSep.pure_sepConj_elim_left fun ⟨_, hb⟩ =>
    AtomSep.pure_sepConj_intro_left (Nat.le_trans hb (by decide +kernel) : _ + 40 ≤ 2 ^ 64) (Entails.refl _))
  have h3' := Entails.trans (roData_cst16_off190 pl) (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)
  have h4' := Entails.trans (roData_cst16_off1a0 pl) (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)
  refine Entails.trans (sepConj_mono h1' (sepConj_mono h2' (sepConj_mono h3' h4'))) ?_
  sep_cancel

private theorem ed51_mid_reslice (p : BitVec 64) (X Y T : Fe51) :
    (ptsToU64 (p + 32#64) .full X.l4 ∗ ptsToU128 (p + 40#64) .full (Y.l1 ++ Y.l0) ∗
     ptsToU128 (p + 56#64) .full (Y.l3 ++ Y.l2) ∗ ptsToU64 (p + 72#64) .full Y.l4 ∗
     ptsToU64 (p + 80#64) .full 1#64 ∗ ptsToU128 (p + 88#64) .full (0#64 ++ 0#64) ∗
     ptsToU128 (p + 104#64) .full (0#64 ++ 0#64) ∗ ptsToU64 (p + 120#64) .full T.l0) =
    (ptsToU128 (p + 32#64) .full (Y.l0 ++ X.l4) ∗ ptsToU128 (p + 48#64) .full (Y.l2 ++ Y.l1) ∗
     ptsToU128 (p + 64#64) .full (Y.l4 ++ Y.l3) ∗ ptsToU128 (p + 80#64) .full (0#64 ++ 1#64) ∗
     ptsToU128 (p + 96#64) .full (0#64 ++ 0#64) ∗ ptsToU128 (p + 112#64) .full (T.l0 ++ 0#64)) := by
  simp only [ptsToU128_pair64, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem ed51_out_join (p : BitVec 64) (X Y T : Fe51) :
    (ptsToU128 p .full (X.l1 ++ X.l0) ∗ ptsToU128 (p + 16#64) .full (X.l3 ++ X.l2) ∗
     ptsToU128 (p + 32#64) .full (Y.l0 ++ X.l4) ∗ ptsToU128 (p + 48#64) .full (Y.l2 ++ Y.l1) ∗
     ptsToU128 (p + 64#64) .full (Y.l4 ++ Y.l3) ∗ ptsToU128 (p + 80#64) .full (0#64 ++ 1#64) ∗
     ptsToU128 (p + 96#64) .full (0#64 ++ 0#64) ∗ ptsToU128 (p + 112#64) .full (T.l0 ++ 0#64) ∗
     ptsToU128 (p + 128#64) .full (T.l2 ++ T.l1) ∗ ptsToU128 (p + 144#64) .full (T.l4 ++ T.l3)) =
    ptsTo p .full (ed51Bytes ⟨X, Y, fe51One, T⟩) := by
  rw [ptsTo_ed51Bytes_eq]; dsimp only [ed51PtsTo, fe51One]
  rw [ptsTo_fe51Bytes_eq p, ptsTo_fe51Bytes_eq (p + 40#64),
      ptsTo_fe51Bytes_eq (p + 80#64), ptsTo_fe51Bytes_eq (p + 120#64)]
  dsimp only [fe51PtsTo]
  simp only [ptsToU128_pair64, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem bupd_sqrt_out_uninit (p : BitVec 64) (isSq : Bool) (r : Fe51) :
    (ptsToU8 p .full (if isSq then 1#8 else 0#8) ∗
     ptsToUninit (p + 1#64) 7 ∗
     ptsTo (p + 8#64) .full (fe51Bytes r)) ⊢ |==> ptsToUninit p 48 := by
  have h1 : ptsToU8 p .full (if isSq then 1#8 else 0#8) ⊢ |==> ptsToUninit p 1 := by
    simpa [ptsToU8] using ptsTo_uninit_of_full p [if isSq then 1#8 else 0#8]
  refine Entails.trans (sepConj_mono h1 (sepConj_mono (AtomSep.bupd_intro _) (fe51_reclaim (p + 8#64) r))) ?_
  refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
  rw [show (48 : Nat) = 1 + (7 + 40) from rfl, ptsToUninit_add (by decide +kernel), ptsToUninit_add (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.refl _

private theorem add_bias16_0_sub1 (x : BitVec 64) : x + (bias16_0 - 1#64) = (x + bias16_0) - 1#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem fe51_cond_neg_props (c : Bool) (x : Fe51) (hx : Fe51Tight x) :
    Fe51Tight (if c then fe51Neg x else x) ∧
    fe51ToFp (if c then fe51Neg x else x) = if c then fpNeg (fe51ToFp x) else fe51ToFp x := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hx, trivial⟩
  · exact fe51Neg_props hx.toWide

private theorem fe51_cond_neg_fold_hi (p : BitVec 64) (c : Bool) (x : Fe51) :
    (ptsToU64 (p + 320#64) .full
        (if c then (bias16_0 - x.l0 &&& mask51) + (bias16_k - x.l4) >>> 51 * 19#64 else x.l0) ∗
     ptsToU128 (p + 328#64) .full
        ((if c then (bias16_k - x.l2 &&& mask51) + (bias16_k - x.l1) >>> 51 else x.l2) ++
         (if c then (bias16_k - x.l1 &&& mask51) + (bias16_0 - x.l0) >>> 51 else x.l1)) ∗
     ptsToU128 (p + 344#64) .full
        ((if c then (bias16_k - x.l4 &&& mask51) + (bias16_k - x.l3) >>> 51 else x.l4) ++
         (if c then (bias16_k - x.l3 &&& mask51) + (bias16_k - x.l2) >>> 51 else x.l3))) =
    (ptsToU128 (p + 320#64) .full ((if c then fe51Neg x else x).l1 ++ (if c then fe51Neg x else x).l0) ∗
     ptsToU128 (p + 336#64) .full ((if c then fe51Neg x else x).l3 ++ (if c then fe51Neg x else x).l2) ∗
     ptsToU64 (p + 352#64) .full (if c then fe51Neg x else x).l4) := by
  have h1 := fe51Bytes_ptsToU128_hi (p + 320#64) .full (if c then fe51Neg x else x)
  have h2 := fe51Bytes_ptsToU128_lo (p + 320#64) .full (if c then fe51Neg x else x)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  rw [← h2, h1]; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl

private def decompressPost (ab : AllocaId → BitVec 64) (sretPtr a0 : BitVec 64)
    (dqIn : Dfrac) (yBytes : List (BitVec 8)) (rets : List Val) : SepProp :=
  |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519EdDecompress_l2.allocas ab ∗
    ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
      optEd51PtsTo sretPtr (decodeEdDalek yBytes) ∗ ptsTo a0 dqIn yBytes)

private theorem decompress_b2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (sretPtr a0 : BitVec 64)
    (dqIn : Dfrac) (yBytes : List (BitVec 8)) (yFe y2 uFe xEven : Fe51)
    (hy_len : yBytes.length = 32) (hab : (ab 0).toNat + 416 ≤ 2 ^ 64)
    (hyFe : fe51FromBytes yBytes = yFe) (hyFe_t : Fe51Tight yFe) (hxEven_t : Fe51Tight xEven)
    (hsqrt_post' : SqrtRatioIPost (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1) true (fe51ToFp xEven)) :
    (ptsToU128 (ab 0) .full (mask51 ++ mask51) ∗
     ptsToU128 (ab 0 + 16#64) .full (bias16_k ++ bias16_k) ∗
     ptsToU128 (ab 0 + 32#64) .full (xEven.l1 ++ xEven.l0) ∗
     ptsToU128 (ab 0 + 48#64) .full (xEven.l3 ++ xEven.l2) ∗
     ptsToU64 (ab 0 + 64#64) .full xEven.l4 ∗
     ptsToU128 (ab 0 + 72#64) .full (yFe.l1 ++ yFe.l0) ∗
     ptsToU128 (ab 0 + 88#64) .full (yFe.l3 ++ yFe.l2) ∗
     ptsToU64 (ab 0 + 104#64) .full yFe.l4 ∗
     ptsToUninit (ab 0 + 112#64) 40 ∗ ptsToUninit (ab 0 + 152#64) 40 ∗
     ptsToUninit (ab 0 + 192#64) 8 ∗ ptsTo (ab 0 + 200#64) .full (fe51Bytes yFe) ∗
     ptsTo (ab 0 + 240#64) .full (fe51Bytes y2) ∗ ptsTo (ab 0 + 280#64) .full (fe51Bytes uFe) ∗
     ptsTo (ab 0 + 320#64) .full (fe51Bytes xEven) ∗ ptsToUninit (ab 0 + 360#64) 8 ∗
     ptsTo (ab 0 + 368#64) .full (fe51Bytes yFe) ∗ ptsToUninit (ab 0 + 408#64) 8 ∗
     ⌜(ab 0).toNat + 416 ≤ 2 ^ 64⌝ ∗
     ptsToU128 (pl.atomAddr cst16_off1a0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
     ptsToUninit sretPtr 168 ∗ ptsTo a0 dqIn yBytes) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased decompressProg (decompressExt pl) {} (fun o _ => onExit o))
        .erased (decompressExt pl) {} c25519EdDecompress_l2 ab
        (decompressPost ab sretPtr a0 dqIn yBytes) (decompressPost ab sretPtr a0 dqIn yBytes)
        (fun o _ => onExit o) 2
        [Val.int .w64 sretPtr, Val.int .w64 a0, Val.int .w64 (ab 0 + 200#64),
         Val.int .w64 (ab 0 + 32#64), Val.int .w64 (ab 0 + 416#64)] := by
  prog_enter
  prog_steps_block
  prog_ext_call! (call_bb pl) => topBit
  refine AtomSep.pure_sepConj_elim_left fun htopBit => ?_
  simp only [bb_top_bit_eq] at htopBit
  obtain ⟨signBit, hsignBit⟩ : ∃ b : Bool, ((yBytes[31]'(by omega)).toNat / 128 == 1) = b := ⟨_, rfl⟩
  rw [hsignBit] at htopBit
  have hsign_eq : signBit = ((leBytesToNat yBytes / 2 ^ 255) % 2 == 1) := by
    rw [← hsignBit, decompress_sign_eq_top_bit hy_len]
  subst htopBit
  have hxEven_320_hi := fe51Bytes_ptsToU128_hi (ab 0 + 320#64) .full xEven
  have hxEven_320_lo := fe51Bytes_ptsToU128_lo (ab 0 + 320#64) .full xEven
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hxEven_320_hi hxEven_320_lo
  sep_rw [hxEven_320_hi]; prog_steps_block
  sep_rw [← hxEven_320_hi, hxEven_320_lo]; prog_steps_block
  sep_rw [← hxEven_320_lo, hxEven_320_hi]; prog_steps_block
  simp only [simd_dup2d, simd_sub2d, simd_and2d, simd_ext_8, simd_umov_d1, ↓reduceIte,
    neg_mask64_of_bool, show (2251799813685247#64 : BitVec 64) = mask51 from rfl,
    sub_bias1_0_and_mask51]
  refine wpOps_isaRaw_usra2d_51 rfl (wpOps_isaRaw_usra2d_51 rfl ?_)
  prog_steps_block
  simp only [Val.encodeLE, simd_bit16b_sel, trunc32_zext64_ushr51, bv64_sel_neg_sub1]
  obtain ⟨xOut, hxOut⟩ : ∃ v, (if signBit then fe51Neg xEven else xEven) = v := ⟨_, rfl⟩
  have ⟨hxOut_t, hxOut_fp⟩ := hxOut ▸ fe51_cond_neg_props signBit xEven hxEven_t
  have hfold_neg := fe51_cond_neg_fold_hi (ab 0) signBit xEven
  rw [hxOut] at hfold_neg; dsimp only [ptsToU128, ptsToU64] at hfold_neg
  sep_rw [hfold_neg]; prog_steps_block
  have hxOut_320_eq := (fe51Bytes_ptsToU128_lo (ab 0 + 320#64) .full xOut).symm
  simp only [ptsToU128, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hxOut_320_eq
  sep_rw [hxOut_320_eq]
  prog_ext_call! (call_mul pl (ab 0 + 152#64, ab 0 + 320#64, ab 0 + 368#64, .full, .full, xOut, yFe)) => _
  · dsimp only []; exact ⟨rfl, rfl, rfl, hxOut_t.toWide, hyFe_t.toWide,
      ab_slot_bnd hab (off := 152) (sz := 40), ab_slot_bnd hab (off := 320) (sz := 40),
      ab_slot_bnd hab (off := 368) (sz := 40)⟩
  dsimp only [mulPost]
  refine unpack_exists_pure fun tOut ⟨htOut_t, htOut_fp⟩ => ?_
  prog_alloca_split (ab 0 + 112#64) into [8, 16, 16]
  prog_alloca_split sretPtr into [8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hyFe_368_lo := fe51Bytes_ptsToU128_lo (ab 0 + 368#64) .full yFe
  have htOut_152_hi := fe51Bytes_ptsToU128_hi (ab 0 + 152#64) .full tOut
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hyFe_368_lo htOut_152_hi
  sep_rw [hyFe_368_lo, htOut_152_hi]; prog_steps_block
  simp only [Val.encodeLE, show (0#128 : BitVec 128) = 0#64 ++ 0#64 from rfl]
  have hmid := ed51_mid_reslice (ab 0 + 32#64) xOut yFe tOut
  simp only [ptsToU128, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hmid
  sep_rw [hmid]
  prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block
  have hyFe_200 := fe51Bytes_ptsToU128_lo (ab 0 + 200#64) .full yFe
  have hy2_240 := fe51Bytes_ptsToU128_lo (ab 0 + 240#64) .full y2
  have hu_280 := fe51Bytes_ptsToU128_lo (ab 0 + 280#64) .full uFe
  have hxOut_320 := fe51Bytes_ptsToU128_lo (ab 0 + 320#64) .full xOut
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hyFe_200 hy2_240 hu_280 hxOut_320
  sep_rw [hyFe_200, hy2_240, hu_280, hxOut_320]
  dsimp only [decompressPost]; prog_reclaim
  rcases decompress_some_valid hy_len hyFe.symm hxEven_t hsqrt_post' hxOut_t
      (hsign_eq ▸ hxOut_fp) htOut_t htOut_fp with ⟨hsome, hEdValid⟩
  have hout := ed51_out_join (sretPtr + 8#64) xOut yFe tOut
  simp only [ptsToU128, BitVec.add_assoc, BitVec.reduceAdd] at hout
  rw [hsome]
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, optEd51PtsTo, ptsToU64, Val.encodeLE]
  refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepConj_mono_right _
    (AtomSep.sepExists_intro _ ⟨xOut, yFe, fe51One, tOut⟩)))
  refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepConj_mono_right _
    (AtomSep.pure_sepConj_intro_left hEdValid (Entails.refl _))))
  rw [← hout]; sep_cancel

/-! ## 2. Top-Level `AbiCallOk` Contract (`decompress_ctx_ok`) -/

/-- Persistent-context `AbiCallOk` contract for `CompressedEdwardsY::decompress`. -/
theorem decompress_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (yBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded decompressAtom pl)
    (hro180 : ctx ⊢ RODataAtomLoaded cst16_off180Atom pl)
    (hroEdD : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl)
    (hro190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hro1a0 : ctx ⊢ RODataAtomLoaded cst16_off1a0Atom pl)
    (hven : ∀ off ∈ decompressCallOffsets, pl.veneerAt decompressAtom.id off = none)
    (hpow2k_ok : ∀ dst src dqSrc fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqSrc fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hsqrt_ok : ∀ dst uPtr vPtr dqU dqV u v,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId)
        ctx (fe51SqrtRatioISpec dst uPtr vPtr dqU dqV u v))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr decompressAtom.id) ctx
      (decompressSpec outPtr inPtr dqIn yBytes) := by
  have hrmem : ∀ r ∈ decompressAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ decompressCallOffsets := by decide +kernel
  have hVenLoaded : ctx ⊢ AtomVeneersLoaded decompressAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (hrmem r hr hk))
  have hExtSound : Arm64ExtSound onExit ctx (decompressExt pl) decompressStackOf .sysv := by
    refine arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCallFam_abiCallOk_gpr
        (arm64ExtSound_withCallFam_sret
          (arm64ExtSound_withCallFam_sret
            (arm64ExtSound_empty (decompressSymAddr pl) c25519EdDecompress_ccTable decompressStackOf)
            rfl (fun _ => Nat.le_refl _)
            (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
            (fun p => hpow2k_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
          rfl (fun _ => Nat.le_refl _)
          (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
          (fun p => hmul_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2))
        rfl (fun _ => Nat.le_refl _)
        (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
        (fun p => hsqrt_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2))
      rfl (Nat.le_refl _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hbb_ok
  have hLinked : Arm64ProgLinked onExit ctx decompressProg (decompressExt pl) decompressStackOf .sysv := by
    refine (arm64ProgLinked_empty hExtSound).add rfl (fun envCtx hSym _ hCc hEnvCalls => ?_)
    refine c25519EdDecompress_lowerSoundWith onExit pl ctx envCtx 1760
      (fun d => decompressStackOf d.sym) hcode hVenLoaded
      (by intro d hd; simp only [c25519EdDecompress_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel)
      (fun desc calleeCc sig spec hDesc hLk hSig hCall => ?_)
      (fun desc hDesc => ?_)
      (fun desc hDesc => ?_)
    · simp only [c25519EdDecompress_hints, List.mem_cons, List.not_mem_nil, or_false] at hDesc
      rcases hDesc with rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;>
        simpa [decompressExt, decompressSymAddr, Arm64EnvCtx.withCall_symAddr,
          Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty,
          LinkPlacement.resolveTarget_sym_zero, LinkPlacement.resolveTarget_atom_zero,
          fe51Pow2kSym, fe51MulSym, subtleBlackBoxU8Sym] using
          hEnvCalls _ _ calleeCc sig spec hLk hSig hCall
    · simp only [c25519EdDecompress_hints, List.mem_cons, List.not_mem_nil, or_false] at hDesc
      rcases hDesc with rfl
      rw [hSym]; dsimp only [decompressExt, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
        Arm64EnvCtx.empty, decompressSymAddr]
      exact (LinkPlacement.resolveTarget_atom_zero pl _).symm
    · simp only [c25519EdDecompress_hints, List.mem_cons, List.not_mem_nil, or_false] at hDesc
      rcases hDesc with rfl | rfl | rfl <;> (
        rw [hSym]; dsimp only [decompressExt, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
          Arm64EnvCtx.empty, decompressSymAddr]
        change _ + 0#64 = _
        rw [BitVec.add_zero]; exact (LinkPlacement.resolveTarget_atom_zero pl _).symm)
  refine abiCallOk_of_wpProgCall_sret_first (P := decompressProg) (ext := decompressExt pl)
    (tp := 0#64) (stackOf := decompressStackOf) (sym := 8) (ccId := 0) (nArgs := 1)
    hLinked rfl (Nat.le_refl _)
    (fun sret xs => match xs with
      | [a0] =>
          ⌜sret = outPtr ∧ a0 = inPtr ∧ yBytes.length = 32 ∧
            outPtr.toNat + 168 ≤ 2 ^ 64 ∧ inPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToUninit outPtr 168 ∗ ptsTo inPtr dqIn yBytes
      | _ => ⌜False⌝)
    (fun _ _ => optEd51PtsTo outPtr (decodeEdDalek yBytes) ∗ ptsTo inPtr dqIn yBytes)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro sretPtr xs hLen
  rcases xs with _ | ⟨a0, _ | _⟩ <;> try simp at hLen
  have hro := Entails.trans
    (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hro180
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hroEdD
        (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hro190 hro1a0))))))
    (roData_decompress_ent pl)
  refine Entails.trans (sepConj_mono hro (Entails.refl _)) ?_
  dsimp only []
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hEdD_bnd => ?_
  rw [AtomSep.sepConj_comm]
  repeat rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨rfl, rfl, hy_len, hout_bnd, hin_bnd⟩ => ?_
  prog_inline; intro ab _
  prog_alloca_split (ab 0) into [16, 16, 40, 16, 16, 8, 40, 40, 8, 8, 8, 8, 8, 8, 40, 8, 16, 16, 16, 16, 8, 8, 48]
  have hPullPure : ∀ {φ : Prop} {P R Q : SepProp},
      P = (⌜φ⌝ ∗ R) → (φ → P ⊢ Q) → P ⊢ Q := by
    intro φ P R Q hEq h; rw [hEq]
    exact AtomSep.pure_sepConj_elim_left fun hp =>
      Entails.trans (AtomSep.pure_sepConj_intro_left hp (Entails.refl _)) (hEq ▸ h hp)
  refine hPullPure (φ := (ab 0).toNat + 416 ≤ 2 ^ 64) (by sep_perm) fun hab => ?_
  prog_enter; prog_steps_block
  simp only [ProofLib.Core.V5.val_decodeLE_w64_slice, ProofLib.Core.V5.evalCorePureOp_bin,
    ProofLib.V4.evalBinOp, Val.encodeLE,
    show (2251799813685247#64 : BitVec 64) = mask51 from rfl,
    show ((3#64).toNat % 64) = 3 from rfl, show ((6#64).toNat % 64) = 6 from rfl,
    show ((1#64).toNat % 64) = 1 from rfl, show ((12#64).toNat % 64) = 12 from rfl]
  obtain ⟨yFe, hyFe⟩ : ∃ v, fe51FromBytes yBytes = v := ⟨_, rfl⟩
  have hyFe_t : Fe51Tight yFe := hyFe ▸ fe51FromBytes_tight yBytes
  have hfold_yFe := (ptsTo_fe51Bytes_eq (ab 0 + 200#64) .full yFe).symm
  conv at hfold_yFe => lhs; rw [← hyFe]; dsimp only [fe51PtsTo, fe51FromBytes, ptsToU64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_yFe
  sep_rw [hfold_yFe]
  prog_ext_call! (call_pow2k pl (ab 0 + 240#64, ab 0 + 200#64, .full, yFe, 1)) => _
  · dsimp only []; exact ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, hyFe_t.toWide,
      ab_slot_bnd hab (off := 240) (sz := 40), ab_slot_bnd hab (off := 200) (sz := 40)⟩
  dsimp only [pow2kPost]
  refine unpack_exists_pure fun y2 ⟨hy2_t, hy2_fp⟩ => ?_
  have hy2_hi := fe51Bytes_ptsToU128_hi (ab 0 + 240#64) .full y2
  have hy2_lo := fe51Bytes_ptsToU128_lo (ab 0 + 240#64) .full y2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hy2_hi hy2_lo
  sep_rw [hy2_hi]; prog_steps_block
  sep_rw [← hy2_hi, hy2_lo]; prog_steps_block
  simp only [simd_dup2d, simd_add2d, simd_and2d, simd_ext_8, simd_umov_d1, simd_trunc64_append,
    ↓reduceIte, Val.encodeLE, show (36028797018963952#64 : BitVec 64) = bias16_k from rfl]
  refine wpOps_isaRaw_usra2d_51 rfl ?_
  prog_steps_block
  refine wpOps_isaRaw_usra2d_51 rfl ?_
  prog_steps_block
  simp only [Val.encodeLE, trunc32_zext64_ushr51, add_bias16_0_sub1]
  obtain ⟨uFe, huFe⟩ : ∃ v, fe51Sub y2 fe51One = v := ⟨_, rfl⟩
  have ⟨hu_t, hu_fp⟩ : Fe51Tight uFe ∧ fe51ToFp uFe = fpSub (fe51ToFp y2) (fe51ToFp fe51One) :=
    huFe ▸ fe51Sub_props hy2_t.toWide fe51One_tight.toWide
  have hfold_u := (fe51Bytes_ptsToU128_hi (ab 0 + 280#64) .full uFe).symm
  conv at hfold_u => lhs; rw [← huFe]; dsimp only [fe51Sub, fe51One, fe51WeakReduce, ptsToU64, ptsToU128]
  simp only [BitVec.sub_zero, BitVec.add_assoc, BitVec.reduceAdd] at hfold_u
  sep_rw [hfold_u, ← hy2_lo]
  prog_ext_call! (call_mul pl (ab 0 + 32#64, ab 0 + 240#64,
    pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id, .full, .discarded, y2, fe51EdD)) => _
  · dsimp only []; exact ⟨rfl, rfl, rfl, hy2_t.toWide, fe51EdD_tight.toWide,
      ab_slot_bnd hab (off := 32) (sz := 40), ab_slot_bnd hab (off := 240) (sz := 40), hEdD_bnd⟩
  dsimp only [mulPost]
  refine unpack_exists_pure fun dy2 ⟨hdy2_t, hdy2_fp⟩ => ?_
  have hdy2_lo := fe51Bytes_ptsToU128_lo (ab 0 + 32#64) .full dy2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdy2_lo
  sep_rw [hdy2_lo]; prog_steps_block; prog_enter; prog_steps_block
  simp only [Val.encodeLE, simd_add2d, BitVec.add_zero]
  obtain ⟨vFe, hvFe⟩ : ∃ v, fe51Add dy2 fe51One = v := ⟨_, rfl⟩
  have ⟨hv_w, hv_fp⟩ : Fe51Wide vFe ∧ fe51ToFp vFe = fpAdd (fe51ToFp dy2) (fe51ToFp fe51One) :=
    hvFe ▸ fe51Add_wide_of_tight hdy2_t fe51One_tight
  have hfold_v := (fe51Bytes_ptsToU128_lo (ab 0 + 320#64) .full vFe).symm
  conv at hfold_v => lhs; rw [← hvFe]; dsimp only [fe51Add, fe51One, ptsToU128, ptsToU64]
  simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at hfold_v
  sep_rw [hfold_v]
  prog_ext_call! (call_sqrt pl (ab 0 + 368#64, ab 0 + 280#64, ab 0 + 320#64, .full, .full, uFe, vFe)) => _
  · dsimp only []; exact ⟨rfl, rfl, rfl, hu_t.toWide, hv_w,
      ab_slot_bnd hab (off := 368) (sz := 48), ab_slot_bnd hab (off := 280) (sz := 40),
      ab_slot_bnd hab (off := 320) (sz := 40)⟩
  dsimp only [sqrtPost]
  rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun isSq => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun xEven => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hxEven_t, hsqrt_post⟩ => ?_
  have hsqrt_post' : SqrtRatioIPost (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1) isSq (fe51ToFp xEven) := by
    have hmul_comm : fpMul (fpSq (fe51ToFp yFe)) edD = fpMul edD (fpSq (fe51ToFp yFe)) := by
      dsimp only [fpMul]; rw [Nat.mul_comm]
    rwa [hu_fp, hv_fp, hdy2_fp, hy2_fp, iterFpSq_one, fe51ToFp_one, fe51ToFp_edD, hmul_comm] at hsqrt_post
  -- Shuffle `xEven` & `yFe` copies in `ab 0`, read `isSq` byte
  have hxEven_376_lo := fe51Bytes_ptsToU128_lo (ab 0 + 376#64) .full xEven
  have hyFe_200_lo := fe51Bytes_ptsToU128_lo (ab 0 + 200#64) .full yFe
  have hvFe_320_lo := fe51Bytes_ptsToU128_lo (ab 0 + 320#64) .full vFe
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hxEven_376_lo hyFe_200_lo hvFe_320_lo
  sep_rw [hxEven_376_lo, hyFe_200_lo, hvFe_320_lo]
  prog_steps_block
  -- Reclaim sqrt output slot at `ab 0 + 368#64` (48B) so `yFe` copy can be stored there
  sep_rw [← hxEven_376_lo]
  have hBupdElim : ∀ {P P' Q : SepProp}
      [h : AtomSep.IPM.ElimBupd (L := AtomSep.IPM.instIpmLogicAtomSep) Q],
      (P ⊢ |==> P') → (P' ⊢ Q) → (P ⊢ Q) := fun {P P' Q} h hU hQ =>
    Entails.trans hU (Entails.trans (AtomSep.bupd_mono hQ)
      (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep Q h))
  refine hBupdElim (P' := ptsToUninit (ab 0 + 368#64) 48 ∗ _)
    (by
      refine Entails.trans (Entails.of_eq (by sep_perm))
        (Entails.trans (sepConj_mono (bupd_sqrt_out_uninit (ab 0 + 368#64) isSq xEven) (AtomSep.bupd_intro _))
          (AtomSep.bupd_sepConj _ _))) ?_
  prog_alloca_split (ab 0 + 368#64) into [16, 16, 8, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  cases isSq with
  | false =>
    prog_branch_true
    prog_alloca_split sretPtr into [8, 160]
    prog_enter; prog_steps_block; prog_enter; prog_steps_block
    have hy2_240 := fe51Bytes_ptsToU128_lo (ab 0 + 240#64) .full y2
    have hu_280 := fe51Bytes_ptsToU128_lo (ab 0 + 280#64) .full uFe
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hy2_240 hu_280
    sep_rw [hy2_240, hu_280]
    prog_reclaim
    have hnone := decompress_none_eq hy_len hyFe.symm hsqrt_post'
    rw [hnone]
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, optEd51PtsTo, ptsToU64, Val.encodeLE]
    sep_cancel
  | true =>
    prog_branch_false
    simp only [Val.encodeLE]
    have hxEven_320 := (fe51Bytes_ptsToU128_lo (ab 0 + 320#64) .full xEven).symm
    have hyFe_368 := (fe51Bytes_ptsToU128_lo (ab 0 + 368#64) .full yFe).symm
    simp only [ptsToU128, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hxEven_320 hyFe_368
    sep_rw [← hyFe_200_lo, hxEven_320, hyFe_368]
    refine Entails.trans ?_
      (decompress_b2_ok ab sretPtr a0 dqIn yBytes yFe y2 uFe xEven hy_len hab hyFe hyFe_t hxEven_t hsqrt_post')
    dsimp only [ptsToU128, ptsToU64]; sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCompress
