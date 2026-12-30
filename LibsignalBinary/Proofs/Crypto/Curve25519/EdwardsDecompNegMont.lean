/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.C25519V5EdNegDecomp
import GeneratedLean.VDec.C25519V5EdToMontDecomp
import GeneratedLean.VDec.C25519V5EdCompressDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# Verification of `EdwardsPoint::{neg, to_montgomery, compress}` (`EdwardsDecompNegMont`)

Proves `0-sorry` `AbiCallOk` contracts (`edwards_neg_ctx_ok`, `edwards_to_montgomery_ctx_ok`,
`edwards_compress_ctx_ok`) in `LibsignalBinary` purely via ProofLib V5 (`ProofLib.Arm64.V5`)
against `C25519V5EdNegDecomp`, `C25519V5EdToMontDecomp`, and `C25519V5EdCompressDecomp`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMont

open Arm64.Process (ProcessOutcome)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToUninit_add sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded)
open VerifiedLibraries.Common (EdPoint edNeg edOnCurve encodeEd natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom
  cst16_off9b0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51ToFp Fe51Wide Fe51Tight
  fe51WeakReduce fe51Add fe51Add_wide_of_tight fe51Neg fe51Sub fe51Sub_props
  fe51Quot packLimbs51ToBytes32
  subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym subtleBlackBoxU8Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (umaddl_ushr51_19)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  inv_chain_eq fe51_is_negative_bit fe51Bytes_ptsToU128_lo fe51Bytes_ptsToU128_hi
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ptsTo_ed51Bytes_eq Ed51Valid edToMontU
  edwardsCompressSpec edwardsToMontgomerySpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec edwardsNegSpec
  edwardsToMontgomeryCallOffsets edwardsCompressCallOffsets
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (
  roData_cst16_off9b0 ed51Valid_to_montgomery ed51Valid_neg
  ed51Valid_affine_coords compress_set_sign_eq_encodeEd
)
open ProofLib.V4 (Val)
open ProofLib.Arm64.V4 (Arm64EnvCtx)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_sret_first
)
open GeneratedLean.VDec.C25519V5EdNegDecomp (
  c25519EdNeg_cc c25519EdNeg_ccTable c25519EdNeg_hints
  c25519EdNeg_l1 c25519EdNeg_atom_ok c25519EdNeg_no_tpidr
)
open GeneratedLean.VDec.C25519V5EdToMontDecomp (
  c25519EdToMont_cc c25519EdToMont_ccTable c25519EdToMont_hints
  c25519EdToMont_l1 c25519EdToMont_atom_ok c25519EdToMont_no_tpidr
)
open GeneratedLean.VDec.C25519V5EdCompressDecomp (
  c25519EdCompress_cc c25519EdCompress_ccTable c25519EdCompress_hints
  c25519EdCompress_l1 c25519EdCompress_atom_ok c25519EdCompress_no_tpidr
)

/-! ## 1. Abbreviations & Shared Helpers -/

private abbrev negAtom :=
  rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom
private abbrev toMontAtom :=
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
private abbrev compressAtom :=
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom
private abbrev pow22501Atom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom

private theorem atomVeneersLoaded_of_offsets {ctx : SepProp} {a : AtomSep.ObjLink.CodeAtom}
    {pl : LinkPlacement} (offs : List Nat)
    (hsub : ∀ r ∈ a.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ offs)
    (hven : ∀ off ∈ offs, pl.veneerAt a.id off = none) :
    ctx ⊢ AtomVeneersLoaded a pl :=
  AtomSep.Entails.trans (by sep_cancel)
    (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (hsub r hr hk))

private theorem resolveTarget_atom0 (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

private theorem resolveTarget_sym0 (pl : LinkPlacement) (s : String) :
    pl.resolveTarget (.sym s false) 0 = pl.symAddr s := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

/-! ## 2. `<EdwardsPoint as Neg>::neg` (`edwards_neg_ctx_ok`) -/

private theorem ed51Bytes_split_fields (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (fe51Bytes pt.X) ∗ ptsTo (p + 40#64) dq (fe51Bytes pt.Y) ∗
       ptsTo (p + 80#64) dq (fe51Bytes pt.Z) ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51Bytes_eq]; rfl

private theorem fe51Bytes_eq_u64x5 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes64 fe.l0) ∗ ptsTo (p + 8#64) dq (Arm64.leBytes64 fe.l1) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes64 fe.l2) ∗ ptsTo (p + 24#64) dq (Arm64.leBytes64 fe.l3) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4)) :=
  Field51Base.ptsTo_fe51Bytes_eq p dq fe

private theorem fe51Bytes_eq_q_lo (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4)) :=
  fe51Bytes_ptsToU128_lo p dq fe

private theorem fe51Bytes_eq_q_hi (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes64 fe.l0) ∗
       ptsTo (p + 8#64) dq (Arm64.leBytes128 (fe.l2 ++ fe.l1)) ∗
       ptsTo (p + 24#64) dq (Arm64.leBytes128 (fe.l4 ++ fe.l3))) :=
  fe51Bytes_ptsToU128_hi p dq fe

private theorem fe51Bytes_eq_q_mid (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes64 fe.l2) ∗
       ptsTo (p + 24#64) dq (Arm64.leBytes128 (fe.l4 ++ fe.l3))) := by
  rw [fe51Bytes_eq_u64x5, AtomSep.Pure.leBytes128_append64, AtomSep.Pure.leBytes128_append64]
  rw [AtomSep.ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]),
      AtomSep.ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]
  simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem edwards_neg_out_split (p : BitVec 64) :
    ptsToUninit p 160 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 16 ∗
       ptsToUninit (p + 40#64) 16 ∗ ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 8 ∗
       ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 8 ∗
       ptsToUninit (p + 120#64) 8 ∗ ptsToUninit (p + 128#64) 16 ∗ ptsToUninit (p + 144#64) 16) := by
  rw [show (160 : Nat) = 8 + (16 + (16 + (16 + (16 + (8 + (16 + (16 + (8 + (8 + (16 + 16)))))))))) from rfl]
  iterate 11 (rw [ptsToUninit_add (by decide +kernel)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem edwards_neg_out_join (p : BitVec 64) (X Y Z T : Fe51) :
    ptsTo p .full (ed51Bytes ⟨X, Y, Z, T⟩) =
      (ptsTo p .full (Arm64.leBytes64 X.l0) ∗
       ptsTo (p + 8#64) .full (Arm64.leBytes128 (X.l2 ++ X.l1)) ∗
       ptsTo (p + 24#64) .full (Arm64.leBytes128 (X.l4 ++ X.l3)) ∗
       ptsTo (p + 40#64) .full (Arm64.leBytes128 (Y.l1 ++ Y.l0)) ∗
       ptsTo (p + 56#64) .full (Arm64.leBytes128 (Y.l3 ++ Y.l2)) ∗
       ptsTo (p + 72#64) .full (Arm64.leBytes64 Y.l4) ∗
       ptsTo (p + 80#64) .full (Arm64.leBytes128 (Z.l1 ++ Z.l0)) ∗
       ptsTo (p + 96#64) .full (Arm64.leBytes128 (Z.l3 ++ Z.l2)) ∗
       ptsTo (p + 112#64) .full (Arm64.leBytes64 Z.l4) ∗
       ptsTo (p + 120#64) .full (Arm64.leBytes64 T.l0) ∗
       ptsTo (p + 128#64) .full (Arm64.leBytes128 (T.l2 ++ T.l1)) ∗
       ptsTo (p + 144#64) .full (Arm64.leBytes128 (T.l4 ++ T.l3))) := by
  rw [ed51Bytes_split_fields, fe51Bytes_eq_q_hi p .full X, fe51Bytes_eq_q_lo (p + 40#64) .full Y,
      fe51Bytes_eq_q_lo (p + 80#64) .full Z, fe51Bytes_eq_q_hi (p + 120#64) .full T]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem arm64RawSimdEval_usra2d51 (vd vn : BitVec 128) :
    ProofLib.Arm64.V4.arm64RawSimdEval 31138 [.v128 vd, .v128 vn] =
      some [.v128 (AtomSep.Pure.simdUsra64 vd vn 51)] := by
  have h0 : ProofLib.Arm64.V4.SimdRawKey.ofRawId? 31138 =
      some (.immShift true true 9#4 5#3 2#5) := by decide +kernel
  have h1 : ProofLib.Arm64.V4.simdImmShiftValid true true 9#4 2#5 = true := by decide +kernel
  have h2 : ProofLib.Arm64.V4.simdImmShiftReadsRd true true 2#5 = true := by decide +kernel
  simp only [ProofLib.Arm64.V4.arm64RawSimdEval, h0, h1, h2, ↓reduceIte,
    ProofLib.Arm64.V4.evalSimdImmShiftVal]
  dsimp [AsmCore.evalSimdImmShiftNonZeroExt, Except.toOption, Option.map]
  simp only [Bool.or_false, AtomSep.zipSimdLanes_usra_2d]

private theorem wpOps_isaRaw_usra2d51
    {A : ProofLib.V4.V4Arch SepProp} [ProofLib.Arm64.V5.HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {vd vn : BitVec 128}
    (hIns : ProofLib.V4.envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (AtomSep.Pure.simdUsra64 vd vn 51) :: env) k) :
    P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit (.isaRaw 31138 argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1
    (id := 31138) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns (arm64RawSimdEval_usra2d51 vd vn) hCont

private theorem mapSimdLanes_dup2d_v5 (v : BitVec 64) :
    Arm64.mapSimdLanes true 64 0#128 (fun _ => BitVec.zeroExtend 128 v &&& (1#128 <<< 64 - 1#128)) =
      v ++ v := by
  rw [AtomSep.mapSimdLanes_true_64]
  dsimp [List.range, List.range.loop, List.foldl]
  bv_solve

private theorem zipSimdLanes_sub2d (a1 a0 b1 b0 : BitVec 64) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a - b) =
      (a1 - b1) ++ (a0 - b0) := by
  rw [AtomSep.zipSimdLanes_true_64]
  dsimp [List.range, List.range.loop, List.foldl]
  bv_solve

private theorem simdUsra64_lanes (a1 a0 b1 b0 : BitVec 64) :
    AtomSep.Pure.simdUsra64 (a1 ++ a0) (b1 ++ b0) 51 =
      (a1 + (b1 >>> 51)) ++ (a0 + (b0 >>> 51)) := by
  have h0 := AtomSep.Pure.lane64_simdUsra64 (a1 ++ a0) (b1 ++ b0) 51 (i := 0) (by omega)
  have h1 := AtomSep.Pure.lane64_simdUsra64 (a1 ++ a0) (b1 ++ b0) 51 (i := 1) (by omega)
  simp only [AtomSep.Pure.lane64, Nat.zero_mul, Nat.one_mul] at h0 h1
  have h0' : (AtomSep.Pure.simdUsra64 (a1 ++ a0) (b1 ++ b0) 51).truncate 64 = a0 + (b0 >>> 51) := by
    simpa [BitVec.ushiftRight_zero, show (a1 ++ a0).truncate 64 = a0 by bv_solve,
      show (b1 ++ b0).truncate 64 = b0 by bv_solve] using h0
  have h1' : (AtomSep.Pure.simdUsra64 (a1 ++ a0) (b1 ++ b0) 51 >>> 64).truncate 64 = a1 + (b1 >>> 51) := by
    simpa [show ((a1 ++ a0) >>> 64).truncate 64 = a1 by bv_solve,
      show ((b1 ++ b0) >>> 64).truncate 64 = b1 by bv_solve] using h1
  bv_solve

private theorem trunc64_getSimdLane1 (a1 a0 : BitVec 64) :
    BitVec.truncate 64 (Arm64.getSimdLane (a1 ++ a0) 64 1) = a1 := by
  unfold Arm64.getSimdLane; bv_solve

private theorem trunc64_append (a1 a0 : BitVec 64) :
    BitVec.truncate 64 (a1 ++ a0) = a0 := by bv_solve

private theorem and_append64 (a1 a0 b1 b0 : BitVec 64) :
    (a1 ++ a0) &&& (b1 ++ b0) = (a1 &&& b1) ++ (a0 &&& b0) := by bv_solve

private theorem evalSimdExtVal_8 (a1 a0 b1 b0 : BitVec 64) :
    ProofLib.Arm64.V4.evalSimdExtVal true 8#4 (a1 ++ a0) (b1 ++ b0) = b0 ++ a1 := by
  unfold ProofLib.Arm64.V4.evalSimdExtVal; bv_solve

private theorem word128_take16_leBytes128 (v : BitVec 128) :
    AsmCore.word128OfBytesLE (List.take 16 (AsmCore.leBytes128 v)) 0 = v := by
  rw [List.take_of_length_le (by simp)]
  exact AtomSep.Pure.word128OfBytesLE_leBytes128 v

private def negSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.atomAddr cst16_off9b0Atom.id
  | _ => pl.atomAddr negAtom.id

private def negStackOf : ProofLib.V4.SymId → Nat
  | _ => 0

private def negExt (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty (negSymAddr pl) c25519EdNeg_ccTable

private def negProg : MidProg :=
  MidProg.add MidProg.empty 1
    { cc := 0
      fn := c25519EdNeg_l1
      abPred := ProofLib.Arm64.V4.FrameChunksAbLayout c25519EdNeg_hints.frameSize
        c25519EdNeg_hints.chunks }

theorem edwards_neg_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off9b0Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom.id)
      ctx (edwardsNegSpec outPtr selfPtr dqSelf pt P) := by
  have hvenL : ctx ⊢ AtomVeneersLoaded negAtom pl :=
    atomVeneersLoaded_of_offsets [] (by decide +kernel) (fun _ h => nomatch h)
  have hExt : Arm64ExtSound onExit ctx (negExt pl) negStackOf .sysv :=
    arm64ExtSound_empty (negSymAddr pl) c25519EdNeg_ccTable negStackOf
  have hLink : Arm64ProgLinked onExit ctx negProg (negExt pl) negStackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) fun envCtx hSym _ _ _ => ?_
    refine ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit negAtom pl ctx
      c25519EdNeg_ccTable c25519EdNeg_cc c25519EdNeg_hints c25519EdNeg_l1 envCtx
      0 (fun _ => 0) rfl (fun _ h => h) hcode hvenL
      c25519EdNeg_atom_ok c25519EdNeg_no_tpidr (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
      (hDataRefs := ?_)
    intro desc hmem
    simp only [c25519EdNeg_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    rw [resolveTarget_atom0]
    simp only [hSym, negExt, Arm64EnvCtx.empty, negSymAddr,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  refine abiCallOk_of_wpProgCall_sret_first (sym := 1) (ccId := 0) (nArgs := 1) (tp := 0#64)
    hLink (by rfl) (Nat.le_refl _)
    (fun sretPtr xs => match xs with
      | [x0] =>
        ⌜sretPtr = outPtr ∧ x0 = selfPtr ∧ Ed51Valid pt P ∧
          outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
        ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)
      | _ => ⌜False⌝)
    (fun _ _ =>
      (AtomSep.sepExists fun out : Ed51Point =>
        ⌜Ed51Valid out (edNeg P)⌝ ∗ ptsTo outPtr .full (ed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sretPtr xs hxs
  rcases xs with _ | ⟨x0, _ | _⟩
  · cases hxs
  · prog_inline; intro ab _hab
    dsimp only []
    ipm enter as [hctx, [pure hp, hout, hself]]
    rcases hp with ⟨hOutEq, hSelfEq, hV, hout_bnd, hself_bnd⟩
    subst hOutEq; subst hSelfEq
    ipm have [pure _hro_p, hro_pts] consuming hctx by Entails.trans hro (roData_cst16_off9b0 pl)
    have hro_eq :
        ptsTo (pl.atomAddr cst16_off9b0Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) =
        ptsTo ((ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased negProg (negExt pl) {}
            (fun o _ => onExit o)).symAddr (negExt pl) 0)
          .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) := rfl
    ipm have hro_pts' consuming hro_pts by AtomSep.Entails.of_eq hro_eq
    have hSelf_split : ptsTo x0 dqSelf (ed51Bytes pt) =
        (ptsTo x0 dqSelf (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
         ptsTo (x0 + 16#64) dqSelf (Arm64.leBytes64 pt.X.l2) ∗
         ptsTo (x0 + 24#64) dqSelf (Arm64.leBytes128 (pt.X.l4 ++ pt.X.l3)) ∗
         ptsTo (x0 + 40#64) dqSelf (Arm64.leBytes128 (pt.Y.l1 ++ pt.Y.l0)) ∗
         ptsTo (x0 + 56#64) dqSelf (Arm64.leBytes128 (pt.Y.l3 ++ pt.Y.l2)) ∗
         ptsTo (x0 + 72#64) dqSelf (Arm64.leBytes64 pt.Y.l4) ∗
         ptsTo (x0 + 80#64) dqSelf (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
         ptsTo (x0 + 96#64) dqSelf (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
         ptsTo (x0 + 112#64) dqSelf (Arm64.leBytes64 pt.Z.l4) ∗
         ptsTo (x0 + 120#64) dqSelf (Arm64.leBytes64 pt.T.l0) ∗
         ptsTo (x0 + 128#64) dqSelf (Arm64.leBytes128 (pt.T.l2 ++ pt.T.l1)) ∗
         ptsTo (x0 + 144#64) dqSelf (Arm64.leBytes128 (pt.T.l4 ++ pt.T.l3))) := by
      rw [ed51Bytes_split_fields, fe51Bytes_eq_q_mid x0, fe51Bytes_eq_q_lo (x0 + 40#64),
          fe51Bytes_eq_q_lo (x0 + 80#64), fe51Bytes_eq_q_hi (x0 + 120#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    have hX_retile :
        ptsTo x0 dqSelf (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
        ptsTo (x0 + 16#64) dqSelf (Arm64.leBytes64 pt.X.l2) ∗
        ptsTo (x0 + 24#64) dqSelf (Arm64.leBytes128 (pt.X.l4 ++ pt.X.l3)) =
        (ptsTo x0 dqSelf (Arm64.leBytes64 pt.X.l0) ∗
         ptsTo (x0 + 8#64) dqSelf (Arm64.leBytes128 (pt.X.l2 ++ pt.X.l1)) ∗
         ptsTo (x0 + 24#64) dqSelf (Arm64.leBytes128 (pt.X.l4 ++ pt.X.l3))) :=
      (fe51Bytes_eq_q_mid x0 dqSelf pt.X).symm.trans (fe51Bytes_eq_q_hi x0 dqSelf pt.X)
    have hT_retile :
        ptsTo (x0 + 120#64) dqSelf (Arm64.leBytes64 pt.T.l0) ∗
        ptsTo (x0 + 128#64) dqSelf (Arm64.leBytes128 (pt.T.l2 ++ pt.T.l1)) ∗
        ptsTo (x0 + 144#64) dqSelf (Arm64.leBytes128 (pt.T.l4 ++ pt.T.l3)) =
        (ptsTo (x0 + 120#64) dqSelf (Arm64.leBytes128 (pt.T.l1 ++ pt.T.l0)) ∗
         ptsTo (x0 + 136#64) dqSelf (Arm64.leBytes64 pt.T.l2) ∗
         ptsTo (x0 + 144#64) dqSelf (Arm64.leBytes128 (pt.T.l4 ++ pt.T.l3))) := by
      have h1 := fe51Bytes_eq_q_hi (x0 + 120#64) dqSelf pt.T
      have h2 := fe51Bytes_eq_q_mid (x0 + 120#64) dqSelf pt.T
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
      exact h1.symm.trans h2
    ipm have [hX0, hX16, hX24, hY0, hY16, hY32, hZ0, hZ16, hZ32, hT0, hT8, hT24]
      consuming hself by AtomSep.Entails.of_eq hSelf_split
    ipm have [ho0, ho8, ho24, ho40, ho56, ho72, ho80, ho96, ho112, ho120, ho128, ho144]
      consuming hout by AtomSep.Entails.of_eq (edwards_neg_out_split sretPtr)
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm have [hX0', hX8', hX24'] consuming [hX0, hX16, hX24] by AtomSep.Entails.of_eq hX_retile
    v5_ipm_do prog_steps_block
    ipm have [hT0', hT16', hT24'] consuming [hT0, hT8, hT24] by AtomSep.Entails.of_eq hT_retile
    v5_ipm_do prog_steps_block
    v5_ipm_do (apply wpOps_isaRaw_usra2d51 (hIns := rfl); prog_steps_block)
    v5_ipm_do (apply wpOps_isaRaw_usra2d51 (hIns := rfl); prog_steps_block)
    v5_ipm_do (apply wpOps_isaRaw_usra2d51 (hIns := rfl); prog_steps_block)
    v5_ipm_do (apply wpOps_isaRaw_usra2d51 (hIns := rfl); prog_steps_block)
    ipm have [hX0, hX16, hX24] consuming [hX0', hX8', hX24'] by AtomSep.Entails.of_eq hX_retile.symm
    ipm have [hT0, hT8, hT24] consuming [hT0', hT16', hT24'] by AtomSep.Entails.of_eq hT_retile.symm
    ipm have hSelfDone consuming [hX0, hX16, hX24, hY0, hY16, hY32, hZ0, hZ16, hZ32, hT0, hT8, hT24]
      by AtomSep.Entails.of_eq hSelf_split.symm
    ipm exit
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, Val.as64, Val.as128]
    refine AtomSep.Entails.trans (Q :=
      (AtomSep.sepExists fun out : Ed51Point =>
        ⌜Ed51Valid out (edNeg P)⌝ ∗ ptsTo sretPtr .full (ed51Bytes out)) ∗
      ptsTo x0 dqSelf (ed51Bytes pt)) ?_ Entails.rfl
    have hpack :
        ptsTo sretPtr .full (Arm64.leBytes64 (fe51Neg pt.X).l0) ∗
        ptsTo (sretPtr + 8#64) .full (Arm64.leBytes128 ((fe51Neg pt.X).l2 ++ (fe51Neg pt.X).l1)) ∗
        ptsTo (sretPtr + 24#64) .full (Arm64.leBytes128 ((fe51Neg pt.X).l4 ++ (fe51Neg pt.X).l3)) ∗
        ptsTo (sretPtr + 40#64) .full (Arm64.leBytes128 (pt.Y.l1 ++ pt.Y.l0)) ∗
        ptsTo (sretPtr + 56#64) .full (Arm64.leBytes128 (pt.Y.l3 ++ pt.Y.l2)) ∗
        ptsTo (sretPtr + 72#64) .full (Arm64.leBytes64 pt.Y.l4) ∗
        ptsTo (sretPtr + 80#64) .full (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
        ptsTo (sretPtr + 96#64) .full (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
        ptsTo (sretPtr + 112#64) .full (Arm64.leBytes64 pt.Z.l4) ∗
        ptsTo (sretPtr + 120#64) .full (Arm64.leBytes64 (fe51Neg pt.T).l0) ∗
        ptsTo (sretPtr + 128#64) .full (Arm64.leBytes128 ((fe51Neg pt.T).l2 ++ (fe51Neg pt.T).l1)) ∗
        ptsTo (sretPtr + 144#64) .full (Arm64.leBytes128 ((fe51Neg pt.T).l4 ++ (fe51Neg pt.T).l3)) ⊢
          AtomSep.sepExists fun out : Ed51Point =>
            ⌜Ed51Valid out (edNeg P)⌝ ∗ ptsTo sretPtr .full (ed51Bytes out) := by
      refine AtomSep.Entails.trans ?_
        (AtomSep.sepExists_intro _ (⟨fe51Neg pt.X, pt.Y, pt.Z, fe51Neg pt.T⟩ : Ed51Point))
      rw [← edwards_neg_out_join]
      exact AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.emp_sepConj _).symm)
        (AtomSep.sepConj_mono (AtomSep.pure_intro (ed51Valid_neg hV)) Entails.rfl)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono hpack Entails.rfl)
    have hbk : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
    have hm51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl
    dsimp only [fe51Neg, fe51WeakReduce]
    simp only [hbk, hm51, List.drop_zero, word128_take16_leBytes128, mapSimdLanes_dup2d_v5,
      ↓reduceIte, zipSimdLanes_sub2d, and_append64, evalSimdExtVal_8, simdUsra64_lanes,
      trunc64_getSimdLane1, trunc64_append, umaddl_ushr51_19]
    sep_cancel
  · cases hxs

/-! ## 3. Shared ProofLib V5 Callee Contracts & Packing Helpers -/

private def pow22501Pre : BitVec 64 × BitVec 64 × Dfrac × Fe51 → List (BitVec 64) → SepProp
  | (dst, src, dqIn, fe), [x0, x1] =>
    ⌜x0 = dst ∧ x1 = src ∧ Fe51Wide fe ∧ dst.toNat + 80 ≤ 2 ^ 64 ∧ src.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst 80 ∗ ptsTo src dqIn (fe51Bytes fe)
  | _, _ => ⌜False⌝

private def pow22501Post : BitVec 64 × BitVec 64 × Dfrac × Fe51 → List (BitVec 64) → List (BitVec 64) → SepProp
  | (dst, src, dqIn, fe), _, _ =>
    (AtomSep.sepExists fun t19 : Fe51 => AtomSep.sepExists fun t3 : Fe51 =>
      ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧
        fe51ToFp t19 = VerifiedLibraries.Common.fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
        fe51ToFp t3 = VerifiedLibraries.Common.fpPow (fe51ToFp fe) 11⌝ ∗
      ptsTo dst .full (fe51Bytes t19) ∗ ptsTo (dst + 40#64) .full (fe51Bytes t3)) ∗
    ptsTo src dqIn (fe51Bytes fe)

private def pow2kPre : BitVec 64 × BitVec 64 × Dfrac × Fe51 × Nat → BitVec 64 → List (BitVec 64) → SepProp
  | (dst, src, dqIn, fe, k), sretPtr, [x0, x1] =>
    ⌜sretPtr = dst ∧ x0 = src ∧ x1.truncate 32 = BitVec.ofNat 32 k ∧
      0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe ∧ dst.toNat + 40 ≤ 2 ^ 64 ∧ src.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst 40 ∗ ptsTo src dqIn (fe51Bytes fe)
  | _, _, _ => ⌜False⌝

private def pow2kPost : BitVec 64 × BitVec 64 × Dfrac × Fe51 × Nat → BitVec 64 → List (BitVec 64) → SepProp
  | (dst, src, dqIn, fe, k), _, _ =>
    (AtomSep.sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = EdwardsModelsDefs.iterFpSq k (fe51ToFp fe)⌝ ∗
      ptsTo dst .full (fe51Bytes out)) ∗
    ptsTo src dqIn (fe51Bytes fe)

private def mulPre : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Fe51 × Fe51 → BitVec 64 → List (BitVec 64) → SepProp
  | (dst, pA, pB, dA, dB, a, b), sretPtr, [x0, x1] =>
    ⌜sretPtr = dst ∧ x0 = pA ∧ x1 = pB ∧ Fe51Wide a ∧ Fe51Wide b ∧
      dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst 40 ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b)
  | _, _, _ => ⌜False⌝

private def mulPost : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Fe51 × Fe51 → BitVec 64 → List (BitVec 64) → SepProp
  | (dst, pA, pB, dA, dB, a, b), _, _ =>
    (AtomSep.sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = VerifiedLibraries.Common.fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
      ptsTo dst .full (fe51Bytes out)) ∗
    ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b)

private def bbPre (_xs : List (BitVec 64)) : SepProp := emp

private def bbPost : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0], [r0] => ⌜r0 = (x0.truncate 8).zeroExtend 64⌝
  | _, _ => ⌜False⌝

private theorem fe51_reclaim (p : BitVec 64) (fe : Fe51) :
    ptsTo p .full (fe51Bytes fe) ⊢ |==> ptsToUninit p 40 :=
  AtomSep.spatial_ptsTo_bupd_uninit_0 Entails.rfl (Field51Base.length_fe51Bytes fe) rfl

private theorem uninit32_split_bytes (p : BitVec 64) :
    ptsToUninit p 32 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 3#64) 1 ∗
       ptsToUninit (p + 4#64) 1 ∗ ptsToUninit (p + 5#64) 1 ∗ ptsToUninit (p + 6#64) 1 ∗ ptsToUninit (p + 7#64) 1 ∗
       ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 1 ∗ ptsToUninit (p + 11#64) 1 ∗
       ptsToUninit (p + 12#64) 1 ∗ ptsToUninit (p + 13#64) 1 ∗ ptsToUninit (p + 14#64) 1 ∗ ptsToUninit (p + 15#64) 1 ∗
       ptsToUninit (p + 16#64) 1 ∗ ptsToUninit (p + 17#64) 1 ∗ ptsToUninit (p + 18#64) 1 ∗ ptsToUninit (p + 19#64) 1 ∗
       ptsToUninit (p + 20#64) 1 ∗ ptsToUninit (p + 21#64) 1 ∗ ptsToUninit (p + 22#64) 1 ∗ ptsToUninit (p + 23#64) 1 ∗
       ptsToUninit (p + 24#64) 1 ∗ ptsToUninit (p + 25#64) 1 ∗ ptsToUninit (p + 26#64) 1 ∗ ptsToUninit (p + 27#64) 1 ∗
       ptsToUninit (p + 28#64) 1 ∗ ptsToUninit (p + 29#64) 1 ∗ ptsToUninit (p + 30#64) 1 ∗ ptsToUninit (p + 31#64) 1) := by
  rw [show (32 : Nat) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
    (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))))))))))))))))))))) from rfl]
  iterate 31 (rw [ptsToUninit_add (by decide +kernel)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_cons2 (p : BitVec 64) (dq : Dfrac) (b1 b2 : BitVec 8) (bs : List (BitVec 8))
    (h : bs.length + 2 ≤ 2 ^ 64) :
    ptsTo p dq (b1 :: b2 :: bs) = (ptsTo p dq [b1] ∗ ptsTo (p + 1#64) dq (b2 :: bs)) := by
  simpa using AtomSep.ptsTo_append (addr := p) (dq := dq) (bs1 := [b1]) (bs2 := b2 :: bs) (by simp; omega)

private theorem ptsTo32_join_bytes (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    (ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1] ∗ ptsTo (p + 2#64) .full [b2] ∗ ptsTo (p + 3#64) .full [b3] ∗
     ptsTo (p + 4#64) .full [b4] ∗ ptsTo (p + 5#64) .full [b5] ∗ ptsTo (p + 6#64) .full [b6] ∗ ptsTo (p + 7#64) .full [b7] ∗
     ptsTo (p + 8#64) .full [b8] ∗ ptsTo (p + 9#64) .full [b9] ∗ ptsTo (p + 10#64) .full [b10] ∗ ptsTo (p + 11#64) .full [b11] ∗
     ptsTo (p + 12#64) .full [b12] ∗ ptsTo (p + 13#64) .full [b13] ∗ ptsTo (p + 14#64) .full [b14] ∗ ptsTo (p + 15#64) .full [b15] ∗
     ptsTo (p + 16#64) .full [b16] ∗ ptsTo (p + 17#64) .full [b17] ∗ ptsTo (p + 18#64) .full [b18] ∗ ptsTo (p + 19#64) .full [b19] ∗
     ptsTo (p + 20#64) .full [b20] ∗ ptsTo (p + 21#64) .full [b21] ∗ ptsTo (p + 22#64) .full [b22] ∗ ptsTo (p + 23#64) .full [b23] ∗
     ptsTo (p + 24#64) .full [b24] ∗ ptsTo (p + 25#64) .full [b25] ∗ ptsTo (p + 26#64) .full [b26] ∗ ptsTo (p + 27#64) .full [b27] ∗
     ptsTo (p + 28#64) .full [b28] ∗ ptsTo (p + 29#64) .full [b29] ∗ ptsTo (p + 30#64) .full [b30] ∗ ptsTo (p + 31#64) .full [b31]) =
      ptsTo p .full
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  symm; iterate 31 (rw [ptsTo_cons2 _ _ _ _ _ (by simp)])
  simp only [BitVec.add_assoc]; rfl

private theorem v5_byte_shift (u : BitVec 64) (k : Nat) (hk : k + 8 ≤ 51) :
    (u >>> k).truncate 8 = ((u &&& mask51) >>> k).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and, mask51]
  have hm : (BitVec.ofNat 64 (2 ^ 51 - 1)).getLsbD (k + i) = true := by
    rw [BitVec.getLsbD_ofNat, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
  rw [hm, Bool.and_true]

private theorem v5_byte0 (u : BitVec 64) : u.truncate 8 = (u &&& mask51).truncate 8 := by
  simpa using v5_byte_shift u 0 (by omega)

private theorem v5_byte6 (u0 u1 : BitVec 64) :
    (BitVec.zeroExtend 64 (ProofLib.V4.bvInsertBits 3 29 ((u0 >>> 48).truncate 32) (u1.truncate 32))).truncate 8 =
      (((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8 := by
  unfold ProofLib.V4.bvInsertBits mask51; bv_solve

private theorem v5_byte12 (u1 u2 : BitVec 64) :
    (BitVec.zeroExtend 64 (((u1 >>> 45 &&& 63#64).truncate 32) ||| (u2.truncate 32 <<< 6))).truncate 8 =
      (((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8 := by
  unfold mask51; bv_solve

private theorem v5_byte19 (u2 u3 : BitVec 64) :
    (BitVec.zeroExtend 64 (((u2 >>> 50 &&& 1#64).truncate 32) ||| (u3.truncate 32 <<< 1))).truncate 8 =
      (((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8 := by
  unfold mask51; bv_solve

private theorem v5_byte25 (u3 u4 : BitVec 64) :
    (BitVec.zeroExtend 64 (((u3 >>> 47 &&& 15#64).truncate 32) ||| (u4.truncate 32 <<< 4))).truncate 8 =
      (((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8 := by
  unfold mask51; bv_solve

private theorem v5_byte31_plain (u4 : BitVec 64) :
    (u4 >>> 44 &&& 127#64).truncate 8 = ((u4 &&& mask51) >>> 44).truncate 8 := by
  unfold mask51; bv_solve

private theorem v5_byte31_signed (u4 : BitVec 64) (neg : Bool) :
    (BitVec.zeroExtend 64 (((u4 >>> 44 &&& 127#64).truncate 32) |||
      ((if neg then 1#64 else 0#64).truncate 32 <<< 7))).truncate 8 =
      (((u4 &&& mask51) >>> 44).truncate 8 ||| (if neg then 0x80#8 else 0#8)) := by
  cases neg <;> unfold mask51 <;> bv_solve

private abbrev v5PackedBytes32 (u0 u1 u2 u3 u4 : BitVec 64) (b31 : BitVec 8) : List (BitVec 8) :=
  [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
   (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
   (BitVec.zeroExtend 64 (ProofLib.V4.bvInsertBits 3 29 ((u0 >>> 48).truncate 32) (u1.truncate 32))).truncate 8,
   (u1 >>> 5).truncate 8, (u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8,
   (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
   (BitVec.zeroExtend 64 (((u1 >>> 45 &&& 63#64).truncate 32) ||| (u2.truncate 32 <<< 6))).truncate 8,
   (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8,
   (u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
   (BitVec.zeroExtend 64 (((u2 >>> 50 &&& 1#64).truncate 32) ||| (u3.truncate 32 <<< 1))).truncate 8,
   (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8,
   (u3 >>> 31).truncate 8, (u3 >>> 39).truncate 8,
   (BitVec.zeroExtend 64 (((u3 >>> 47 &&& 15#64).truncate 32) ||| (u4.truncate 32 <<< 4))).truncate 8,
   (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8,
   (u4 >>> 28).truncate 8, (u4 >>> 36).truncate 8, b31]

private theorem v5_pack32_plain (u0 u1 u2 u3 u4 : BitVec 64) :
    v5PackedBytes32 u0 u1 u2 u3 u4 ((u4 >>> 44 &&& 127#64).truncate 8) =
      packLimbs51ToBytes32 ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ := by
  dsimp only [v5PackedBytes32, packLimbs51ToBytes32]
  rw [v5_byte0, v5_byte6, v5_byte12, v5_byte19, v5_byte25, v5_byte31_plain]
  simp (discharger := omega) only [← v5_byte_shift]

private theorem v5_pack32_encodeEd (u0 u1 u2 u3 u4 : BitVec 64)
    (P : EdPoint) (hon : edOnCurve P = true)
    (hY : packLimbs51ToBytes32 ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ =
      natToLeBytes 32 P.y) :
    v5PackedBytes32 u0 u1 u2 u3 u4
      ((BitVec.zeroExtend 64 (((u4 >>> 44 &&& 127#64).truncate 32) |||
        ((if P.x % 2 == 1 then (1#64 : BitVec 64) else 0#64).truncate 32 <<< 7))).truncate 8) =
      encodeEd P := by
  dsimp only [v5PackedBytes32]
  rw [v5_byte0, v5_byte6, v5_byte12, v5_byte19, v5_byte25, v5_byte31_signed]
  dsimp only [packLimbs51ToBytes32] at hY
  simp (discharger := omega) only [← v5_byte_shift] at hY
  exact compress_set_sign_eq_encodeEd hon _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hY

private theorem bb_neg_bit_eq (u : BitVec 64) :
    ((BitVec.zeroExtend 64 (u.truncate 32 &&& 1#32)).truncate 8).zeroExtend 64 = u &&& 1#64 := by
  bv_solve

private def c25519InvExt (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ccTable : ProofLib.V4.CallConvTable ProofLib.Arm64.V4.Arm64Loc) : Arm64EnvCtx :=
  (((Arm64EnvCtx.empty symAddr ccTable).withCallFam 0 1
      (fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 2 0 (pow22501Pre p) (pow22501Post p))).withCallFam 1 2
      (fun p => ProofLib.Arm64.V5.mkV4SretSpec 2 2 (pow2kPre p) (pow2kPost p))).withCallFam 2 2
      (fun p => ProofLib.Arm64.V5.mkV4SretSpec 2 2 (mulPre p) (mulPost p))

private theorem c25519InvExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {symAddr : ProofLib.V4.SymId → BitVec 64}
    {ccTable : ProofLib.V4.CallConvTable ProofLib.Arm64.V4.Arm64Loc}
    {stackOf : ProofLib.V4.SymId → Nat}
    (hs0 : symAddr 0 = pl.atomAddr pow22501Atom.id)
    (hs1 : symAddr 1 = pl.symAddr fe51Pow2kSym)
    (hs2 : symAddr 2 = pl.symAddr fe51MulSym)
    (hc1 : ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64CallConv 2 0 0 0 false))
    (hc2 : ccTable.lookup 2 = some (ProofLib.Arm64.V4.aapcs64Sret 2))
    (hst0 : 1040 ≤ stackOf 0) (hst1 : 96 ≤ stackOf 1) (hst2 : 224 ≤ stackOf 2)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit (pl.atomAddr pow22501Atom.id) ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    Arm64ExtSound onExit ctx (c25519InvExt symAddr ccTable) stackOf .sysv := by
  have h0 : Arm64ExtSound onExit ctx (Arm64EnvCtx.empty symAddr ccTable) stackOf .sysv :=
    arm64ExtSound_empty symAddr ccTable stackOf
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × BitVec 64 × Dfrac × Fe51)
    (abiSpec := fun ⟨dst, src, dqIn, fe⟩ => fe51Pow22501Spec dst src dqIn fe)
    (preFn := pow22501Pre) (postFn := pow22501Post)
    h0 (sym := 0) (ccId := 1) (nArgs := 2) (nRets := 0)
    hc1 (fun _ => hst0) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun ⟨dst, src, dqIn, fe⟩ => by
      change AbiCallOk onExit (symAddr 0) ctx _
      rw [hs0]; exact hpow22501_ok dst src dqIn fe)
  have h2 := arm64ExtSound_withCallFam_sret
    (α := BitVec 64 × BitVec 64 × Dfrac × Fe51 × Nat)
    (abiSpec := fun ⟨dst, src, dqIn, fe, k⟩ => fe51Pow2kSpec dst src dqIn fe k)
    (preFn := pow2kPre) (postFn := pow2kPost)
    h1 (sym := 1) (ccId := 2) (nArgs := 2)
    hc2 (fun _ => hst1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun ⟨dst, src, dqIn, fe, k⟩ => by
      change AbiCallOk onExit (symAddr 1) ctx _
      rw [hs1]; exact hpow2k_ok dst src dqIn fe k)
  exact arm64ExtSound_withCallFam_sret
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Fe51 × Fe51)
    (abiSpec := fun ⟨dst, pA, pB, dA, dB, a, b⟩ => fe51MulSpec dst pA pB dA dB a b)
    (preFn := mulPre) (postFn := mulPost)
    h2 (sym := 2) (ccId := 2) (nArgs := 2)
    hc2 (fun _ => hst2) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun ⟨dst, pA, pB, dA, dB, a, b⟩ => by
      change AbiCallOk onExit (symAddr 2) ctx _
      rw [hs2]; exact hmul_ok dst pA pB dA dB a b)

/-! ## 4. `EdwardsPoint::to_montgomery` (`edwards_to_montgomery_ctx_ok`) -/

private def toMontSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.atomAddr pow22501Atom.id
  | 1 => pl.symAddr fe51Pow2kSym
  | 2 => pl.symAddr fe51MulSym
  | _ => pl.atomAddr toMontAtom.id

private def toMontStackOf : ProofLib.V4.SymId → Nat
  | 0 => 1040
  | 1 => 96
  | 2 => 224
  | _ => 1392

private def toMontExt (pl : LinkPlacement) : Arm64EnvCtx :=
  c25519InvExt (toMontSymAddr pl) c25519EdToMont_ccTable

private def toMontProg : MidProg :=
  MidProg.add MidProg.empty 3
    { cc := 0
      fn := c25519EdToMont_l1
      abPred := ProofLib.Arm64.V4.FrameChunksAbLayout c25519EdToMont_hints.frameSize
        c25519EdToMont_hints.chunks }

private theorem toMontExt_call0 (pl : LinkPlacement) (p : BitVec 64 × BitVec 64 × Dfrac × Fe51) :
    (toMontExt pl).calls 0 1
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 2 0 (pow22501Pre p) (pow22501Post p)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ..))

private theorem toMontExt_call1 (pl : LinkPlacement) (p : BitVec 64 × BitVec 64 × Dfrac × Fe51 × Nat) :
    (toMontExt pl).calls 1 2 (ProofLib.Arm64.V5.mkV4SretSpec 2 2 (pow2kPre p) (pow2kPost p)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ..)

private theorem toMontExt_call2 (pl : LinkPlacement)
    (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Fe51 × Fe51) :
    (toMontExt pl).calls 2 2 (ProofLib.Arm64.V5.mkV4SretSpec 2 2 (mulPre p) (mulPost p)) :=
  Arm64EnvCtx.withCallFam_self ..

private theorem sub_add_eq_add_sub (x y b : BitVec 64) : (x - y) + b = x + b - y := by bv_solve

private theorem ab_slot_bnd {p : BitVec 64} {total off sz : Nat}
    (hp : p.toNat + total ≤ 2 ^ 64) (hle : off + sz ≤ total) (hsz : 0 < sz := by omega) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have h1 : (p + BitVec.ofNat 64 off).toNat = (p.toNat + off) % 2 ^ 64 := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)]
  rw [h1, Nat.mod_eq_of_lt (by omega)]; omega

private theorem fe51_join_u64x5_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes64 fe.l0) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 8)) dq (Arm64.leBytes64 fe.l1) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes64 fe.l2) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 24)) dq (Arm64.leBytes64 fe.l3) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) := by
  refine AtomSep.Entails.of_eq ?_
  rw [fe51Bytes_eq_u64x5 (p + BitVec.ofNat 64 off) dq fe]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fe51_join_q_lo_copy1 (p : BitVec 64) (off : Nat) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) .full (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 16)) .full (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 32)) .full (Val.encodeLE .w64 (.int .w64 fe.l4)) ⊢
      ptsTo (p + BitVec.ofNat 64 off) .full (fe51Bytes fe) := by
  dsimp only [Val.encodeLE, Val.as64]
  refine AtomSep.Entails.of_eq ?_
  rw [fe51Bytes_eq_q_lo (p + BitVec.ofNat 64 off) .full fe]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fe51_join_q_lo_copy2 (p : BitVec 64) (off : Nat) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) .full (Val.encodeLE .w128 (.v128 (fe.l1 ++ fe.l0))) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 16)) .full (Val.encodeLE .w128 (.v128 (fe.l3 ++ fe.l2))) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 32)) .full (Val.encodeLE .w64 (.int .w64 fe.l4)) ⊢
      ptsTo (p + BitVec.ofNat 64 off) .full (fe51Bytes fe) := by
  dsimp only [Val.encodeLE, Val.as64, Val.as128]
  refine AtomSep.Entails.of_eq ?_
  rw [fe51Bytes_eq_q_lo (p + BitVec.ofNat 64 off) .full fe]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem edwards_to_montgomery_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom pl)
    (hven : ∀ off ∈ edwardsToMontgomeryCallOffsets,
      pl.veneerAt
        rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id
        off = none)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
      ctx (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P) := by
  have hvenL : ctx ⊢ AtomVeneersLoaded toMontAtom pl :=
    atomVeneersLoaded_of_offsets edwardsToMontgomeryCallOffsets (by decide +kernel) hven
  have hExt : Arm64ExtSound onExit ctx (toMontExt pl) toMontStackOf .sysv :=
    c25519InvExt_sound rfl rfl rfl (by rfl) (by rfl)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hpow22501_ok hpow2k_ok hmul_ok
  have hLink : Arm64ProgLinked onExit ctx toMontProg (toMontExt pl) toMontStackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) fun envCtx hSym _ hCc hCalls => ?_
    refine ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit toMontAtom pl ctx
      c25519EdToMont_ccTable c25519EdToMont_cc c25519EdToMont_hints c25519EdToMont_l1 envCtx
      1040 (fun d => toMontStackOf d.sym) rfl (fun _ h => h) hcode hvenL
      c25519EdToMont_atom_ok c25519EdToMont_no_tpidr (by decide +kernel) ?_
    intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [c25519EdToMont_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨rfl, by rw [resolveTarget_atom0]; exact hCalls 0 1 calleeCc sig spec hcc hsig hcall⟩
    · exact ⟨rfl, by rw [resolveTarget_sym0]; exact hCalls 1 2 calleeCc sig spec hcc hsig hcall⟩
    · exact ⟨rfl, by rw [resolveTarget_sym0]; exact hCalls 2 2 calleeCc sig spec hcc hsig hcall⟩
  refine abiCallOk_of_wpProgCall_sret_first (sym := 3) (ccId := 0) (nArgs := 1) (tp := 0#64)
    hLink (by rfl) (Nat.le_refl _)
    (fun sretPtr xs => match xs with
      | [x0] =>
        ⌜sretPtr = outPtr ∧ x0 = selfPtr ∧ Ed51Valid pt P ∧
          outPtr.toNat + 32 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
        ptsToUninit outPtr 32 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsTo outPtr .full (natToLeBytes 32 (edToMontU P)) ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sretPtr xs hxs
  rcases xs with _ | ⟨x0, _ | _⟩
  · cases hxs
  · prog_inline; intro ab hab
    dsimp only []
    ipm enter as [[_hctx, [pure hp, hout, hself]], halloca]
    rcases hp with ⟨hOutEq, hSelfEq, hV, hout_bnd, hself_bnd⟩
    subst hOutEq; subst hSelfEq
    rcases hV.1 with ⟨_hXt, hYt, hZt, _hTt⟩
    v5_ipm_do (prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40, 16, 16, 8, 8, 16, 16, 8, 8, 80])
    have hSelfSp : ptsTo x0 dqSelf (ed51Bytes pt) =
        (ptsTo x0 dqSelf (fe51Bytes pt.X) ∗
         ptsTo (x0 + 40#64) dqSelf (Arm64.leBytes64 pt.Y.l0) ∗
         ptsTo (x0 + 48#64) dqSelf (Arm64.leBytes64 pt.Y.l1) ∗
         ptsTo (x0 + 56#64) dqSelf (Arm64.leBytes64 pt.Y.l2) ∗
         ptsTo (x0 + 64#64) dqSelf (Arm64.leBytes64 pt.Y.l3) ∗
         ptsTo (x0 + 72#64) dqSelf (Arm64.leBytes64 pt.Y.l4) ∗
         ptsTo (x0 + 80#64) dqSelf (Arm64.leBytes64 pt.Z.l0) ∗
         ptsTo (x0 + 88#64) dqSelf (Arm64.leBytes64 pt.Z.l1) ∗
         ptsTo (x0 + 96#64) dqSelf (Arm64.leBytes64 pt.Z.l2) ∗
         ptsTo (x0 + 104#64) dqSelf (Arm64.leBytes64 pt.Z.l3) ∗
         ptsTo (x0 + 112#64) dqSelf (Arm64.leBytes64 pt.Z.l4) ∗
         ptsTo (x0 + 120#64) dqSelf (fe51Bytes pt.T)) := by
      rw [ed51Bytes_split_fields, fe51Bytes_eq_u64x5 (x0 + 40#64),
          fe51Bytes_eq_u64x5 (x0 + 80#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    ipm have [hX, hY0, hY1, hY2, hY3, hY4, hZ0, hZ1, hZ2, hZ3, hZ4, hT] consuming hself by
      AtomSep.Entails.of_eq hSelfSp
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm have hSelfDone consuming [hX, hY0, hY1, hY2, hY3, hY4, hZ0, hZ1, hZ2, hZ3, hZ4, hT] by
      AtomSep.Entails.of_eq hSelfSp.symm
    let U : Fe51 := fe51Add pt.Y pt.Z
    let W : Fe51 := fe51Sub pt.Z pt.Y
    have ⟨hU_wide, hU_fp⟩ := fe51Add_wide_of_tight hYt hZt
    have hW_props := fe51Sub_props hZt.toWide hYt.toWide
    have hU_pack :
        ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 (pt.Y.l0 + pt.Z.l0)) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (pt.Y.l1 + pt.Z.l1)) ∗
        ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w64 (.int .w64 (pt.Y.l2 + pt.Z.l2))) ∗
        ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w64 (.int .w64 (pt.Y.l3 + pt.Z.l3))) ∗
        ptsTo (ab 0 + 40#64) .full (Val.encodeLE .w64 (.int .w64 (pt.Y.l4 + pt.Z.l4))) ⊢
          ptsTo (ab 0 + 8#64) .full (fe51Bytes U) := by
      change _ ⊢ _; dsimp only [Val.encodeLE, U, fe51Add]
      exact fe51_join_u64x5_off (ab 0) 8 .full U
    have hW_pack :
        ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w64 (.int .w64
          ((pt.Z.l0 - pt.Y.l0 + 36028797018963664#64 &&& 2251799813685247#64) +
            BitVec.zeroExtend 64 (BitVec.truncate 32 ((pt.Z.l4 - pt.Y.l4 + 36028797018963952#64) >>> 51)) * 19#64))) ∗
        ptsTo (ab 0 + 56#64) .full (Val.encodeLE .w64 (.int .w64
          ((pt.Z.l1 - pt.Y.l1 + 36028797018963952#64 &&& 2251799813685247#64) +
            (pt.Z.l0 - pt.Y.l0 + 36028797018963664#64) >>> 51))) ∗
        ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w64 (.int .w64
          ((pt.Z.l2 - pt.Y.l2 + 36028797018963952#64 &&& 2251799813685247#64) +
            (pt.Z.l1 - pt.Y.l1 + 36028797018963952#64) >>> 51))) ∗
        ptsTo (ab 0 + 72#64) .full (Val.encodeLE .w64 (.int .w64
          ((pt.Z.l3 - pt.Y.l3 + 36028797018963952#64 &&& 2251799813685247#64) +
            (pt.Z.l2 - pt.Y.l2 + 36028797018963952#64) >>> 51))) ∗
        ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w64 (.int .w64
          ((pt.Z.l4 - pt.Y.l4 + 36028797018963952#64 &&& 2251799813685247#64) +
            (pt.Z.l3 - pt.Y.l3 + 36028797018963952#64) >>> 51))) ⊢
          ptsTo (ab 0 + 48#64) .full (fe51Bytes W) := by
      have hm51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl
      have hb0 : (36028797018963664#64 : BitVec 64) = bias16_0 := rfl
      have hbk : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
      have hsub := fe51_join_u64x5_off (ab 0) 48 .full W
      conv at hsub => lhs; dsimp only [W, fe51Sub, fe51WeakReduce]
      dsimp only [Val.encodeLE, Val.as64]
      simpa only [hm51, hb0, hbk, sub_add_eq_add_sub, umaddl_ushr51_19, Nat.reduceAdd] using hsub
    ipm have [_hctx2, pure hab304] consuming H1111111111 by Entails.rfl
    ipm have hU consuming [H111111111, H11111111, H1111111, H111111, H11111] by hU_pack
    ipm have hW consuming [H1111, H111, H1, H, H11] by hW_pack
    v5_ipm_do (prog_ext_call! (toMontExt_call0 pl (ab 0 + 224#64, ab 0 + 48#64, .full, W)) => _)
    · exact ⟨rfl, rfl, hW_props.1.toWide,
        ab_slot_bnd hab304 (off := 224) (sz := 80) (by omega),
        ab_slot_bnd hab304 (off := 48) (sz := 40) (by omega)⟩
    ipm have ⟨t19, ⟨t3, [pure hp22, ht19, ht3]⟩⟩ consuming H by Entails.rfl
    rcases hp22 with ⟨ht19_t, ht3_t, ht19_fp, ht3_fp⟩
    have ht19_sp := fe51Bytes_eq_q_lo (ab 0 + 224#64) .full t19
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht19_sp
    have ht3_sp : ptsTo ((ab 0 + 224#64) + 40#64) .full (fe51Bytes t3) =
        (ptsTo (ab 0 + 264#64) .full (Arm64.leBytes128 (t3.l1 ++ t3.l0)) ∗
         ptsTo (ab 0 + 280#64) .full (Arm64.leBytes128 (t3.l3 ++ t3.l2)) ∗
         ptsTo (ab 0 + 296#64) .full (Arm64.leBytes64 t3.l4)) := by
      have h := fe51Bytes_eq_q_lo (ab 0 + 264#64) .full t3
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
      exact h
    ipm have [ht19_0, ht19_16, ht19_32] consuming ht19 by AtomSep.Entails.of_eq ht19_sp
    ipm have [ht3_0, ht3_16, ht3_32] consuming ht3 by AtomSep.Entails.of_eq ht3_sp
    v5_ipm_do (prog_steps_block; prog_enter; prog_steps_block)
    ipm have ht19_224 consuming [ht19_0, ht19_16, ht19_32] by AtomSep.Entails.of_eq ht19_sp.symm
    ipm have ht3_264 consuming [ht3_0, ht3_16, ht3_32] by AtomSep.Entails.of_eq ht3_sp.symm
    ipm update ht19_u consuming ht19_224 by (fe51_reclaim (ab 0 + 224#64) t19)
    ipm have ht19_128 consuming [H11111, H1111, H111] by fe51_join_q_lo_copy1 (ab 0) 128 t19
    ipm have ht3_176 consuming [H11, H1, H] by fe51_join_q_lo_copy2 (ab 0) 176 t3
    v5_ipm_do (prog_ext_call! (toMontExt_call1 pl (ab 0 + 224#64, ab 0 + 128#64, .full, t19, 5)) => _)
    · exact ⟨rfl, rfl, rfl, by omega, by omega, ht19_t.toWide,
        ab_slot_bnd hab304 (off := 224) (sz := 40) (by omega),
        ab_slot_bnd hab304 (off := 128) (sz := 40) (by omega)⟩
    ipm have ⟨t24, [pure hp24, ht24]⟩ consuming H by Entails.rfl
    rcases hp24 with ⟨ht24_t, ht24_fp⟩
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_ext_call! (toMontExt_call2 pl
      (ab 0 + 88#64, ab 0 + 224#64, ab 0 + 176#64, .full, .full, t24, t3)) => _)
    · exact ⟨rfl, rfl, rfl, ht24_t.toWide, ht3_t.toWide,
        ab_slot_bnd hab304 (off := 88) (sz := 40) (by omega),
        ab_slot_bnd hab304 (off := 224) (sz := 40) (by omega),
        ab_slot_bnd hab304 (off := 176) (sz := 40) (by omega)⟩
    ipm have ⟨invW, [pure hinvW_p, hinvW]⟩ consuming H by Entails.rfl
    rcases hinvW_p with ⟨hinvW_t, hinvW_fp⟩
    ipm update ht24_u consuming ht24 by (fe51_reclaim (ab 0 + 224#64) t24)
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_ext_call! (toMontExt_call2 pl
      (ab 0 + 224#64, ab 0 + 8#64, ab 0 + 88#64, .full, .full, U, invW)) => _)
    · exact ⟨rfl, rfl, rfl, hU_wide, hinvW_t.toWide,
        ab_slot_bnd hab304 (off := 224) (sz := 40) (by omega),
        ab_slot_bnd hab304 (off := 8) (sz := 40) (by omega),
        ab_slot_bnd hab304 (off := 88) (sz := 40) (by omega)⟩
    ipm have ⟨uOut, [pure huOut_p, huOut]⟩ consuming H by Entails.rfl
    rcases huOut_p with ⟨huOut_t, huOut_fp⟩
    have huOut_sp := fe51Bytes_eq_u64x5 (ab 0 + 224#64) .full uOut
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at huOut_sp
    ipm have [hu0, hu1, hu2, hu3, hu4] consuming huOut by AtomSep.Entails.of_eq huOut_sp
    ipm have [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15,
      hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31]
      consuming hout by AtomSep.Entails.of_eq (uninit32_split_bytes sretPtr)
    v5_ipm_do (prog_steps_block; prog_enter; prog_steps_block)
    ipm have huOut consuming [hu0, hu1, hu2, hu3, hu4] by AtomSep.Entails.of_eq huOut_sp.symm
    ipm update huOut_u consuming huOut by (fe51_reclaim (ab 0 + 224#64) uOut)
    ipm update hU_u consuming hU by (fe51_reclaim (ab 0 + 8#64) U)
    ipm update hW_u consuming hW by (fe51_reclaim (ab 0 + 48#64) W)
    ipm update hinvW_u consuming hinvW by (fe51_reclaim (ab 0 + 88#64) invW)
    ipm update ht19_u2 consuming ht19_128 by (fe51_reclaim (ab 0 + 128#64) t19)
    ipm update ht3_u1 consuming ht3_176 by (fe51_reclaim (ab 0 + 176#64) t3)
    ipm update ht3_u2 consuming ht3_264 by (fe51_reclaim (ab 0 + 224#64 + 40#64) t3)
    v5_ipm_do prog_reclaim
    ipm exit
    have hu_mont : fe51ToFp uOut = edToMontU P := by
      have hinv := inv_chain_eq (fe51ToFp W) _ _ _ _ ht19_fp ht3_fp ht24_fp hinvW_fp
      rw [huOut_fp, hinv, hU_fp, hW_props.2]; exact ed51Valid_to_montgomery hV
    have hpack : natToLeBytes 32 (edToMontU P) = Field51Base.fe51ToBytesPure uOut := by
      rw [← hu_mont]; exact (Field51Base.fe51ToBytesPure_eq_natToLeBytes huOut_t.toWide).symm
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, Val.as64]
    rw [hpack]
    dsimp only [Field51Base.fe51ToBytesPure, Field51Base.fe51CanonLimbs,
      Field51Base.fe51CanonFromWeak, fe51Quot, fe51WeakReduce]
    rw [← v5_pack32_plain, ← ptsTo32_join_bytes]
    have hm51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl
    simp only [hm51, umaddl_ushr51_19]
    sep_perm
  · cases hxs

/-! ## 5. `EdwardsPoint::compress` (`edwards_compress_ctx_ok`) -/

private def compressSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.atomAddr pow22501Atom.id
  | 1 => pl.symAddr fe51Pow2kSym
  | 2 => pl.symAddr fe51MulSym
  | 3 => pl.symAddr subtleBlackBoxU8Sym
  | _ => pl.atomAddr compressAtom.id

private def compressStackOf : ProofLib.V4.SymId → Nat
  | 0 => 1040
  | 1 => 96
  | 2 => 224
  | 3 => 16
  | _ => 1552

private def compressExt (pl : LinkPlacement) : Arm64EnvCtx :=
  (c25519InvExt (compressSymAddr pl) c25519EdCompress_ccTable).withCall 3 3
    (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 1 1 bbPre bbPost)

private def compressProg : MidProg :=
  MidProg.add MidProg.empty 4
    { cc := 0
      fn := c25519EdCompress_l1
      abPred := ProofLib.Arm64.V4.FrameChunksAbLayout c25519EdCompress_hints.frameSize
        c25519EdCompress_hints.chunks }

private theorem compressExt_call0 (pl : LinkPlacement) (p : BitVec 64 × BitVec 64 × Dfrac × Fe51) :
    (compressExt pl).calls 0 1
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 2 0 (pow22501Pre p) (pow22501Post p)) :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self ..)))

private theorem compressExt_call1 (pl : LinkPlacement) (p : BitVec 64 × BitVec 64 × Dfrac × Fe51 × Nat) :
    (compressExt pl).calls 1 2 (ProofLib.Arm64.V5.mkV4SretSpec 2 2 (pow2kPre p) (pow2kPost p)) :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ..))

private theorem compressExt_call2 (pl : LinkPlacement)
    (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Fe51 × Fe51) :
    (compressExt pl).calls 2 2 (ProofLib.Arm64.V5.mkV4SretSpec 2 2 (mulPre p) (mulPost p)) :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_self ..)

private theorem compressExt_call3 (pl : LinkPlacement) :
    (compressExt pl).calls 3 3 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 1 1 bbPre bbPost) :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ..

private theorem uninit184_split (p : BitVec 64) :
    ptsToUninit p 184 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 4 ∗ ptsToUninit (p + 28#64) 4 ∗
       ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗ ptsToUninit (p + 48#64) 8 ∗
       ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗ ptsToUninit (p + 72#64) 8 ∗
       ptsToUninit (p + 80#64) 4 ∗ ptsToUninit (p + 84#64) 4 ∗
       ptsToUninit (p + 88#64) 8 ∗ ptsToUninit (p + 96#64) 8 ∗ ptsToUninit (p + 104#64) 8 ∗
       ptsToUninit (p + 112#64) 8 ∗ ptsToUninit (p + 120#64) 8 ∗ ptsToUninit (p + 128#64) 8 ∗
       ptsToUninit (p + 136#64) 4 ∗ ptsToUninit (p + 140#64) 4 ∗
       ptsToUninit (p + 144#64) 8 ∗ ptsToUninit (p + 152#64) 8 ∗ ptsToUninit (p + 160#64) 8 ∗
       ptsToUninit (p + 168#64) 8 ∗ ptsToUninit (p + 176#64) 8) := by
  rw [show (184 : Nat) = 8 + (8 + (8 + (4 + (4 + (8 + (8 + (8 + (8 + (8 + (8 + (4 + (4 +
    (8 + (8 + (8 + (8 + (8 + (8 + (4 + (4 + (8 + (8 + (8 + (8 + 8)))))))))))))))))))))))) from rfl]
  iterate 25 (rw [ptsToUninit_add (by decide +kernel)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem edwards_compress_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom pl)
    (hven : ∀ off ∈ edwardsCompressCallOffsets,
      pl.veneerAt
        rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id
        off = none)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id)
      ctx (edwardsCompressSpec outPtr selfPtr dqSelf pt P) := by
  have hvenL : ctx ⊢ AtomVeneersLoaded compressAtom pl :=
    atomVeneersLoaded_of_offsets edwardsCompressCallOffsets (by decide +kernel) hven
  have hExt : Arm64ExtSound onExit ctx (compressExt pl) compressStackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (abiSpec := subtleBlackBoxU8Spec) (preFn := bbPre) (postFn := bbPost)
      (c25519InvExt_sound rfl rfl rfl (by rfl) (by rfl)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hpow22501_ok hpow2k_ok hmul_ok)
      (sym := 3) (ccId := 3) (nArgs := 1) (nRets := 1)
      (by rfl) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hbb_ok
  have hLink : Arm64ProgLinked onExit ctx compressProg (compressExt pl) compressStackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) fun envCtx hSym _ hCc hCalls => ?_
    refine ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit compressAtom pl ctx
      c25519EdCompress_ccTable c25519EdCompress_cc c25519EdCompress_hints c25519EdCompress_l1 envCtx
      1040 (fun d => compressStackOf d.sym) rfl (fun _ h => h) hcode hvenL
      c25519EdCompress_atom_ok c25519EdCompress_no_tpidr (by decide +kernel) ?_
    intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [c25519EdCompress_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨rfl, by rw [resolveTarget_atom0]; exact hCalls 0 1 calleeCc sig spec hcc hsig hcall⟩
    · exact ⟨rfl, by rw [resolveTarget_sym0]; exact hCalls 1 2 calleeCc sig spec hcc hsig hcall⟩
    · exact ⟨rfl, by rw [resolveTarget_sym0]; exact hCalls 2 2 calleeCc sig spec hcc hsig hcall⟩
    · exact ⟨rfl, by rw [resolveTarget_sym0]; exact hCalls 3 3 calleeCc sig spec hcc hsig hcall⟩
  refine abiCallOk_of_wpProgCall_sret_first (sym := 4) (ccId := 0) (nArgs := 1) (tp := 0#64)
    hLink (by rfl) (Nat.le_refl _)
    (fun sretPtr xs => match xs with
      | [x0] =>
        ⌜sretPtr = outPtr ∧ x0 = selfPtr ∧ Ed51Valid pt P ∧
          outPtr.toNat + 32 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
        ptsToUninit outPtr 32 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsTo outPtr .full (encodeEd P) ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sretPtr xs hxs
  rcases xs with _ | ⟨x0, _ | _⟩
  · cases hxs
  · prog_inline; intro ab hab
    dsimp only []
    ipm enter as [[_hctx, [pure hp, hout, hself]], halloca]
    rcases hp with ⟨hOutEq, hSelfEq, hV, hout_bnd, hself_bnd⟩
    subst hOutEq; subst hSelfEq
    rcases hV.1 with ⟨hXt, hYt, hZt, _hTt⟩
    v5_ipm_do (prog_alloca_split (ab 0) into [184, 40, 16, 16, 8, 8, 16, 16, 8, 8, 80, 16])
    ipm have pure hab416 consuming H1 by Entails.rfl
    change (ab 0).toNat + 416 ≤ 2 ^ 64 at hab416
    ipm have [hX, hY, hZ, hT] consuming hself by
      AtomSep.Entails.of_eq (ed51Bytes_split_fields x0 dqSelf pt)
    v5_ipm_do (prog_enter; prog_steps_block)
    v5_ipm_do (prog_ext_call! (compressExt_call0 pl (ab 0 + 320#64, x0 + 80#64, dqSelf, pt.Z)) => _)
    · exact ⟨rfl, rfl, hZt.toWide,
        ab_slot_bnd hab416 (off := 320) (sz := 80) (by omega),
        ab_slot_bnd hself_bnd (off := 80) (sz := 40) (by omega)⟩
    ipm have ⟨t19, ⟨t3, [pure hp22, ht19, ht3]⟩⟩ consuming H by Entails.rfl
    rcases hp22 with ⟨ht19_t, ht3_t, ht19_fp, ht3_fp⟩
    have ht19_sp := fe51Bytes_eq_q_lo (ab 0 + 320#64) .full t19
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht19_sp
    have ht3_rejoin := fe51Bytes_eq_q_lo (ab 0 + 360#64) .full t3
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht3_rejoin
    have ht3_sp : ptsTo ((ab 0 + 320#64) + 40#64) .full (fe51Bytes t3) =
        (ptsTo (ab 0 + 360#64) .full (Arm64.leBytes128 (t3.l1 ++ t3.l0)) ∗
         ptsTo (ab 0 + 376#64) .full (Arm64.leBytes128 (t3.l3 ++ t3.l2)) ∗
         ptsTo (ab 0 + 392#64) .full (Arm64.leBytes64 t3.l4)) := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact ht3_rejoin
    ipm have [ht19_0, ht19_16, ht19_32] consuming ht19 by AtomSep.Entails.of_eq ht19_sp
    ipm have [ht3_0, ht3_16, ht3_32] consuming ht3 by AtomSep.Entails.of_eq ht3_sp
    v5_ipm_do prog_steps_block
    ipm have ht19_320 consuming [ht19_0, ht19_16, ht19_32] by AtomSep.Entails.of_eq ht19_sp.symm
    ipm have ht3_360 consuming [ht3_0, ht3_16, ht3_32] by AtomSep.Entails.of_eq ht3_rejoin.symm
    ipm update ht19_u consuming ht19_320 by (fe51_reclaim (ab 0 + 320#64) t19)
    ipm have ht19_224 consuming [H11111, H1111, H111] by fe51_join_q_lo_copy1 (ab 0) 224 t19
    ipm have ht3_272 consuming [H11, H1, H] by fe51_join_q_lo_copy2 (ab 0) 272 t3
    v5_ipm_do (prog_ext_call! (compressExt_call1 pl (ab 0 + 320#64, ab 0 + 224#64, .full, t19, 5)) => _)
    · exact ⟨rfl, rfl, rfl, by omega, by omega, ht19_t.toWide,
        ab_slot_bnd hab416 (off := 320) (sz := 40) (by omega),
        ab_slot_bnd hab416 (off := 224) (sz := 40) (by omega)⟩
    ipm have ⟨t24, [pure hp24, ht24]⟩ consuming H by Entails.rfl
    rcases hp24 with ⟨ht24_t, ht24_fp⟩
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_ext_call! (compressExt_call2 pl
      (ab 0 + 184#64, ab 0 + 320#64, ab 0 + 272#64, .full, .full, t24, t3)) => _)
    · exact ⟨rfl, rfl, rfl, ht24_t.toWide, ht3_t.toWide,
        ab_slot_bnd hab416 (off := 184) (sz := 40) (by omega),
        ab_slot_bnd hab416 (off := 320) (sz := 40) (by omega),
        ab_slot_bnd hab416 (off := 272) (sz := 40) (by omega)⟩
    ipm have ⟨recip, [pure hrecip_p, hrecip]⟩ consuming H by Entails.rfl
    rcases hrecip_p with ⟨hrecip_t, hrecip_fp⟩
    ipm update ht24_u consuming ht24 by (fe51_reclaim (ab 0 + 320#64) t24)
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_ext_call! (compressExt_call2 pl
      (ab 0 + 320#64, x0, ab 0 + 184#64, dqSelf, .full, pt.X, recip)) => _)
    · exact ⟨rfl, rfl, rfl, hXt.toWide, hrecip_t.toWide,
        ab_slot_bnd hab416 (off := 320) (sz := 40) (by omega),
        by omega,
        ab_slot_bnd hab416 (off := 184) (sz := 40) (by omega)⟩
    ipm have ⟨xAff, [pure hxAff_p, hxAff]⟩ consuming H by Entails.rfl
    rcases hxAff_p with ⟨hxAff_t, hxAff_fp⟩
    ipm update ht3_u consuming ht3_360 by (fe51_reclaim (ab 0 + 360#64) t3)
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_ext_call! (compressExt_call2 pl
      (ab 0 + 360#64, x0 + 40#64, ab 0 + 184#64, dqSelf, .full, pt.Y, recip)) => _)
    · exact ⟨rfl, rfl, rfl, hYt.toWide, hrecip_t.toWide,
        ab_slot_bnd hab416 (off := 360) (sz := 40) (by omega),
        ab_slot_bnd hself_bnd (off := 40) (sz := 40) (by omega),
        ab_slot_bnd hab416 (off := 184) (sz := 40) (by omega)⟩
    ipm have ⟨yAff, [pure hyAff_p, hyAff]⟩ consuming H by Entails.rfl
    rcases hyAff_p with ⟨hyAff_t, hyAff_fp⟩
    ipm have hSelfDone consuming [hX, hY, hZ, hT] by
      AtomSep.Entails.of_eq (ed51Bytes_split_fields x0 dqSelf pt).symm
    ipm update hrecip_u consuming hrecip by (fe51_reclaim (ab 0 + 184#64) recip)
    ipm update ht19_u2 consuming ht19_224 by (fe51_reclaim (ab 0 + 224#64) t19)
    ipm update ht3_u2 consuming ht3_272 by (fe51_reclaim (ab 0 + 272#64) t3)
    have hxAff_sp := fe51Bytes_eq_u64x5 (ab 0 + 320#64) .full xAff
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hxAff_sp
    have hyAff_sp := fe51Bytes_eq_u64x5 (ab 0 + 360#64) .full yAff
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hyAff_sp
    ipm have [hx0, hx1, hx2, hx3, hx4] consuming hxAff by AtomSep.Entails.of_eq hxAff_sp
    ipm have [hy0, hy1, hy2, hy3, hy4] consuming hyAff by AtomSep.Entails.of_eq hyAff_sp
    ipm have [hs0, hs8, hs16, hs24, hs28, hs32, hs40, hs48, hs56, hs64, hs72, hs80, hs84,
      hs88, hs96, hs104, hs112, hs120, hs128, hs136, hs140, hs144, hs152, hs160, hs168, hs176]
      consuming H11 by AtomSep.Entails.of_eq (uninit184_split (ab 0))
    ipm have [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15,
      hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31]
      consuming hout by AtomSep.Entails.of_eq (uninit32_split_bytes sretPtr)
    v5_ipm_do (prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block)
    v5_ipm_do (prog_ext_call! (compressExt_call3 pl) => r0)
    ipm have pure hr0 consuming H by Entails.rfl
    v5_ipm_do (prog_steps_block; prog_enter; prog_steps_block)
    ipm have hxAff_done consuming [hx0, hx1, hx2, hx3, hx4] by AtomSep.Entails.of_eq hxAff_sp.symm
    ipm have hyAff_done consuming [hy0, hy1, hy2, hy3, hy4] by AtomSep.Entails.of_eq hyAff_sp.symm
    ipm update hxAff_u consuming hxAff_done by (fe51_reclaim (ab 0 + 320#64) xAff)
    ipm update hyAff_u consuming hyAff_done by (fe51_reclaim (ab 0 + 360#64) yAff)
    v5_ipm_do prog_reclaim
    ipm exit
    have hinv := inv_chain_eq (fe51ToFp pt.Z) _ _ _ _ ht19_fp ht3_fp ht24_fp hrecip_fp
    have ⟨haff_x, haff_y⟩ := ed51Valid_affine_coords hV
    have hx_aff : fe51ToFp xAff = P.x := by rw [hxAff_fp, hinv]; exact haff_x
    have hy_aff : fe51ToFp yAff = P.y := by rw [hyAff_fp, hinv]; exact haff_y
    have hr0_eq : r0 = if P.x % 2 == 1 then 1#64 else 0#64 := by
      rw [hr0, bb_neg_bit_eq]
      have hm51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl
      simp only [hm51, umaddl_ushr51_19]
      have hneg := SqrtRatioMath.fe51_is_negative_bit hxAff_t.toWide
      rw [hx_aff] at hneg
      simpa only [fe51Quot, fe51WeakReduce] using hneg
    have hYpack : Field51Base.fe51ToBytesPure yAff = natToLeBytes 32 P.y := by
      rw [← hy_aff]; exact Field51Base.fe51ToBytesPure_eq_natToLeBytes hyAff_t.toWide
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, Val.as64]
    rw [← v5_pack32_encodeEd _ _ _ _ _ P hV.2.1 (by
      dsimp only [Field51Base.fe51ToBytesPure, Field51Base.fe51CanonLimbs,
        Field51Base.fe51CanonFromWeak, fe51Quot, fe51WeakReduce] at hYpack
      exact hYpack)]
    rw [← ptsTo32_join_bytes]
    have hm51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl
    simp only [hr0_eq, hm51, umaddl_ushr51_19]
    sep_perm
  · cases hxs

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMont
