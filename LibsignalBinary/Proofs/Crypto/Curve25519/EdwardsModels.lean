/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.C25519V5ProjPointDoubleDecomp
import GeneratedLean.VDec.C25519V5EdAddAffNielsDecomp
import GeneratedLean.VDec.C25519V5EdSubAffNielsDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Verification of Twisted Edwards `curve_models` (`EdwardsModels`)

Proves `proj_double_atom_ok`, `ed_add_affine_niels_atom_ok`, and `ed_sub_affine_niels_atom_ok`
via ProofLib V5 (`ProofLib.Arm64.V5`) against `C25519V5ProjPointDoubleDecomp`,
`C25519V5EdAddAffNielsDecomp`, and `C25519V5EdSubAffNielsDecomp`, and exports the full
`curve_models` surface in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_assoc sepConj_elim_left sepConj_elim_right pure_sepConj_elim_left
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (Val V4CallSpec CallConv CallConvTable wpOps)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx arm64V4Arch FrameChunksAbLayout
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith readCallConvArgs readCallConvRets callConvToCallSig?
)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall fnSpecAt_of_abiCallOk_seam mkV4SretSpec wpProgOps_call_ext_sret
)
open VerifiedLibraries.Common (EdPoint edAdd edSub fpMul)
open LibsignalBinary.Generated.Crypto (
  rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
  rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
  rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight Fe51Wide bias16_0 fe51Bytes fe51ToFp
  fe51Add fe51Add_wide_of_tight fe51Sub fe51Sub_props fe51MulSym fe51Pow2kSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid AffineNiels51 affineNiels51Bytes AffineNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec projDoubleSpec edAddAffineNielsSpec edSubAffineNielsSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51Double projDouble_completed_valid edAddAffineNiels_completed_valid
  edSubAffineNiels_completed_valid ptsTo_proj51Bytes_eq ptsTo_affineNiels51Bytes_eq
  ptsTo_fe51Bytes_u128_eq bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  edAffineNielsCallOffsets fe51Add_comm lit_bias16_0 lit_bias16_k lit_mask51
)
open GeneratedLean.VDec.C25519V5ProjPointDoubleDecomp (
  projPointDouble_cc projPointDouble_ccTable projPointDouble_hints
  projPointDouble_l1 projPointDouble_atom_ok projPointDouble_no_tpidr
)
open GeneratedLean.VDec.C25519V5EdAddAffNielsDecomp (
  c25519EdAddAffNiels_cc c25519EdAddAffNiels_ccTable c25519EdAddAffNiels_hints
  c25519EdAddAffNiels_l2 c25519EdAddAffNiels_lowerSoundWith
)
open GeneratedLean.VDec.C25519V5EdSubAffNielsDecomp (
  c25519EdSubAffNiels_cc c25519EdSubAffNiels_ccTable c25519EdSubAffNiels_hints
  c25519EdSubAffNiels_l2 c25519EdSubAffNiels_lowerSoundWith
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  completedAsProjective_valid completedAsExtended_valid edAsProjNiels_valid
)
export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  edProjNielsCallOffsets edAffineNielsCallOffsets
  ed_add_proj_niels_atom_ok ed_sub_proj_niels_atom_ok
)

@[expose] def projDoubleCallOffsets : List Nat := [0x30, 0x40, 0x50, 0xa4]

private abbrev projDoubleAtom :=
  rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
private abbrev addAffAtom :=
  rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
private abbrev subAffAtom :=
  rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom

/-! ## 1. Shared V5 Helpers & External Callee Contracts -/

private theorem bv64_shl1_eq_add (x : BitVec 64) : x <<< (1 : Nat) = x + x := by bv_solve
private theorem bv64_bias0_add_dbl (x : BitVec 64) : bias16_0 + (x + x) = x + (x + bias16_0) := by bv_omega

private theorem ptr_off_bnd {p : BitVec 64} {n off sz : Nat}
    (hp : p.toNat + n ≤ 2 ^ 64) (h : off + sz ≤ n) (hsz : 0 < sz := by omega) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hlt : off < 2 ^ 64 := by omega
  have hlt2 : p.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2]
  omega

private theorem atomVeneersLoaded_of_offsets {atom : CodeAtom} {pl : LinkPlacement}
    (offs : List Nat)
    (hall : atom.relocs.all (fun r => decide ((r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ offs)) = true)
    (hven : ∀ off ∈ offs, pl.veneerAt atom.id off = none) :
    ∀ ctx : SepProp, ctx ⊢ AtomVeneersLoaded atom pl := by
  intro ctx
  have hemp : ctx ⊢ emp := by
    rw [← AtomSep.sepConj_emp ctx]; exact sepConj_elim_right _ _
  refine Entails.trans hemp (atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset ?_)
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr) hk

private theorem fe51Bytes_eq_u64x5 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU64 p dq fe.l0 ∗ ptsToU64 (p + 8#64) dq fe.l1 ∗
       ptsToU64 (p + 16#64) dq fe.l2 ∗ ptsToU64 (p + 24#64) dq fe.l3 ∗
       ptsToU64 (p + 32#64) dq fe.l4) := by
  unfold fe51Bytes ptsToU64
  repeat rw [ptsTo_append (by simp)]
  simp only [List.length_append, ProofLib.Core.V5.leBytes64_len, sepConj_assoc]

private theorem ptsTo_completed51_eq (p : BitVec 64) (dq : Dfrac) (c : Completed51Point) :
    ptsTo p dq (completed51Bytes c) =
      (ptsTo p dq (fe51Bytes c.X) ∗ ptsTo (p + 40#64) dq (fe51Bytes c.Y) ∗
       ptsTo (p + 80#64) dq (fe51Bytes c.Z) ∗ ptsTo (p + 120#64) dq (fe51Bytes c.T)) := by
  unfold completed51Bytes
  repeat rw [ptsTo_append (by simp [Field51Base.length_fe51Bytes])]
  simp only [List.length_append, Field51Base.length_fe51Bytes, sepConj_assoc]

private def ed51XYPtsTo (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) : SepProp :=
  ptsTo p dq (AsmCore.leBytes64 pt.X.l0) ∗ ptsTo (p + 8#64) dq (AsmCore.leBytes64 pt.X.l1) ∗
  ptsTo (p + 16#64) dq (AsmCore.leBytes64 pt.X.l2) ∗ ptsTo (p + 24#64) dq (AsmCore.leBytes64 pt.X.l3) ∗
  ptsTo (p + 32#64) dq (AsmCore.leBytes64 pt.X.l4) ∗
  ptsTo (p + 40#64) dq (AsmCore.leBytes64 pt.Y.l0) ∗ ptsTo (p + 48#64) dq (AsmCore.leBytes64 pt.Y.l1) ∗
  ptsTo (p + 56#64) dq (AsmCore.leBytes64 pt.Y.l2) ∗ ptsTo (p + 64#64) dq (AsmCore.leBytes64 pt.Y.l3) ∗
  ptsTo (p + 72#64) dq (AsmCore.leBytes64 pt.Y.l4)

private theorem ed51_split_xy_zt (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ed51XYPtsTo p dq pt ∗ ptsTo (p + 80#64) dq (fe51Bytes pt.Z) ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51Bytes_eq]; dsimp only [ed51PtsTo, ed51XYPtsTo]
  rw [fe51Bytes_eq_u64x5 p, fe51Bytes_eq_u64x5 (p + 40#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, ptsToU64]

private theorem zipSimdLanes_add2d (a0 a1 b0 b1 : BitVec 64) :
    AsmCore.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0)
        (fun a b => if false = true then a - b else a + b) =
      (a1 + b1) ++ (a0 + b0) := by
  change AsmCore.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a + b) = _
  rw [AtomSep.zipSimdLanes_true_64]
  dsimp only [List.range, List.range.loop, List.foldl]
  have hlow (x y : BitVec 64) : (y ++ x) &&& 0xffffffffffffffff#128 = x.zeroExtend 128 := by bv_bits
  have hhi (x y : BitVec 64) : ((y ++ x) >>> 64) &&& 0xffffffffffffffff#128 = y.zeroExtend 128 := by bv_bits
  have hor (x y : BitVec 64) : 0#128 ||| x.zeroExtend 128 ||| (y.zeroExtend 128 <<< 64) = y ++ x := by bv_bits
  have hadd (x y : BitVec 64) :
      (x.zeroExtend 128 + y.zeroExtend 128) &&& 0xffffffffffffffff#128 = (x + y).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq
    have hmask : (18446744073709551615 : Nat) = 2 ^ 64 - 1 := rfl
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : x.toNat + y.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : 18446744073709551615 < 2 ^ 128),
      hmask, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : (x.toNat + y.toNat) % 2 ^ 64 < 2 ^ 128)]
  simp only [Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, hlow, hhi, hadd, hor]

private def fe51Pow2kV4Spec (dst src : BitVec 64) (dq : Dfrac) (fe : Fe51) (k : Nat) :
    V4CallSpec SepProp :=
  mkV4SretSpec 1 2
    (fun sret xs =>
      ⌜sret = dst ∧ xs = [src, BitVec.ofNat 64 k] ∧ Fe51Wide fe ∧ 0 < k ∧ k < 2 ^ 32 ∧
        dst.toNat + 40 ≤ 2 ^ 64 ∧ src.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 40 ∗ ptsTo src dq (fe51Bytes fe))
    (fun _ _ =>
      (AtomSep.sepExists fun out : Fe51 =>
        ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
        ptsTo dst .full (fe51Bytes out)) ∗
      ptsTo src dq (fe51Bytes fe))

private def fe51MulV4Spec (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
    V4CallSpec SepProp :=
  mkV4SretSpec 1 2
    (fun sret xs =>
      ⌜sret = dst ∧ xs = [pA, pB] ∧ Fe51Wide a ∧ Fe51Wide b ∧
        dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 40 ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b))
    (fun _ _ =>
      (AtomSep.sepExists fun out : Fe51 =>
        ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
        ptsTo dst .full (fe51Bytes out)) ∗
      ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b))

private def projDoubleExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s => if s == 0 then pl.symAddr fe51Pow2kSym else pl.atomAddr projDoubleAtom.id
  calls := fun s c sp => s = 0 ∧ c = 1 ∧ ∃ dst src dq fe k, sp = fe51Pow2kV4Spec dst src dq fe k
  callsInd := fun _ _ _ => False
  callConvs := projPointDouble_ccTable

private def projDoubleProg : MidProg :=
  MidProg.add MidProg.empty 1 {
    fn := projPointDouble_l1
    cc := 0
    abPred := FrameChunksAbLayout projPointDouble_hints.frameSize projPointDouble_hints.chunks
  }

private theorem wpProgOps_call_fe51Pow2k {pl : LinkPlacement} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    {dst src : BitVec 64} {dq : Dfrac} {fe : Fe51}
    (hArgs : ProofLib.V4.envGetList env argVars = ([src, 1#64] ++ [dst]).map (Val.int .w64))
    (hWide : Fe51Wide fe)
    (hDst : dst.toNat + 40 ≤ 2 ^ 64)
    (hSrc : src.toNat + 40 ≤ 2 ^ 64)
    (hPre : Pre ⊢ (ptsToUninit dst 40 ∗ ptsTo src dq (fe51Bytes fe)) ∗ F)
    (hCont : ∀ out : Fe51, Fe51Tight out → fe51ToFp out = iterFpSq 1 (fe51ToFp fe) →
      (ptsTo dst .full (fe51Bytes out) ∗ ptsTo src dq (fe51Bytes fe) ∗ F) ⊢
        wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased projDoubleProg (projDoubleExt pl) cfg (fun o _ => onExit o))
          .erased (projDoubleExt pl) cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased projDoubleProg (projDoubleExt pl) cfg (fun o _ => onExit o))
      .erased (projDoubleExt pl) cfg ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext_sret (P := projDoubleProg) (ext := projDoubleExt pl)
    (nArgs := 2) (sretPtr := dst) (xs := [src, 1#64]) (F := F) rfl
    ⟨rfl, rfl, dst, src, dq, fe, 1, rfl⟩ hArgs rfl ?_ ?_
  · refine Entails.trans hPre (AtomSep.sepConj_mono ?_ Entails.rfl)
    exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, hWide, by decide, by decide, hDst, hSrc⟩ Entails.rfl
  · rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun out => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨ht, hfp⟩ => ?_
    exact Entails.trans (by sep_perm) (hCont out ht hfp)

private def affNielsExt (pl : LinkPlacement) (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) : Arm64EnvCtx where
  symAddr := fun s => if s == 0 then pl.symAddr fe51MulSym else pl.atomAddr atom.id
  calls := fun s c sp => s = 0 ∧ c = 1 ∧ ∃ dst pA pB dA dB a b, sp = fe51MulV4Spec dst pA pB dA dB a b
  callsInd := fun _ _ _ => False
  callConvs := ccTable

/-! ## 2. `ProjectivePoint::double` (`proj_double_atom_ok`) -/

private theorem fe51_reclaim (p : BitVec 64) (fe : Fe51) :
    ptsTo p .full (fe51Bytes fe) ⊢ |==> ptsToUninit p 40 := by
  have h := AtomSep.ptsTo_uninit_of_full p (fe51Bytes fe)
  rwa [Field51Base.length_fe51Bytes] at h

private theorem bupd_pair {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (AtomSep.sepConj_mono h1 h2) (AtomSep.bupd_sepConj Q1 Q2)

private theorem reclaim_fe51_x5 {p1 p2 p3 p4 p5 : BitVec 64} {f1 f2 f3 f4 f5 : Fe51}
    {Pre R Post : SepProp}
    (hPre : Pre ⊢ ptsTo p1 .full (fe51Bytes f1) ∗ ptsTo p2 .full (fe51Bytes f2) ∗
      ptsTo p3 .full (fe51Bytes f3) ∗ ptsTo p4 .full (fe51Bytes f4) ∗
      ptsTo p5 .full (fe51Bytes f5) ∗ R)
    (hPost : (ptsToUninit p1 40 ∗ ptsToUninit p2 40 ∗ ptsToUninit p3 40 ∗
      ptsToUninit p4 40 ∗ ptsToUninit p5 40 ∗ R) ⊢ Post) :
    Pre ⊢ |==> Post := by
  refine Entails.trans hPre ?_
  have h5 := bupd_pair (fe51_reclaim p1 f1) (bupd_pair (fe51_reclaim p2 f2)
    (bupd_pair (fe51_reclaim p3 f3) (bupd_pair (fe51_reclaim p4 f4)
      (bupd_pair (fe51_reclaim p5 f5) (AtomSep.bupd_intro R)))))
  exact Entails.trans h5 (AtomSep.bupd_mono hPost)

private theorem wpBlockTerm_apply_framed
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {fn : ProofLib.V4.V4Fn} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {blkId : ProofLib.V4.BlockId} {args : List Val}
    {Pre SubPre R : SepProp} {SubPost Post TailPost : List Val → SepProp}
    (hSplit : Pre ⊢ SubPre ∗ R)
    (hSub : SubPre ⊢ ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg fn ab SubPost (fun _ => ⌜False⌝) (fun o _ => onExit o) blkId args)
    (hPost : ∀ vs, (R ∗ SubPost vs) ⊢ Post vs) :
    Pre ⊢ ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg fn ab Post TailPost (fun o _ => onExit o) blkId args := by
  refine Entails.trans (Entails.trans hSplit (Entails.of_eq (AtomSep.sepConj_comm SubPre R))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl hSub) ?_
  refine Entails.trans (ProofLib.Core.V5.wpBlockTerm_frame_l
    (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
    .erased ext cfg fn ab SubPost (fun _ => ⌜False⌝) (fun o _ => onExit o)
    (ProofLib.Core.V5.HasSyscallFrame.frame_l (A := arm64V4Arch) (lm := .erased) cfg (fun o _ => onExit o))
    R blkId args) ?_
  change (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)).logic.Entails _ _
  apply ProofLib.V4.wpBlockTerm_mono
  · exact hPost
  · intro _
    exact Entails.trans (Entails.of_eq (AtomSep.sepConj_comm R ⌜False⌝))
      (pure_sepConj_elim_left False.elim)
  · intro _ _ h; exact h

private theorem wpOps_frame_block
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {fn : ProofLib.V4.V4Fn} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {blkId : ProofLib.V4.BlockId}
    {ops : List ProofLib.V4.Op} {env : List Val} {t : ProofLib.V4.Term}
    {Pre SubPre R : SepProp} {SubPost Post TailPost : List Val → SepProp}
    (hSplit : Pre ⊢ SubPre ∗ R)
    (hSub : SubPre ⊢ wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) ops env (fun env' =>
        ProofLib.V4.wpTerm
          (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
          .erased ext blkId
          (ProofLib.V4.wpBlockTerm
            (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
            .erased ext cfg fn ab SubPost (fun _ => ⌜False⌝) (fun o _ => onExit o))
          SubPost (fun _ => ⌜False⌝) t env'))
    (hPost : ∀ vs, (R ∗ SubPost vs) ⊢ Post vs) :
    Pre ⊢ wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) ops env (fun env' =>
        ProofLib.V4.wpTerm
          (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
          .erased ext blkId
          (ProofLib.V4.wpBlockTerm
            (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
            .erased ext cfg fn ab Post TailPost (fun o _ => onExit o))
          Post TailPost t env') := by
  let A := ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)
  have hSys := ProofLib.Core.V5.HasSyscallFrame.frame_l (A := arm64V4Arch) (lm := .erased) cfg (fun o _ => onExit o)
  refine Entails.trans (Entails.trans hSplit (Entails.of_eq (AtomSep.sepConj_comm SubPre R))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl hSub) ?_
  refine Entails.trans (ProofLib.V4.wpOps_frame_l A .erased ext cfg ab (fun o _ => onExit o) hSys R ops env _) ?_
  change A.logic.Entails _ _
  refine ProofLib.V4.wpOps_mono A .erased ext cfg ab (fun _ _ h => h) ops env fun env' => ?_
  refine Entails.trans (ProofLib.V4.wpTerm_frame_l A .erased ext blkId _ SubPost (fun _ => ⌜False⌝) R t env') ?_
  change A.logic.Entails _ _
  refine ProofLib.V4.wpTerm_mono A .erased ext blkId ?_ hPost ?_ t env'
  · intro b vs
    refine Entails.trans (ProofLib.Core.V5.wpBlockTerm_frame_l A .erased ext cfg fn ab SubPost
      (fun _ => ⌜False⌝) (fun o _ => onExit o) hSys R b vs) ?_
    change A.logic.Entails _ _
    exact ProofLib.V4.wpBlockTerm_mono A .erased ext cfg fn ab hPost
      (fun _ => Entails.trans (Entails.of_eq (AtomSep.sepConj_comm R ⌜False⌝)) (pure_sepConj_elim_left False.elim))
      (fun _ _ h => h) b vs
  · intro _
    exact Entails.trans (Entails.of_eq (AtomSep.sepConj_comm R ⌜False⌝)) (pure_sepConj_elim_left False.elim)

private theorem projDouble_alloca_rejoin (b : BitVec 64) :
    (ptsToUninit b 8 ∗ ptsToUninit (b + 8#64) 40 ∗ ptsToUninit (b + 48#64) 40 ∗
     ptsToUninit (b + 88#64) 40 ∗ ptsToUninit (b + 128#64) 40 ∗ ptsToUninit (b + 168#64) 8 ∗
     ptsToUninit (b + 176#64) 40 ∗ ptsToUninit (b + 216#64) 8) ⊢
      ptsToUninit b 224 := by
  refine Entails.of_eq ?_
  rw [show (224 : Nat) = 8 + (40 + (40 + (40 + (40 + (8 + (40 + 8)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private def projDoubleBlk1Args (outPtr fp : BitVec 64) (XX YY ZZ : Fe51) : List Val :=
  [.int .w64 36028797018963952#64, .int .w64 (YY.l3 - XX.l3), .int .w64 YY.l4, .int .w64 XX.l4,
   .int .w64 (XX.l3 + YY.l3), .int .w64 (XX.l0 + YY.l0), .int .w64 (XX.l2 + YY.l2),
   .int .w64 36028797018963664#64, .int .w64 (XX.l1 + YY.l1),
   .int .w64 (YY.l0 + 36028797018963664#64 - XX.l0), .int .w64 (YY.l2 - XX.l2 + 36028797018963952#64),
   .int .w64 (YY.l1 - XX.l1 + 36028797018963952#64), .int .w64 (YY.l4 - XX.l4 + 36028797018963952#64),
   .int .w64 outPtr, .int .w64 (ZZ.l3 <<< 1), .int .w64 (ZZ.l2 <<< 1), .int .w64 (ZZ.l1 <<< 1),
   .int .w64 ZZ.l0, .int .w64 (ZZ.l4 <<< 1), .int .w64 fp]

private theorem projDouble_block12
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (outPtr : BitVec 64) (XX YY ZZ B : Fe51) :
    (ptsTo (ab 0 + 176#64) .full (fe51Bytes B) ∗ ptsToUninit outPtr 160) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased projDoubleProg (projDoubleExt pl) {} (fun o _ => onExit o))
        .erased (projDoubleExt pl) {} projPointDouble_l1 ab
        (fun _ => ptsTo (ab 0 + 176#64) .full (fe51Bytes B) ∗
          ptsTo outPtr .full (completed51Bytes
            ⟨fe51Sub B (fe51Add XX YY), fe51Add XX YY, fe51Sub YY XX,
             fe51Sub (fe51Double ZZ) (fe51Sub YY XX)⟩))
        tailPost (fun o _ => onExit o)
        1 (projDoubleBlk1Args outPtr (ab 0 + 224#64) XX YY ZZ) := by
  dsimp only [projDoubleBlk1Args]
  conv => lhs; rw [fe51Bytes_eq_u64x5 (ab 0 + 176#64) .full B]
  conv => lhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64]
  prog_alloca_split outPtr into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
  prog_enter
  prog_steps
  -- At Term.ret []
  let outC : Completed51Point :=
    ⟨fe51Sub B (fe51Add XX YY), fe51Add XX YY, fe51Sub YY XX, fe51Sub (fe51Double ZZ) (fe51Sub YY XX)⟩
  change _ ⊢ ptsTo (ab 0 + 176#64) .full (fe51Bytes B) ∗ ptsTo outPtr .full (completed51Bytes outC)
  rw [fe51Bytes_eq_u64x5 (ab 0 + 176#64) .full B, ptsTo_completed51_eq outPtr .full outC,
    fe51Bytes_eq_u64x5 outPtr, fe51Bytes_eq_u64x5 (outPtr + 40#64),
    fe51Bytes_eq_u64x5 (outPtr + 80#64), fe51Bytes_eq_u64x5 (outPtr + 120#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Val.encodeLE, Val.as64, ptsToU64]
  dsimp only [outC, fe51Add, fe51Sub, fe51Double, Field51Base.fe51WeakReduce]
  simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_shl1_eq_add,
    bv64_sub_add_eq, bv64_zext32_trunc32_shr51, bv64_bias0_add_dbl, BitVec.add_assoc]
  sep_perm

private def projDoublePost (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (pt : Proj51Point) (P : EdPoint) : SepProp :=
  (AtomSep.sepExists fun out : Completed51Point =>
    ⌜Completed51Valid out (edAdd P P)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
  ptsTo inPtr dqIn (proj51Bytes pt)

private def projDoubleV4Spec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (pt : Proj51Point) (P : EdPoint) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 outPtr, .int .w64 inPtr] ∧ Proj51Valid pt P ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧ inPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗ ptsTo inPtr dqIn (proj51Bytes pt)
  post := fun _ _ => projDoublePost outPtr inPtr dqIn pt P

theorem proj_double_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxPow2k : SepProp} [SepPersistent ctxPow2k]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (pt : Proj51Point) (P : EdPoint)
    (hPow2k : ∀ (dst src : BitVec 64) (dq : Dfrac) (fe : Fe51) (k : Nat),
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctxPow2k (fe51Pow2kSpec dst src dq fe k))
    (hven : ∀ off ∈ projDoubleCallOffsets,
      pl.veneerAt
        rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id)
      (CodeAtomLoaded
        rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
        pl ∗ ctxPow2k)
      (projDoubleSpec outPtr inPtr dqIn pt P) := by
  let ctx := CodeAtomLoaded projDoubleAtom pl ∗ ctxPow2k
  let ext := projDoubleExt pl
  let stackOf : Nat → Nat := fun s => if s == 0 then 96 else 416
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCalls hLookup hSig
    rcases hCalls with ⟨rfl, rfl, dst, src, dq, fe, k, rfl⟩
    have hPowCtx : AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dq fe k) :=
      AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hPow2k dst src dq fe k)
    have h1 : ext.callConvs.lookup 1 = some (ProofLib.Arm64.V4.aapcs64Sret 2) := rfl
    rw [h1] at hLookup
    cases hLookup
    refine fnSpecAt_of_abiCallOk_seam hSig (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => ?_) hPowCtx
    · dsimp only [fe51Pow2kV4Spec, mkV4SretSpec, fe51Pow2kSpec, readCallConvArgs]
      apply pure_sepConj_elim_left
      rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases List.cons.inj h2 with ⟨h0, h2'⟩
      rcases List.cons.inj h2' with ⟨hk, _⟩
      have hkx : BitVec.truncate 32 rb.x1 = BitVec.ofNat 32 k := by
        change rb.x1 = BitVec.ofNat 64 k at hk
        rw [hk]; bv_solve
      exact AtomSep.pure_sepConj_intro_left ⟨h1, h0, hkx, h4, h5, h3, h6, h7⟩ Entails.rfl
    · dsimp only [fe51Pow2kV4Spec, mkV4SretSpec, fe51Pow2kSpec, readCallConvArgs, readCallConvRets]
      exact Entails.rfl
  have hLinked : Arm64ProgLinked onExit ctx projDoubleProg ext stackOf .sysv := by
    dsimp only [projDoubleProg]
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hCalls => ?_
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit projDoubleAtom pl ctx
      projPointDouble_ccTable projPointDouble_cc projPointDouble_hints projPointDouble_l1 envCtx
      96 (fun _ => 96) rfl (fun _ h => h) (sepConj_elim_left _ _)
      (atomVeneersLoaded_of_offsets projDoubleCallOffsets (by decide) hven ctx)
      projPointDouble_atom_ok projPointDouble_no_tpidr (by decide)
      fun desc calleeCc sig spec hmem hcc hsig hcall => ?_
    have hd : desc = { sym := 0, target := .sym fe51Pow2kSym false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } := by
      simpa [projPointDouble_hints, fe51Pow2kSym] using hmem
    subst hd
    refine ⟨rfl, ?_⟩
    simpa [ext, projDoubleExt, stackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
      hCalls 0 1 calleeCc sig spec hcc hsig hcall
  have hOk : AbiCallOk onExit (ext.symAddr 1) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec projPointDouble_cc (stackOf 1) (projDoubleV4Spec outPtr inPtr dqIn pt P)) .sysv := by
    refine abiCallOk_of_wpProgCall (tp := 0#64) (sym := 1) (ccId := 0) (cc := projPointDouble_cc)
      (sig := (callConvToCallSig? projPointDouble_cc 416 .sysv).get (by rfl)) hLinked rfl rfl ?_
    intro args
    dsimp only [projDoubleV4Spec]
    apply pure_sepConj_elim_left
    rintro ⟨rfl, hpt, hout_bnd, hin_bnd⟩
    prog_inline
    intro ab _
    have hAllocEq :
        ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep projPointDouble_l1.allocas ab =
          (⌜(ab 0).toNat + 224 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 224) := by
      have h1 : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep projPointDouble_l1.allocas ab =
          (⌜(ab 0).toNat + 224 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 224 ∗ emp) := rfl
      rw [h1, AtomSep.sepConj_emp]
    conv => lhs; rw [hAllocEq]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 224 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hab224 => ?_
    prog_alloca_split (ab 0) into [8, 40, 40, 40, 16, 16, 8, 8, 40, 8]
    conv => lhs; rw [ptsTo_proj51Bytes_eq inPtr dqIn pt]
    prog_enter
    prog_steps
    -- Call 1: XX = X^2 at ab 0 + 8
    refine wpProgOps_call_fe51Pow2k rfl hpt.1.1.toWide
      (ptr_off_bnd hab224 (by omega)) (by simpa using ptr_off_bnd hin_bnd (off := 0) (sz := 40) (by omega))
      (by sep_frame; exact Entails.rfl) fun XX hXX_t hXX_fp => ?_
    prog_steps
    -- Call 2: YY = Y^2 at ab 0 + 48
    refine wpProgOps_call_fe51Pow2k rfl hpt.1.2.1.toWide
      (ptr_off_bnd hab224 (by omega)) (ptr_off_bnd hin_bnd (off := 40) (sz := 40) (by omega))
      (by sep_frame; exact Entails.rfl) fun YY hYY_t hYY_fp => ?_
    prog_steps
    -- Call 3: ZZ = Z^2 at ab 0 + 88
    refine wpProgOps_call_fe51Pow2k rfl hpt.1.2.2.toWide
      (ptr_off_bnd hab224 (by omega)) (ptr_off_bnd hin_bnd (off := 80) (sz := 40) (by omega))
      (by sep_frame; exact Entails.rfl) fun ZZ hZZ_t hZZ_fp => ?_
    -- Put ZZ, X, Y at front and split on LHS only
    refine Entails.trans (by sep_frame; exact Entails.rfl :
        _ ⊢ (ptsTo (ab 0 + 88#64) .full (fe51Bytes ZZ) ∗
             ptsTo inPtr dqIn (fe51Bytes pt.X) ∗
             ptsTo (inPtr + 40#64) dqIn (fe51Bytes pt.Y)) ∗ _) ?_
    conv => lhs; rw [fe51Bytes_eq_u64x5 (ab 0 + 88#64) .full ZZ,
      ptsTo_fe51Bytes_u128_eq inPtr dqIn pt.X,
      ptsTo_fe51Bytes_u128_eq (inPtr + 40#64) dqIn pt.Y]
    conv => lhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, ptsToU64]
    prog_steps
    -- Combine stored limbs at ab 0 + 128 into fe51Add pt.Y pt.X
    conv => lhs; simp only [zipSimdLanes_add2d]
    have hYpX_eq :
        (ptsTo (ab 0 + 128#64) .full (Val.encodeLE .w128 (.v128 ((pt.Y.l1 + pt.X.l1) ++ (pt.Y.l0 + pt.X.l0)))) ∗
         ptsTo (ab 0 + 144#64) .full (Val.encodeLE .w128 (.v128 ((pt.Y.l3 + pt.X.l3) ++ (pt.Y.l2 + pt.X.l2)))) ∗
         ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w64 (.int .w64 (pt.Y.l4 + pt.X.l4)))) =
          ptsTo (ab 0 + 128#64) .full (fe51Bytes (fe51Add pt.Y pt.X)) := by
      rw [ptsTo_fe51Bytes_u128_eq]
      simp only [fe51Add, ptsToU128, ptsToU64, Val.encodeLE, BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by
      rw [← hYpX_eq]; sep_frame; exact Entails.rfl :
        _ ⊢ ptsTo (ab 0 + 128#64) .full (fe51Bytes (fe51Add pt.Y pt.X)) ∗ _) ?_
    -- Call 4: B = (Y + X)^2 at ab 0 + 176
    refine wpProgOps_call_fe51Pow2k rfl (fe51Add_wide_of_tight hpt.1.2.1 hpt.1.1).1
      (ptr_off_bnd hab224 (by omega)) (ptr_off_bnd hab224 (by omega))
      (by sep_frame; exact Entails.rfl) fun B hB_t hB_fp => ?_
    -- Put XX, YY at front, split into u64x5 on LHS only; step to `Term.br 1`
    refine Entails.trans (by sep_frame; exact Entails.rfl :
        _ ⊢ (ptsTo (ab 0 + 8#64) .full (fe51Bytes XX) ∗
             ptsTo (ab 0 + 48#64) .full (fe51Bytes YY)) ∗ _) ?_
    conv => lhs; rw [fe51Bytes_eq_u64x5 (ab 0 + 8#64) .full XX,
      fe51Bytes_eq_u64x5 (ab 0 + 48#64) .full YY]
    conv => lhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, ptsToU64]
    prog_steps 22
    -- Apply `projDouble_block12` with untouched resources framed
    let outC : Completed51Point :=
      ⟨fe51Sub B (fe51Add XX YY), fe51Add XX YY, fe51Sub YY XX, fe51Sub (fe51Double ZZ) (fe51Sub YY XX)⟩
    refine wpBlockTerm_apply_framed
      (SubPre := ptsTo (ab 0 + 176#64) .full (fe51Bytes B) ∗ ptsToUninit outPtr 160)
      (by sep_frame; exact Entails.rfl)
      (projDouble_block12 onExit pl ab (fun _ => ⌜False⌝) outPtr XX YY ZZ B)
      (fun _ => ?_)
    -- Postcondition: reclaim 5 stack Fe51s, rejoin 224B stack + `inPtr`, pack `outC`
    rw [hAllocEq]; dsimp only [projDoublePost]
    apply reclaim_fe51_x5
      (p1 := ab 0 + 8#64) (p2 := ab 0 + 48#64) (p3 := ab 0 + 88#64)
      (p4 := ab 0 + 128#64) (p5 := ab 0 + 176#64)
      (f1 := XX) (f2 := YY) (f3 := ZZ) (f4 := fe51Add pt.Y pt.X) (f5 := B)
    · rw [fe51Bytes_eq_u64x5 (ab 0 + 8#64), fe51Bytes_eq_u64x5 (ab 0 + 48#64),
        fe51Bytes_eq_u64x5 (ab 0 + 88#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_frame; exact Entails.rfl
    · have hValid := projDouble_completed_valid hpt hXX_t hYY_t hZZ_t hB_t hXX_fp hYY_fp hZZ_fp hB_fp
      refine Entails.trans ?_
        (AtomSep.sepConj_mono
          (AtomSep.pure_sepConj_intro_left hab224 (projDouble_alloca_rejoin (ab 0)))
          (AtomSep.sepConj_mono
            (Entails.trans (AtomSep.pure_sepConj_intro_left hValid Entails.rfl)
              (AtomSep.sepExists_intro (fun out : Completed51Point =>
                ⌜Completed51Valid out (edAdd P P)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) outC))
            Entails.rfl))
      conv => rhs; rw [ptsTo_proj51Bytes_eq inPtr dqIn pt,
        ptsTo_fe51Bytes_u128_eq inPtr dqIn pt.X, ptsTo_fe51Bytes_u128_eq (inPtr + 40#64) dqIn pt.Y]
      conv => rhs; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_perm
  refine AbiCallOk.conseq
    (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec projPointDouble_cc (stackOf 1) (projDoubleV4Spec outPtr inPtr dqIn pt P))
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl) hOk
  · dsimp only [projDoubleSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, projDoubleV4Spec, readCallConvArgs]
    apply pure_sepConj_elim_left
    rintro ⟨h8, h0, hpt, h1, h2⟩
    refine AtomSep.pure_sepConj_intro_left ⟨?_, hpt, h1, h2⟩ Entails.rfl
    change [Val.int .w64 rb.x8, Val.int .w64 rb.x0] = _
    rw [h8, h0]

/-! ## 3. `<&EdwardsPoint as Add/Sub<&AffineNielsPoint>>` -/

private theorem wpProgOps_call_fe51Mul {P : MidProg} {pl : LinkPlacement} {atom : CodeAtom}
    {ccTable : CallConvTable Arm64Loc} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    {dst pA pB : BitVec 64} {dA dB : Dfrac} {a b : Fe51}
    (hNone : P.fns 0 = none)
    (hArgs : ProofLib.V4.envGetList env argVars = ([pA, pB] ++ [dst]).map (Val.int .w64))
    (hA : Fe51Wide a) (hB : Fe51Wide b)
    (hDst : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (hPre : Pre ⊢ (ptsToUninit dst 40 ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b)) ∗ F)
    (hCont : ∀ out : Fe51, Fe51Tight out → fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b) →
      (ptsTo dst .full (fe51Bytes out) ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b) ∗ F) ⊢
        wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P (affNielsExt pl atom ccTable) cfg (fun o _ => onExit o))
          .erased (affNielsExt pl atom ccTable) cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P (affNielsExt pl atom ccTable) cfg (fun o _ => onExit o))
      .erased (affNielsExt pl atom ccTable) cfg ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext_sret (P := P) (ext := affNielsExt pl atom ccTable)
    (nArgs := 2) (sretPtr := dst) (xs := [pA, pB]) (F := F) hNone
    ⟨rfl, rfl, dst, pA, pB, dA, dB, a, b, rfl⟩ hArgs rfl ?_ ?_
  · refine Entails.trans hPre (AtomSep.sepConj_mono ?_ Entails.rfl)
    exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, hA, hB, hDst, hpA, hpB⟩ Entails.rfl
  · rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun out => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨ht, hfp⟩ => ?_
    exact Entails.trans (by sep_perm) (hCont out ht hfp)

private theorem affNiels_ext_sound (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (hCC1 : ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64Sret 2))
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b)) :
    Arm64ExtSound onExit (CodeAtomLoaded atom pl ∗ ctxMul) (affNielsExt pl atom ccTable)
      (fun s => if s == 0 then 224 else 528) .sysv := by
  intro s cId cc sig sp hCalls hLookup hSig
  rcases hCalls with ⟨rfl, rfl, dst, pA, pB, dA, dB, a, b, rfl⟩
  have hMulCtx : AbiCallOk onExit (pl.symAddr fe51MulSym)
      (CodeAtomLoaded atom pl ∗ ctxMul) (fe51MulSpec dst pA pB dA dB a b) :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hMul dst pA pB dA dB a b)
  dsimp only [affNielsExt] at hLookup
  rw [hCC1] at hLookup; cases hLookup
  refine fnSpecAt_of_abiCallOk_seam hSig (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => ?_) hMulCtx
  · dsimp only [fe51MulV4Spec, mkV4SretSpec, fe51MulSpec, readCallConvArgs]
    apply pure_sepConj_elim_left
    rintro ⟨h8, hxs, hA, hB, h1, h2, h3⟩
    rcases List.cons.inj hxs with ⟨h0, hxs'⟩
    rcases List.cons.inj hxs' with ⟨h1', _⟩
    exact AtomSep.pure_sepConj_intro_left ⟨h8, h0, h1', hA, hB, h1, h2, h3⟩ Entails.rfl
  · dsimp only [fe51MulV4Spec, mkV4SretSpec, fe51MulSpec, readCallConvArgs, readCallConvRets]
    exact Entails.rfl

private theorem affNiels_alloca_rejoin (b : BitVec 64) :
    (ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 40 ∗
     ptsToUninit (b + 120#64) 40 ∗ ptsToUninit (b + 160#64) 40 ∗ ptsToUninit (b + 200#64) 8) ⊢
      ptsToUninit b 208 := by
  refine Entails.of_eq ?_
  rw [show (208 : Nat) = 40 + (40 + (40 + (40 + (40 + 8)))) from rfl]
  iterate 5 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private def affNielsPost (target : EdPoint) (outPtr selfPtr otherPtr : BitVec 64)
    (dqSelf dqOther : Dfrac) (pt : Ed51Point) (n : AffineNiels51) : SepProp :=
  (AtomSep.sepExists fun out : Completed51Point =>
    ⌜Completed51Valid out target⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
  ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (affineNiels51Bytes n)

private def affNielsV4Spec (target : EdPoint) (outPtr selfPtr otherPtr : BitVec 64)
    (dqSelf dqOther : Dfrac) (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint) :
    V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 outPtr, .int .w64 selfPtr, .int .w64 otherPtr] ∧
      Ed51Valid pt P ∧ AffineNiels51Valid n Q ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
    ptsTo otherPtr dqOther (affineNiels51Bytes n)
  post := fun _ _ => affNielsPost target outPtr selfPtr otherPtr dqSelf dqOther pt n

private def addAffProg : MidProg :=
  MidProg.add MidProg.empty 1 {
    fn := c25519EdAddAffNiels_l2
    cc := 0
    abPred := FrameChunksAbLayout c25519EdAddAffNiels_hints.frameSize c25519EdAddAffNiels_hints.chunks
  }

private def subAffProg : MidProg :=
  MidProg.add MidProg.empty 1 {
    fn := c25519EdSubAffNiels_l2
    cc := 0
    abPred := FrameChunksAbLayout c25519EdSubAffNiels_hints.frameSize c25519EdSubAffNiels_hints.chunks
  }

private def affNielsBlk1Args (ab0 outPtr selfPtr otherPtr : BitVec 64) : List Val :=
  [.int .w64 (ab0 + 160#64), .int .w64 (selfPtr + 120#64), .int .w64 (otherPtr + 80#64),
   .int .w64 outPtr, .int .w64 selfPtr, .int .w64 36028797018963952#64,
   .int .w64 19#64, .int .w64 36028797018963664#64, .int .w64 (ab0 + 208#64)]

private def affNielsOutC (isSub : Bool) (A B Txy2d Z : Fe51) : Completed51Point :=
  match isSub with
  | true => ⟨fe51Sub A B, fe51Add B A, fe51Sub (fe51Double Z) Txy2d, fe51Add Txy2d (fe51Double Z)⟩
  | false => ⟨fe51Sub A B, fe51Add B A, fe51Add Txy2d (fe51Double Z), fe51Sub (fe51Double Z) Txy2d⟩

private def affNielsBlk1Post (isSub : Bool) (ab0 outPtr selfPtr otherPtr : BitVec 64)
    (dqSelf dqOther : Dfrac) (pt : Ed51Point) (n : AffineNiels51) (A B : Fe51) : SepProp :=
  (AtomSep.sepExists fun Txy2d : Fe51 =>
    ⌜Fe51Tight Txy2d ∧ fe51ToFp Txy2d = fpMul (fe51ToFp pt.T) (fe51ToFp n.xy2d)⌝ ∗
    ptsTo (ab0 + 160#64) .full (fe51Bytes Txy2d) ∗
    ptsTo outPtr .full (completed51Bytes (affNielsOutC isSub A B Txy2d pt.Z))) ∗
  ptsTo (ab0 + 80#64) .full (fe51Bytes A) ∗ ptsTo (ab0 + 120#64) .full (fe51Bytes B) ∗
  ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes pt.Z) ∗
  ptsTo (selfPtr + 120#64) dqSelf (fe51Bytes pt.T) ∗
  ptsTo (otherPtr + 80#64) dqOther (fe51Bytes n.xy2d)

private theorem affNiels_linked (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : ProofLib.Arm64.V4.Arm64AtomHints) (fn : ProofLib.V4.V4Fn)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (hCC0 : ccTable.lookup 0 = some cc)
    (hCC1 : ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64Sret 2))
    (hCallees : ∀ d ∈ hints.callees,
      d = { sym := 0, target := .sym fe51MulSym false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv })
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      (∀ (desc : ProofLib.Arm64.V4.Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
        desc ∈ hints.callees → ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc 224 desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
        (CodeAtomLoaded atom pl ∗ ctxMul) ⊢ AtomSep.ABI.V2.FnSpecAt onExit
          (pl.resolveTarget desc.target desc.addend) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)) →
      ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id)
        (CodeAtomLoaded atom pl ∗ ctxMul) envCtx cc 528 .sysv
        (FrameChunksAbLayout hints.frameSize hints.chunks) fn)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b)) :
    Arm64ProgLinked onExit (CodeAtomLoaded atom pl ∗ ctxMul)
      (MidProg.add MidProg.empty 1 { fn := fn, cc := 0, abPred := FrameChunksAbLayout hints.frameSize hints.chunks })
      (affNielsExt pl atom ccTable) (fun s => if s == 0 then 224 else 528) .sysv := by
  have hExt := affNiels_ext_sound onExit pl atom ccTable hCC1 hMul
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) hCC0 fun envCtx _ _ _ hCalls => ?_
  refine hLower envCtx fun desc calleeCc sig spec hmem hcc hsig hcall => ?_
  have hd := hCallees desc hmem
  subst hd
  refine ⟨rfl, ?_⟩
  simpa [affNielsExt, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
    hCalls 0 1 calleeCc sig spec hcc hsig hcall

private theorem affNiels_alloca_eq (ab : ProofLib.V4.AllocaId → BitVec 64) :
    ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 208, align := 16 }] ab =
      (⌜(ab 0).toNat + 208 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 208) := by
  have h1 : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 208, align := 16 }] ab =
      (⌜(ab 0).toNat + 208 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 208 ∗ emp) := rfl
  rw [h1, AtomSep.sepConj_emp]

private theorem affNiels_close_post {isSub : Bool} {target : EdPoint}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {outPtr selfPtr otherPtr : BitVec 64}
    {dqSelf dqOther : Dfrac} {pt : Ed51Point} {n : AffineNiels51} {A B : Fe51} {Frame : SepProp}
    (hab208 : (ab 0).toNat + 208 ≤ 2 ^ 64)
    (hValid : ∀ Txy2d : Fe51, Fe51Tight Txy2d → fe51ToFp Txy2d = fpMul (fe51ToFp pt.T) (fe51ToFp n.xy2d) →
      Completed51Valid (affNielsOutC isSub A B Txy2d pt.Z) target)
    (hFrame : Frame ⊢ ptsTo (ab 0) .full (fe51Bytes (fe51Add pt.X pt.Y)) ∗
      ptsTo (ab 0 + 40#64) .full (fe51Bytes (fe51Sub pt.Y pt.X)) ∗
      ptsTo otherPtr dqOther (fe51Bytes n.y_plus_x) ∗
      ptsTo (otherPtr + 40#64) dqOther (fe51Bytes n.y_minus_x) ∗
      ed51XYPtsTo selfPtr dqSelf pt ∗ ptsToUninit (ab 0 + 200#64) 8) :
    (Frame ∗ affNielsBlk1Post isSub (ab 0) outPtr selfPtr otherPtr dqSelf dqOther pt n A B) ⊢
      |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 208, align := 16 }] ab ∗
        affNielsPost target outPtr selfPtr otherPtr dqSelf dqOther pt n) := by
  refine Entails.trans (AtomSep.sepConj_mono hFrame Entails.rfl) ?_
  dsimp only [affNielsBlk1Post, affNielsPost]
  refine Entails.trans (by sep_frame; exact Entails.rfl :
      _ ⊢ (AtomSep.sepExists fun Txy2d : Fe51 =>
        ⌜Fe51Tight Txy2d ∧ fe51ToFp Txy2d = fpMul (fe51ToFp pt.T) (fe51ToFp n.xy2d)⌝ ∗
        ptsTo (ab 0 + 160#64) .full (fe51Bytes Txy2d) ∗
        ptsTo outPtr .full (completed51Bytes (affNielsOutC isSub A B Txy2d pt.Z))) ∗ _) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun Txy2d => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hT_t, hT_fp⟩ => ?_
  rw [affNiels_alloca_eq ab]
  apply reclaim_fe51_x5
    (p1 := ab 0) (p2 := ab 0 + 40#64) (p3 := ab 0 + 80#64)
    (p4 := ab 0 + 120#64) (p5 := ab 0 + 160#64)
    (f1 := fe51Add pt.X pt.Y) (f2 := fe51Sub pt.Y pt.X) (f3 := A) (f4 := B) (f5 := Txy2d)
  · sep_frame; exact Entails.rfl
  · refine Entails.trans ?_
      (AtomSep.sepConj_mono
        (AtomSep.pure_sepConj_intro_left hab208 (affNiels_alloca_rejoin (ab 0)))
        (AtomSep.sepConj_mono
          (Entails.trans (AtomSep.pure_sepConj_intro_left (hValid Txy2d hT_t hT_fp) Entails.rfl)
            (AtomSep.sepExists_intro (fun out : Completed51Point =>
              ⌜Completed51Valid out target⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) _))
          Entails.rfl))
    conv => rhs; rw [ed51_split_xy_zt selfPtr dqSelf pt, ptsTo_affineNiels51Bytes_eq otherPtr dqOther n]
    sep_perm

private theorem affNiels_blk1_pack_post {isSub : Bool} {ab0 outPtr selfPtr otherPtr : BitVec 64}
    {dqSelf dqOther : Dfrac} {pt : Ed51Point} {n : AffineNiels51} {A B Txy2d : Fe51} {R : SepProp}
    (hT_t : Fe51Tight Txy2d) (hT_fp : fe51ToFp Txy2d = fpMul (fe51ToFp pt.T) (fe51ToFp n.xy2d))
    (hR : R ⊢ ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes pt.Z) ∗
      ptsTo (selfPtr + 120#64) dqSelf (fe51Bytes pt.T) ∗ ptsTo (otherPtr + 80#64) dqOther (fe51Bytes n.xy2d)) :
    (R ∗ ptsTo (ab0 + 80#64) .full (fe51Bytes A) ∗ ptsTo (ab0 + 120#64) .full (fe51Bytes B) ∗
     ptsTo (ab0 + 160#64) .full (fe51Bytes Txy2d) ∗
     ptsTo outPtr .full (completed51Bytes (affNielsOutC isSub A B Txy2d pt.Z))) ⊢
      affNielsBlk1Post isSub ab0 outPtr selfPtr otherPtr dqSelf dqOther pt n A B := by
  refine Entails.trans (AtomSep.sepConj_mono hR Entails.rfl) ?_
  dsimp only [affNielsBlk1Post]
  refine Entails.trans ?_
    (AtomSep.sepConj_mono
      (Entails.trans (AtomSep.pure_sepConj_intro_left ⟨hT_t, hT_fp⟩ Entails.rfl)
        (AtomSep.sepExists_intro (fun Txy2d : Fe51 =>
          ⌜Fe51Tight Txy2d ∧ fe51ToFp Txy2d = fpMul (fe51ToFp pt.T) (fe51ToFp n.xy2d)⌝ ∗
          ptsTo (ab0 + 160#64) .full (fe51Bytes Txy2d) ∗
          ptsTo outPtr .full (completed51Bytes (affNielsOutC isSub A B Txy2d pt.Z))) Txy2d))
      Entails.rfl)
  sep_perm

private theorem affNiels_conseq {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {cc : CallConv Arm64Loc} {target : EdPoint} {outPtr selfPtr otherPtr : BitVec 64}
    {dqSelf dqOther : Dfrac} {pt : Ed51Point} {n : AffineNiels51} {P Q : EdPoint}
    (hArgs : ∀ rb, readCallConvArgs cc rb = [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1])
    (hOk : AbiCallOk onExit entry ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cc 528
        (affNielsV4Spec target outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)) .sysv) :
    AbiCallOk onExit entry ctx
      { stackNeed := 528
        pre := fun rb =>
          ⌜rb.x8 = outPtr ∧ rb.x0 = selfPtr ∧ rb.x1 = otherPtr ∧
            Ed51Valid pt P ∧ AffineNiels51Valid n Q ∧
            outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
          ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
          ptsTo otherPtr dqOther (affineNiels51Bytes n)
        post := fun _ _ => affNielsPost target outPtr selfPtr otherPtr dqSelf dqOther pt n } := by
  refine AbiCallOk.conseq
    (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cc 528
      (affNielsV4Spec target outPtr selfPtr otherPtr dqSelf dqOther pt n P Q))
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl) hOk
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, affNielsV4Spec]
  rw [hArgs rb]
  apply pure_sepConj_elim_left
  rintro ⟨h8, h0, h1, hpt, hn, hb1, hb2, hb3⟩
  refine AtomSep.pure_sepConj_intro_left ⟨?_, hpt, hn, hb1, hb2, hb3⟩ Entails.rfl
  rw [h8, h0, h1]

set_option maxHeartbeats 400000 in
private theorem addAff_block12 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (A B : Fe51)
    (hT_w : Fe51Wide pt.T) (hxy_w : Fe51Wide n.xy2d)
    (hab208 : (ab 0).toNat + 208 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 160 ≤ 2 ^ 64) (hother_bnd : otherPtr.toNat + 120 ≤ 2 ^ 64) :
    (ptsTo (ab 0 + 80#64) .full (fe51Bytes A) ∗ ptsTo (ab 0 + 120#64) .full (fe51Bytes B) ∗
     ptsToUninit (ab 0 + 160#64) 40 ∗ ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes pt.Z) ∗
     ptsTo (selfPtr + 120#64) dqSelf (fe51Bytes pt.T) ∗
     ptsTo (otherPtr + 80#64) dqOther (fe51Bytes n.xy2d) ∗ ptsToUninit outPtr 160) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased addAffProg (affNielsExt pl addAffAtom c25519EdAddAffNiels_ccTable) {} (fun o _ => onExit o))
        .erased (affNielsExt pl addAffAtom c25519EdAddAffNiels_ccTable) {} c25519EdAddAffNiels_l2 ab
        (fun _ => affNielsBlk1Post false (ab 0) outPtr selfPtr otherPtr dqSelf dqOther pt n A B)
        tailPost (fun o _ => onExit o)
        1 (affNielsBlk1Args (ab 0) outPtr selfPtr otherPtr) := by
  dsimp only [affNielsBlk1Args]
  prog_enter
  refine wpProgOps_call_fe51Mul (dst := ab 0 + 160#64) (pA := selfPtr + 120#64) (pB := otherPtr + 80#64)
    rfl rfl hT_w hxy_w (ptr_off_bnd hab208 (off := 160) (sz := 40) (by omega))
    (ptr_off_bnd hself_bnd (off := 120) (sz := 40) (by omega))
    (ptr_off_bnd hother_bnd (off := 80) (sz := 40) (by omega))
    (by sep_frame; exact Entails.rfl) fun Txy2d hT_t hT_fp => ?_
  -- Stage 1: load `pt.Z` (5 limbs at positions 0..4), then frame out `pt.Z`, `pt.T`, `n.xy2d`.
  refine Entails.trans (by sep_frame; exact Entails.rfl :
      _ ⊢ ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes pt.Z) ∗ _) ?_
  conv => lhs; rw [fe51Bytes_eq_u64x5 (selfPtr + 80#64) dqSelf pt.Z]
  conv => lhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, ptsToU64]
  prog_steps 10
  refine wpOps_frame_block
    (SubPre := ptsTo (ab 0 + 80#64) .full (fe51Bytes A) ∗
      ptsTo (ab 0 + 120#64) .full (fe51Bytes B) ∗
      ptsTo (ab 0 + 160#64) .full (fe51Bytes Txy2d) ∗ ptsToUninit outPtr 160)
    (SubPost := fun _ => ptsTo (ab 0 + 80#64) .full (fe51Bytes A) ∗
      ptsTo (ab 0 + 120#64) .full (fe51Bytes B) ∗
      ptsTo (ab 0 + 160#64) .full (fe51Bytes Txy2d) ∗
      ptsTo outPtr .full (completed51Bytes (affNielsOutC false A B Txy2d pt.Z)))
    (by sep_frame; exact Entails.rfl) ?_ (fun _ => ?_)
  · -- Stage 2: load `A`, `B` (10 limbs at positions 0..9 of 12), then frame out `A`, `B`.
    conv => lhs; rw [fe51Bytes_eq_u64x5 (ab 0 + 80#64) .full A,
      fe51Bytes_eq_u64x5 (ab 0 + 120#64) .full B]
    conv => lhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, ptsToU64]
    prog_steps 20
    refine wpOps_frame_block
      (SubPre := ptsTo (ab 0 + 160#64) .full (fe51Bytes Txy2d) ∗ ptsToUninit outPtr 160)
      (SubPost := fun _ => ptsTo (ab 0 + 160#64) .full (fe51Bytes Txy2d) ∗
        ptsTo outPtr .full (completed51Bytes (affNielsOutC false A B Txy2d pt.Z)))
      (by sep_frame; exact Entails.rfl) ?_ (fun _ => ?_)
    · -- Stage 3: load `Txy2d.l0..l1` (6 atoms), split `outPtr` at front, finish Block 1 + 2.
      conv => lhs; rw [fe51Bytes_eq_u64x5 (ab 0 + 160#64) .full Txy2d]
      conv => lhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, ptsToU64]
      prog_steps 4
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit outPtr 160 ∗ _) ?_
      prog_alloca_split outPtr into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
      conv => lhs; simp only [sepConj_assoc]
      prog_steps
      conv => rhs; rw [fe51Bytes_eq_u64x5 (ab 0 + 160#64) .full Txy2d,
        ptsTo_completed51_eq outPtr .full (affNielsOutC false A B Txy2d pt.Z),
        fe51Bytes_eq_u64x5 outPtr, fe51Bytes_eq_u64x5 (outPtr + 40#64),
        fe51Bytes_eq_u64x5 (outPtr + 80#64), fe51Bytes_eq_u64x5 (outPtr + 120#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, Val.encodeLE, Val.as64, ptsToU64]
      dsimp only [affNielsOutC, fe51Add, fe51Sub, fe51Double, Field51Base.fe51WeakReduce]
      simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_shl1_eq_add,
        bv64_sub_add_eq, bv64_zext32_trunc32_shr51, BitVec.add_assoc]
      sep_perm
    · conv => rhs; rw [fe51Bytes_eq_u64x5 (ab 0 + 80#64) .full A,
        fe51Bytes_eq_u64x5 (ab 0 + 120#64) .full B]
      conv => rhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64]
      sep_perm
  · exact affNiels_blk1_pack_post hT_t hT_fp (by
      conv => rhs; rw [fe51Bytes_eq_u64x5 (selfPtr + 80#64) dqSelf pt.Z]
      conv => rhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64]
      sep_perm)

set_option maxHeartbeats 400000 in
private theorem subAff_block12 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (A B : Fe51)
    (hT_w : Fe51Wide pt.T) (hxy_w : Fe51Wide n.xy2d)
    (hab208 : (ab 0).toNat + 208 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 160 ≤ 2 ^ 64) (hother_bnd : otherPtr.toNat + 120 ≤ 2 ^ 64) :
    (ptsTo (ab 0 + 80#64) .full (fe51Bytes A) ∗ ptsTo (ab 0 + 120#64) .full (fe51Bytes B) ∗
     ptsToUninit (ab 0 + 160#64) 40 ∗ ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes pt.Z) ∗
     ptsTo (selfPtr + 120#64) dqSelf (fe51Bytes pt.T) ∗
     ptsTo (otherPtr + 80#64) dqOther (fe51Bytes n.xy2d) ∗ ptsToUninit outPtr 160) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased subAffProg (affNielsExt pl subAffAtom c25519EdSubAffNiels_ccTable) {} (fun o _ => onExit o))
        .erased (affNielsExt pl subAffAtom c25519EdSubAffNiels_ccTable) {} c25519EdSubAffNiels_l2 ab
        (fun _ => affNielsBlk1Post true (ab 0) outPtr selfPtr otherPtr dqSelf dqOther pt n A B)
        tailPost (fun o _ => onExit o)
        1 (affNielsBlk1Args (ab 0) outPtr selfPtr otherPtr) := by
  dsimp only [affNielsBlk1Args]
  prog_enter
  refine wpProgOps_call_fe51Mul (dst := ab 0 + 160#64) (pA := selfPtr + 120#64) (pB := otherPtr + 80#64)
    rfl rfl hT_w hxy_w (ptr_off_bnd hab208 (off := 160) (sz := 40) (by omega))
    (ptr_off_bnd hself_bnd (off := 120) (sz := 40) (by omega))
    (ptr_off_bnd hother_bnd (off := 80) (sz := 40) (by omega))
    (by sep_frame; exact Entails.rfl) fun Txy2d hT_t hT_fp => ?_
  -- Stage 1: load `pt.Z` (5 limbs at positions 0..4), then frame out `pt.Z`, `pt.T`, `n.xy2d`.
  refine Entails.trans (by sep_frame; exact Entails.rfl :
      _ ⊢ ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes pt.Z) ∗ _) ?_
  conv => lhs; rw [fe51Bytes_eq_u64x5 (selfPtr + 80#64) dqSelf pt.Z]
  conv => lhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, ptsToU64]
  prog_steps 10
  refine wpOps_frame_block
    (SubPre := ptsTo (ab 0 + 80#64) .full (fe51Bytes A) ∗
      ptsTo (ab 0 + 120#64) .full (fe51Bytes B) ∗
      ptsTo (ab 0 + 160#64) .full (fe51Bytes Txy2d) ∗ ptsToUninit outPtr 160)
    (SubPost := fun _ => ptsTo (ab 0 + 80#64) .full (fe51Bytes A) ∗
      ptsTo (ab 0 + 120#64) .full (fe51Bytes B) ∗
      ptsTo (ab 0 + 160#64) .full (fe51Bytes Txy2d) ∗
      ptsTo outPtr .full (completed51Bytes (affNielsOutC true A B Txy2d pt.Z)))
    (by sep_frame; exact Entails.rfl) ?_ (fun _ => ?_)
  · -- Stage 2: load `A`, `B` (10 limbs at positions 0..9 of 12), then frame out `A`, `B`.
    conv => lhs; rw [fe51Bytes_eq_u64x5 (ab 0 + 80#64) .full A,
      fe51Bytes_eq_u64x5 (ab 0 + 120#64) .full B]
    conv => lhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, ptsToU64]
    prog_steps 20
    refine wpOps_frame_block
      (SubPre := ptsTo (ab 0 + 160#64) .full (fe51Bytes Txy2d) ∗ ptsToUninit outPtr 160)
      (SubPost := fun _ => ptsTo (ab 0 + 160#64) .full (fe51Bytes Txy2d) ∗
        ptsTo outPtr .full (completed51Bytes (affNielsOutC true A B Txy2d pt.Z)))
      (by sep_frame; exact Entails.rfl) ?_ (fun _ => ?_)
    · -- Stage 3: load `Txy2d.l0, l1, l4` (6 atoms), split `outPtr` at front, finish Block 1 + 2.
      conv => lhs; rw [fe51Bytes_eq_u64x5 (ab 0 + 160#64) .full Txy2d]
      conv => lhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, ptsToU64]
      prog_steps 6
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit outPtr 160 ∗ _) ?_
      prog_alloca_split outPtr into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
      conv => lhs; simp only [sepConj_assoc]
      prog_steps
      conv => rhs; rw [fe51Bytes_eq_u64x5 (ab 0 + 160#64) .full Txy2d,
        ptsTo_completed51_eq outPtr .full (affNielsOutC true A B Txy2d pt.Z),
        fe51Bytes_eq_u64x5 outPtr, fe51Bytes_eq_u64x5 (outPtr + 40#64),
        fe51Bytes_eq_u64x5 (outPtr + 80#64), fe51Bytes_eq_u64x5 (outPtr + 120#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, Val.encodeLE, Val.as64, ptsToU64]
      dsimp only [affNielsOutC, fe51Add, fe51Sub, fe51Double, Field51Base.fe51WeakReduce]
      simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_shl1_eq_add,
        bv64_sub_add_eq, bv64_zext32_trunc32_shr51, BitVec.add_assoc]
      sep_perm
    · conv => rhs; rw [fe51Bytes_eq_u64x5 (ab 0 + 80#64) .full A,
        fe51Bytes_eq_u64x5 (ab 0 + 120#64) .full B]
      conv => rhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64]
      sep_perm
  · exact affNiels_blk1_pack_post hT_t hT_fp (by
      conv => rhs; rw [fe51Bytes_eq_u64x5 (selfPtr + 80#64) dqSelf pt.Z]
      conv => rhs; simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64]
      sep_perm)

theorem ed_add_affine_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edAffineNielsCallOffsets,
      pl.veneerAt
        rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom.id)
      (CodeAtomLoaded
        rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
        pl ∗ ctxMul)
      (edAddAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hLinked : Arm64ProgLinked onExit (CodeAtomLoaded addAffAtom pl ∗ ctxMul)
      addAffProg (affNielsExt pl addAffAtom c25519EdAddAffNiels_ccTable) (fun s => if s == 0 then 224 else 528) .sysv :=
    affNiels_linked onExit pl addAffAtom c25519EdAddAffNiels_ccTable c25519EdAddAffNiels_cc
      c25519EdAddAffNiels_hints c25519EdAddAffNiels_l2 rfl rfl
      (fun d hd => by simpa [c25519EdAddAffNiels_hints, fe51MulSym] using hd)
      (fun envCtx hC => c25519EdAddAffNiels_lowerSoundWith onExit pl (CodeAtomLoaded addAffAtom pl ∗ ctxMul)
        envCtx 224 (fun _ => 224) (sepConj_elim_left _ _)
        (atomVeneersLoaded_of_offsets edAffineNielsCallOffsets (by decide) hven _) (by decide) hC)
      hMul
  have hOk : AbiCallOk onExit ((affNielsExt pl addAffAtom c25519EdAddAffNiels_ccTable).symAddr 1)
      (CodeAtomLoaded addAffAtom pl ∗ ctxMul)
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec c25519EdAddAffNiels_cc 528
        (affNielsV4Spec (edAdd P Q) outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)) .sysv := by
    refine abiCallOk_of_wpProgCall (tp := 0#64) (sym := 1) (ccId := 0) (cc := c25519EdAddAffNiels_cc)
      (sig := (callConvToCallSig? c25519EdAddAffNiels_cc 528 .sysv).get (by rfl)) hLinked rfl rfl ?_
    intro args
    dsimp only [affNielsV4Spec]
    apply pure_sepConj_elim_left
    rintro ⟨rfl, hpt, hn, hout_bnd, hself_bnd, hother_bnd⟩
    prog_inline
    intro ab _
    conv => lhs; change _ ∗ ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 208, align := 16 }] ab
    conv => lhs; rw [affNiels_alloca_eq ab]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 208 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hab208 => ?_
    prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40, 40, 40, 8]
    conv => lhs; rw [ed51_split_xy_zt selfPtr dqSelf pt, ptsTo_affineNiels51Bytes_eq otherPtr dqOther n]
    conv => lhs; dsimp only [ed51XYPtsTo]
    prog_enter
    prog_steps
    refine Entails.trans (by
      rw [fe51Bytes_eq_u64x5 (ab 0) .full (fe51Add pt.X pt.Y),
        fe51Bytes_eq_u64x5 (ab 0 + 40#64) .full (fe51Sub pt.Y pt.X)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, Val.encodeLE, Val.as64, ptsToU64]
      dsimp only [fe51Add, fe51Sub, Field51Base.fe51WeakReduce]
      simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
      sep_frame; exact Entails.rfl :
        _ ⊢ (ptsTo (ab 0) .full (fe51Bytes (fe51Add pt.X pt.Y)) ∗
             ptsTo (ab 0 + 40#64) .full (fe51Bytes (fe51Sub pt.Y pt.X))) ∗ _) ?_
    refine wpProgOps_call_fe51Mul (dst := ab 0 + 80#64) (pA := ab 0) (pB := otherPtr)
      rfl (by simp [ProofLib.V4.envGetList])
      (fe51Add_wide_of_tight hpt.1.1 hpt.1.2.1).1 hn.1.1.toWide
      (ptr_off_bnd hab208 (off := 80) (sz := 40) (by omega))
      (by simpa using ptr_off_bnd hab208 (off := 0) (sz := 40) (by omega))
      (by simpa using ptr_off_bnd hother_bnd (off := 0) (sz := 40) (by omega))
      (by sep_frame; exact Entails.rfl) fun A hA_t hA_fp => ?_
    prog_steps
    refine wpProgOps_call_fe51Mul (dst := ab 0 + 120#64) (pA := ab 0 + 40#64) (pB := otherPtr + 40#64)
      rfl (by simp [ProofLib.V4.envGetList])
      (fe51Sub_props hpt.1.2.1.toWide hpt.1.1.toWide).1.toWide hn.1.2.1.toWide
      (ptr_off_bnd hab208 (off := 120) (sz := 40) (by omega))
      (ptr_off_bnd hab208 (off := 40) (sz := 40) (by omega))
      (ptr_off_bnd hother_bnd (off := 40) (sz := 40) (by omega))
      (by sep_frame; exact Entails.rfl) fun B hB_t hB_fp => ?_
    prog_steps 2
    refine wpBlockTerm_apply_framed
      (SubPre := ptsTo (ab 0 + 80#64) .full (fe51Bytes A) ∗ ptsTo (ab 0 + 120#64) .full (fe51Bytes B) ∗
        ptsToUninit (ab 0 + 160#64) 40 ∗ ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes pt.Z) ∗
        ptsTo (selfPtr + 120#64) dqSelf (fe51Bytes pt.T) ∗
        ptsTo (otherPtr + 80#64) dqOther (fe51Bytes n.xy2d) ∗ ptsToUninit outPtr 160)
      (by sep_frame; exact Entails.rfl)
      (addAff_block12 onExit pl ab (fun _ => ⌜False⌝) outPtr selfPtr otherPtr dqSelf dqOther pt n A B
        hpt.1.2.2.2.toWide hn.1.2.2.toWide hab208 hself_bnd hother_bnd)
      (fun _ => affNiels_close_post hab208 (fun Txy2d hT_t hT_fp => by
        dsimp only [affNielsOutC]; rw [fe51Add_comm Txy2d (fe51Double pt.Z)]
        exact edAddAffineNiels_completed_valid hpt hn hA_t hB_t hT_t hA_fp hB_fp hT_fp)
        (by dsimp only [ed51XYPtsTo]; sep_perm))
  exact affNiels_conseq (fun _ => rfl) hOk

theorem ed_sub_affine_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edAffineNielsCallOffsets,
      pl.veneerAt
        rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom.id)
      (CodeAtomLoaded
        rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom
        pl ∗ ctxMul)
      (edSubAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hLinked : Arm64ProgLinked onExit (CodeAtomLoaded subAffAtom pl ∗ ctxMul)
      subAffProg (affNielsExt pl subAffAtom c25519EdSubAffNiels_ccTable) (fun s => if s == 0 then 224 else 528) .sysv :=
    affNiels_linked onExit pl subAffAtom c25519EdSubAffNiels_ccTable c25519EdSubAffNiels_cc
      c25519EdSubAffNiels_hints c25519EdSubAffNiels_l2 rfl rfl
      (fun d hd => by simpa [c25519EdSubAffNiels_hints, fe51MulSym] using hd)
      (fun envCtx hC => c25519EdSubAffNiels_lowerSoundWith onExit pl (CodeAtomLoaded subAffAtom pl ∗ ctxMul)
        envCtx 224 (fun _ => 224) (sepConj_elim_left _ _)
        (atomVeneersLoaded_of_offsets edAffineNielsCallOffsets (by decide) hven _) (by decide) hC)
      hMul
  have hOk : AbiCallOk onExit ((affNielsExt pl subAffAtom c25519EdSubAffNiels_ccTable).symAddr 1)
      (CodeAtomLoaded subAffAtom pl ∗ ctxMul)
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec c25519EdSubAffNiels_cc 528
        (affNielsV4Spec (edSub P Q) outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)) .sysv := by
    refine abiCallOk_of_wpProgCall (tp := 0#64) (sym := 1) (ccId := 0) (cc := c25519EdSubAffNiels_cc)
      (sig := (callConvToCallSig? c25519EdSubAffNiels_cc 528 .sysv).get (by rfl)) hLinked rfl rfl ?_
    intro args
    dsimp only [affNielsV4Spec]
    apply pure_sepConj_elim_left
    rintro ⟨rfl, hpt, hn, hout_bnd, hself_bnd, hother_bnd⟩
    prog_inline
    intro ab _
    conv => lhs; change _ ∗ ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 208, align := 16 }] ab
    conv => lhs; rw [affNiels_alloca_eq ab]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 208 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hab208 => ?_
    prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40, 40, 40, 8]
    conv => lhs; rw [ed51_split_xy_zt selfPtr dqSelf pt, ptsTo_affineNiels51Bytes_eq otherPtr dqOther n]
    conv => lhs; dsimp only [ed51XYPtsTo]
    prog_enter
    prog_steps
    refine Entails.trans (by
      rw [fe51Bytes_eq_u64x5 (ab 0) .full (fe51Add pt.X pt.Y),
        fe51Bytes_eq_u64x5 (ab 0 + 40#64) .full (fe51Sub pt.Y pt.X)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, Val.encodeLE, Val.as64, ptsToU64]
      dsimp only [fe51Add, fe51Sub, Field51Base.fe51WeakReduce]
      simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
      sep_frame; exact Entails.rfl :
        _ ⊢ (ptsTo (ab 0) .full (fe51Bytes (fe51Add pt.X pt.Y)) ∗
             ptsTo (ab 0 + 40#64) .full (fe51Bytes (fe51Sub pt.Y pt.X))) ∗ _) ?_
    refine wpProgOps_call_fe51Mul (dst := ab 0 + 80#64) (pA := ab 0) (pB := otherPtr + 40#64)
      rfl rfl (fe51Add_wide_of_tight hpt.1.1 hpt.1.2.1).1 hn.1.2.1.toWide
      (ptr_off_bnd hab208 (off := 80) (sz := 40) (by omega))
      (by simpa using ptr_off_bnd hab208 (off := 0) (sz := 40) (by omega))
      (ptr_off_bnd hother_bnd (off := 40) (sz := 40) (by omega))
      (by sep_frame; exact Entails.rfl) fun PM hPM_t hPM_fp => ?_
    prog_steps
    refine wpProgOps_call_fe51Mul (dst := ab 0 + 120#64) (pA := ab 0 + 40#64) (pB := otherPtr)
      rfl (by simp [ProofLib.V4.envGetList])
      (fe51Sub_props hpt.1.2.1.toWide hpt.1.1.toWide).1.toWide hn.1.1.toWide
      (ptr_off_bnd hab208 (off := 120) (sz := 40) (by omega))
      (ptr_off_bnd hab208 (off := 40) (sz := 40) (by omega))
      (by simpa using ptr_off_bnd hother_bnd (off := 0) (sz := 40) (by omega))
      (by sep_frame; exact Entails.rfl) fun MP hMP_t hMP_fp => ?_
    prog_steps 2
    refine wpBlockTerm_apply_framed
      (SubPre := ptsTo (ab 0 + 80#64) .full (fe51Bytes PM) ∗ ptsTo (ab 0 + 120#64) .full (fe51Bytes MP) ∗
        ptsToUninit (ab 0 + 160#64) 40 ∗ ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes pt.Z) ∗
        ptsTo (selfPtr + 120#64) dqSelf (fe51Bytes pt.T) ∗
        ptsTo (otherPtr + 80#64) dqOther (fe51Bytes n.xy2d) ∗ ptsToUninit outPtr 160)
      (by sep_frame; exact Entails.rfl)
      (subAff_block12 onExit pl ab (fun _ => ⌜False⌝) outPtr selfPtr otherPtr dqSelf dqOther pt n PM MP
        hpt.1.2.2.2.toWide hn.1.2.2.toWide hab208 hself_bnd hother_bnd)
      (fun _ => affNiels_close_post hab208 (fun Txy2d hT_t hT_fp => by
        dsimp only [affNielsOutC]; rw [fe51Add_comm Txy2d (fe51Double pt.Z)]
        exact edSubAffineNiels_completed_valid hpt hn hPM_t hMP_t hT_t hPM_fp hMP_fp hT_fp)
        (by dsimp only [ed51XYPtsTo]; sep_perm))
  exact affNiels_conseq (fun _ => rfl) hOk

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels
