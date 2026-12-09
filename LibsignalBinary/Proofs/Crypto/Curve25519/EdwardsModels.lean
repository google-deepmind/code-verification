/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd -- proof-setup: allow-public-import
import GeneratedLean.VDec.ProjPointDoubleDecomp
import GeneratedLean.VDec.EdwardsAddAffineNielsDecomp
import GeneratedLean.VDec.EdwardsSubAffineNielsDecomp
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs

/-!
# Verification of Twisted Edwards `curve_models` (`EdwardsModels`)

Proves `proj_double_atom_ok`, `ed_add_affine_niels_atom_ok`, and `ed_sub_affine_niels_atom_ok`
via ProofLib V2 verified decompilation (`ProjPointDoubleDecomp`, `EdwardsAddAffineNielsDecomp`,
`EdwardsSubAffineNielsDecomp`), and exports the full `curve_models` surface in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_elim_left sepConj_elim_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt abiCallOk_of_fnSpecAt_conseq)
open VerifiedLibraries.Common (EdPoint edAdd edSub)
open LibsignalBinary.Generated.Crypto (
  rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
  rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
  rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51Add
  fe51Add_wide_of_tight fe51Sub fe51Sub_props fe51MulSym fe51Pow2kSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid AffineNiels51 affineNiels51Bytes AffineNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51Pow2kSpec projDoubleSpec edAddAffineNielsSpec edSubAffineNielsSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51Double projDouble_completed_valid edAddAffineNiels_completed_valid
  edSubAffineNiels_completed_valid ptsTo_proj51Bytes_eq ptsTo_affineNiels51Bytes_eq
  ptsTo_fe51Bytes_u128_eq bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  edAffineNielsCallOffsets fe51Add_comm lit_bias16_0
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  sret1_readArgs sret2_readArgs atomVeneersLoaded_of_offsets wpOps_call_fe51Mul wpOps_call_fe51Pow2k
  evalSimdThreeSame_add2d lit_bias16_k lit_mask51 zext64_19 zext64_trunc32_19 bv64_shl1_eq_add
  ptsTo_completed51_u64x20 completed51Uninit160_split16
  fe51Bytes_eq_u64x5 fe51_reclaim fe51_split_off fe51_join_off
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

/-! ## 1. Shared V2 Framing & Bitvector Helpers -/

private theorem bv64_bias0_add_dbl (x : BitVec 64) : bias16_0 + (x + x) = x + x + bias16_0 := by bv_omega
private theorem bv64_add_add_biask (x : BitVec 64) : x + (x + bias16_k) = x + x + bias16_k := by bv_omega

private theorem ab_slot_bnd {n : Nat} {base : BitVec 64} (hab : base.toNat + n ≤ Arm64.USER_VA_LIMIT)
    {off : Nat} (hle : off + 40 ≤ n := by decide) :
    (base + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 := by
  have hU : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ptr_off_bnd {n : Nat} {ptr : BitVec 64} (hb : ptr.toNat + n ≤ 2 ^ 64)
    {off : Nat} (hle : off + 40 ≤ n := by decide) :
    (ptr + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 := by
  have hlt : ptr.toNat < 2 ^ 64 := ptr.isLt
  have h1 : (ptr + BitVec.ofNat 64 off).toNat = ptr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem fe51_u128_split (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) ⊢
      ptsTo p dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + 16#64) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4) := by
  refine Entails.of_eq ?_; rw [ptsTo_fe51Bytes_u128_eq]; rfl

private theorem fe51_u128_join (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + 16#64) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4) ⊢
    ptsTo p dq (fe51Bytes fe) := by
  refine Entails.of_eq ?_; rw [ptsTo_fe51Bytes_u128_eq]; rfl

private theorem fe51_u128_split_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) := by
  refine Entails.of_eq ?_
  rw [ptsTo_fe51Bytes_u128_eq]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private theorem fe51_u128_join_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) ⊢
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) := by
  refine Entails.of_eq ?_
  rw [ptsTo_fe51Bytes_u128_eq]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private theorem ed51_split_xyz_t (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (Arm64.leBytes64 pt.X.l0) ∗ ptsTo (p + 8#64) dq (Arm64.leBytes64 pt.X.l1) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes64 pt.X.l2) ∗ ptsTo (p + 24#64) dq (Arm64.leBytes64 pt.X.l3) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 pt.X.l4) ∗
       ptsTo (p + 40#64) dq (Arm64.leBytes64 pt.Y.l0) ∗ ptsTo (p + 48#64) dq (Arm64.leBytes64 pt.Y.l1) ∗
       ptsTo (p + 56#64) dq (Arm64.leBytes64 pt.Y.l2) ∗ ptsTo (p + 64#64) dq (Arm64.leBytes64 pt.Y.l3) ∗
       ptsTo (p + 72#64) dq (Arm64.leBytes64 pt.Y.l4) ∗
       ptsTo (p + 80#64) dq (Arm64.leBytes64 pt.Z.l0) ∗ ptsTo (p + 88#64) dq (Arm64.leBytes64 pt.Z.l1) ∗
       ptsTo (p + 96#64) dq (Arm64.leBytes64 pt.Z.l2) ∗ ptsTo (p + 104#64) dq (Arm64.leBytes64 pt.Z.l3) ∗
       ptsTo (p + 112#64) dq (Arm64.leBytes64 pt.Z.l4) ∗
       ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51Bytes_eq]; dsimp only [ed51PtsTo]
  rw [fe51Bytes_eq_u64x5 p, fe51Bytes_eq_u64x5 (p + 40#64), fe51Bytes_eq_u64x5 (p + 80#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem projDouble_alloca_split (b : BitVec 64) :
    ptsToUninit b 216 ⊢
      ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 40 ∗
      ptsToUninit (b + 120#64) 32 ∗ ptsToUninit (b + 152#64) 8 ∗ ptsToUninit (b + 160#64) 8 ∗
      ptsToUninit (b + 168#64) 40 ∗ ptsToUninit (b + 208#64) 8 := by
  refine Entails.of_eq ?_
  rw [show (216 : Nat) = 40 + (40 + (40 + (32 + (8 + (8 + (40 + 8)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem projDouble_alloca_rejoin (b : BitVec 64) :
    ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 40 ∗
      ptsToUninit (b + 120#64) 40 ∗ ptsToUninit (b + 160#64) 8 ∗
      ptsToUninit (b + 168#64) 40 ∗ ptsToUninit (b + 208#64) 8 ⊢
    ptsToUninit b 216 := by
  refine Entails.of_eq ?_
  rw [show (216 : Nat) = 40 + (40 + (40 + (40 + (8 + (40 + 8))))) from rfl]
  iterate 6 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem affNiels_alloca_split (b : BitVec 64) :
    ptsToUninit b 208 ⊢
      ptsToUninit b 16 ∗ ptsToUninit (b + 16#64) 16 ∗ ptsToUninit (b + 32#64) 8 ∗
      ptsToUninit (b + 40#64) 16 ∗ ptsToUninit (b + 56#64) 16 ∗ ptsToUninit (b + 72#64) 8 ∗
      ptsToUninit (b + 80#64) 40 ∗ ptsToUninit (b + 120#64) 40 ∗
      ptsToUninit (b + 160#64) 40 ∗ ptsToUninit (b + 200#64) 8 := by
  refine Entails.of_eq ?_
  rw [show (208 : Nat) = 16 + (16 + (8 + (16 + (16 + (8 + (40 + (40 + (40 + 8)))))))) from rfl]
  iterate 9 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem affNiels_alloca_rejoin (b : BitVec 64) :
    ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 40 ∗
      ptsToUninit (b + 120#64) 40 ∗ ptsToUninit (b + 160#64) 40 ∗ ptsToUninit (b + 200#64) 8 ⊢
    ptsToUninit b 208 := by
  refine Entails.of_eq ?_
  rw [show (208 : Nat) = 40 + (40 + (40 + (40 + (40 + 8)))) from rfl]
  iterate 5 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

/-! ## 2. `ProjectivePoint::double` (`proj_double_atom_ok`) -/

private def projDoubleCallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (pt : Proj51Point) (P : EdPoint) : CallSpec :=
  CallSpec.sret1 (stackNeed := 416)
    (pre := fun sret x0 =>
      ⌜sret = outPtr ∧ x0 = inPtr ∧ Proj51Valid pt P ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ inPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo inPtr dqIn (proj51Bytes pt))
    (post := fun _ _ =>
      (AtomSep.sepExists fun out : Completed51Point =>
        ⌜Completed51Valid out (edAdd P P)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
      ptsTo inPtr dqIn (proj51Bytes pt))

private theorem projDouble_relocs_mem :
    ∀ r ∈ projDoubleAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ projDoubleCallOffsets := by
  decide

private theorem projDouble_chkShape :
    VDec.V2.checkFnCallSpecShape
      GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleMachCFG
      GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleHints
      GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleIR
      (CallSig.sret 1 416 .sysv).argLocs (CallSig.sret 1 416 .sysv).retLocs = true := by
  decide

private theorem projDouble_chkCall_pow2k (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleMachCFG
      GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleHints 96 .sysv).checkCall
      (some 0) 3 0 (CallSig.sret 2 96 .sysv) false
      ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleMachCFG
        GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleHints 96 .sysv).symSimdSig 0).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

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
  have hPowCtx : ∀ dst src dq fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) (CodeAtomLoaded projDoubleAtom pl ∗ ctxPow2k)
        (fe51Pow2kSpec dst src dq fe k) :=
    fun dst src dq fe k => AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hPow2k dst src dq fe k)
  have hvenL : (CodeAtomLoaded projDoubleAtom pl ∗ ctxPow2k) ⊢ AtomSep.ABI.V2.AtomVeneersLoaded projDoubleAtom pl :=
    atomVeneersLoaded_of_offsets projDoubleCallOffsets projDouble_relocs_mem hven
  have hv2 : (CodeAtomLoaded projDoubleAtom pl ∗ ctxPow2k) ⊢
      FnSpecAt onExit (pl.atomAddr projDoubleAtom.id) (projDoubleCallSpec outPtr inPtr dqIn pt P) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      projDoubleAtom
      GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleMachCFG
      GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleHints
      GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleIR
      (projDoubleCallSpec outPtr inPtr dqIn pt P)
      96 (sepConj_elim_left _ _) hvenL
      GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDouble_decompiled
      ?_
      (hstack := by dsimp only [projDoubleCallSpec, CallSpec.sret1, CallSig.sret,
        GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleHints])
      (hnonnull := by decide)
      (hchkShape := projDouble_chkShape)
    dsimp only [projDoubleCallSpec]
    v2_start as [#hctx [[%hp [hout hin]] halloca]]
    rcases hp with ⟨rfl, rfl, hpt, _hout_bnd, hin_bnd⟩
    have hab216 : (allocaBase 0).toNat + 216 ≤ Arm64.USER_VA_LIMIT := (hab 0 216 rfl).2
    have hchkP := projDouble_chkCall_pow2k pl
    have haddrP : (VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleMachCFG
        GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDoubleHints 96 .sysv).symAddr 0 =
        pl.symAddr fe51Pow2kSym := rfl
    iDestruct (projDouble_alloca_split (allocaBase 0)) with [halloca] as
      [ha0 [ha40 [ha80 [ha120 [ha152 [ha160 [ha168 ha208]]]]]]]
    iDestruct (Entails.of_eq (ptsTo_proj51Bytes_eq a1 dqIn pt)) with [hin] as [hX [hY hZ]]
    v2_enter_blk GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDouble_ir_0
    v2_steps_flat
    -- Call 1: XX = pt.X^2
    iApply (wpOps_call_fe51Pow2k dqIn 1 haddrP hchkP hPowCtx hpt.1.1.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨rfl, by simpa using ab_slot_bnd hab216 (off := 0),
      by simpa using ptr_off_bnd hin_bnd (off := 0)⟩
    iSplitL []; · iExact hctx
    iFrame [ha0 hX]
    iIntros XX %hXX_p hXX hX
    v2_steps_flat
    -- Call 2: YY = pt.Y^2
    iApply (wpOps_call_fe51Pow2k dqIn 1 haddrP hchkP hPowCtx hpt.1.2.1.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨rfl, ab_slot_bnd hab216 (off := 40), ptr_off_bnd hin_bnd (off := 40)⟩
    iSplitL []; · iExact hctx
    iFrame [ha40 hY]
    iIntros YY %hYY_p hYY hY
    v2_steps_flat
    -- Call 3: ZZ = pt.Z^2
    iApply (wpOps_call_fe51Pow2k dqIn 1 haddrP hchkP hPowCtx hpt.1.2.2.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨rfl, ab_slot_bnd hab216 (off := 80), ptr_off_bnd hin_bnd (off := 80)⟩
    iSplitL []; · iExact hctx
    iFrame [ha80 hZ]
    iIntros ZZ %hZZ_p hZZ hZ
    -- Split ZZ into u64×5, pt.X and pt.Y into u128×2 + u64 for SIMD add `pt.Y + pt.X`
    iDestruct (fe51_split_off (allocaBase 0) 80 ZZ) with [hZZ] as [hzz0 [hzz1 [hzz2 [hzz3 hzz4]]]]
    iDestruct (fe51_u128_split a1 dqIn pt.X) with [hX] as [hxq0 [hxq1 hx4]]
    iDestruct (fe51_u128_split_off a1 40 dqIn pt.Y) with [hY] as [hyq0 [hyq1 hy4]]
    v2_steps_flat
    -- Rejoin `fe51Add pt.Y pt.X` at `allocaBase 0 + 120`, `ZZ`, and `pt` early
    simp only [evalSimdThreeSame_add2d]
    have h120_ent :
        ptsTo (allocaBase 0 + 120#64) .full (Arm64.leBytes128 ((pt.Y.l1 + pt.X.l1) ++ (pt.Y.l0 + pt.X.l0))) ∗
        ptsTo (allocaBase 0 + 136#64) .full (Arm64.leBytes128 ((pt.Y.l3 + pt.X.l3) ++ (pt.Y.l2 + pt.X.l2))) ∗
        ptsTo (allocaBase 0 + 152#64) .full (Arm64.leBytes64 (pt.Y.l4 + pt.X.l4)) ⊢
        ptsTo (allocaBase 0 + 120#64) .full (fe51Bytes (fe51Add pt.Y pt.X)) :=
      fe51_u128_join_off (allocaBase 0) 120 .full (fe51Add pt.Y pt.X)
    iDestruct (h120_ent) with [ha120_0 ha120_1 ha152] as hYpX
    iDestruct (fe51_join_off (allocaBase 0) 80 ZZ) with [hzz0 hzz1 hzz2 hzz3 hzz4] as hZZ
    iDestruct (fe51_u128_join a1 dqIn pt.X) with [hxq0 hxq1 hx4] as hX
    iDestruct (fe51_u128_join_off a1 40 dqIn pt.Y) with [hyq0 hyq1 hy4] as hY
    iDestruct (Entails.of_eq (ptsTo_proj51Bytes_eq a1 dqIn pt).symm) with [hX hY hZ] as hIn
    -- Call 4: B = (pt.Y + pt.X)^2
    iApply (wpOps_call_fe51Pow2k .full 1 haddrP hchkP hPowCtx (fe51Add_wide_of_tight hpt.1.2.1 hpt.1.1).1)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨rfl, ab_slot_bnd hab216 (off := 168), ab_slot_bnd hab216 (off := 120)⟩
    iSplitL []; · iExact hctx
    iFrame [ha168 hYpX]
    iIntros B %hB_p hB hYpX
    -- Split XX, YY, B and sret for epilogue arithmetic
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full XX)) with [hXX] as
      [hxx0 [hxx1 [hxx2 [hxx3 hxx4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 40 YY) with [hYY] as [hyy0 [hyy1 [hyy2 [hyy3 hyy4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 168 B) with [hB] as [hb0 [hb1 [hb2 [hb3 hb4]]]]
    iDestruct (completed51Uninit160_split16 a0) with [hout] as
      [hs0 [hs16 [hs32 [hs48 [hs64 [hs80 [hs96 [hs112 [hs128 hs144]]]]]]]]]
    v2_steps_flat
    v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.ProjPointDoubleDecomp.projPointDouble_ir_1
    v2_steps_flat
    let outC : Completed51Point :=
      ⟨fe51Sub B (fe51Add XX YY), fe51Add XX YY, fe51Sub YY XX, fe51Sub (fe51Double ZZ) (fe51Sub YY XX)⟩
    have hout_ent :
        ptsTo a0 .full (Arm64.leBytes64 outC.X.l0) ∗ ptsTo (a0 + 8#64) .full (Arm64.leBytes64 outC.X.l1) ∗
        ptsTo (a0 + 16#64) .full (Arm64.leBytes64 outC.X.l2) ∗ ptsTo (a0 + 24#64) .full (Arm64.leBytes64 outC.X.l3) ∗
        ptsTo (a0 + 32#64) .full (Arm64.leBytes64 outC.X.l4) ∗
        ptsTo (a0 + 40#64) .full (Arm64.leBytes64 outC.Y.l0) ∗ ptsTo (a0 + 48#64) .full (Arm64.leBytes64 outC.Y.l1) ∗
        ptsTo (a0 + 56#64) .full (Arm64.leBytes64 outC.Y.l2) ∗ ptsTo (a0 + 64#64) .full (Arm64.leBytes64 outC.Y.l3) ∗
        ptsTo (a0 + 72#64) .full (Arm64.leBytes64 outC.Y.l4) ∗
        ptsTo (a0 + 80#64) .full (Arm64.leBytes64 outC.Z.l0) ∗ ptsTo (a0 + 88#64) .full (Arm64.leBytes64 outC.Z.l1) ∗
        ptsTo (a0 + 96#64) .full (Arm64.leBytes64 outC.Z.l2) ∗ ptsTo (a0 + 104#64) .full (Arm64.leBytes64 outC.Z.l3) ∗
        ptsTo (a0 + 112#64) .full (Arm64.leBytes64 outC.Z.l4) ∗
        ptsTo (a0 + 120#64) .full (Arm64.leBytes64 outC.T.l0) ∗ ptsTo (a0 + 128#64) .full (Arm64.leBytes64 outC.T.l1) ∗
        ptsTo (a0 + 136#64) .full (Arm64.leBytes64 outC.T.l2) ∗ ptsTo (a0 + 144#64) .full (Arm64.leBytes64 outC.T.l3) ∗
        ptsTo (a0 + 152#64) .full (Arm64.leBytes64 outC.T.l4) ⊢
        ptsTo a0 .full (completed51Bytes outC) :=
      Entails.of_eq (ptsTo_completed51_u64x20 a0 .full outC).symm
    conv at hout_ent => lhs; dsimp only [outC, fe51Add, fe51Sub, fe51Double, Field51Base.fe51WeakReduce]
    conv at hout_ent => lhs; simp only [bv64_shl1_eq_add]
    subst_vars
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, zext64_19, bv64_shl1_eq_add,
      bv64_sub_add_eq, bv64_zext32_trunc32_shr51, BitVec.add_assoc]
    simp only [bv64_bias0_add_dbl, bv64_add_add_biask]
    iDestruct (hout_ent) with
      [hs0_0 hs0_1 hs16_0 hs16_1 hs32_0 hs32_1 hs48_0 hs48_1 hs64_0 hs64_1
       hs80_0 hs80_1 hs96_0 hs96_1 hs112_0 hs112_1 hs128_0 hs128_1 hs144_0 hs144_1] as hOut
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full XX).symm) with
      [hxx0 hxx1 hxx2 hxx3 hxx4] as hXX
    iDestruct (fe51_join_off (allocaBase 0) 40 YY) with [hyy0 hyy1 hyy2 hyy3 hyy4] as hYY
    iDestruct (fe51_join_off (allocaBase 0) 168 B) with [hb0 hb1 hb2 hb3 hb4] as hB
    iMod (fe51_reclaim (allocaBase 0) XX) with [hXX] as hu0
    iMod (fe51_reclaim (allocaBase 0 + 40#64) YY) with [hYY] as hu40
    iMod (fe51_reclaim (allocaBase 0 + 80#64) ZZ) with [hZZ] as hu80
    iMod (fe51_reclaim (allocaBase 0 + 120#64) (fe51Add pt.Y pt.X)) with [hYpX] as hu120
    iMod (fe51_reclaim (allocaBase 0 + 168#64) B) with [hB] as hu168
    iDestruct (projDouble_alloca_rejoin (allocaBase 0)) with [hu0 hu40 hu80 hu120 ha160 hu168 ha208] as hAlloca
    wp_ret
    have hvalid : Completed51Valid outC (edAdd P P) :=
      projDouble_completed_valid hpt hXX_p.1 hYY_p.1 hZZ_p.1 hB_p.1 hXX_p.2 hYY_p.2 hZZ_p.2 hB_p.2
    iExists outC; iSplitL []; · iPureIntro; exact hvalid
    iExact hOut
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [projDoubleSpec, projDoubleCallSpec, CallSpec.sret1]
  rw [sret1_readArgs]; exact Entails.rfl

/-! ## 3. `<&EdwardsPoint as Add<&AffineNielsPoint>>::add` -/

private def edAddAffineNielsCallSpec (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint) : CallSpec :=
  CallSpec.sret2 (stackNeed := 528)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = selfPtr ∧ x1 = otherPtr ∧
        Ed51Valid pt P ∧ AffineNiels51Valid n Q ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (affineNiels51Bytes n))
    (post := fun _ _ _ =>
      (AtomSep.sepExists fun out : Completed51Point =>
        ⌜Completed51Valid out (edAdd P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (affineNiels51Bytes n))

private theorem addAff_relocs_mem :
    ∀ r ∈ addAffAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ edAffineNielsCallOffsets := by
  decide

private theorem addAff_chkShape :
    VDec.V2.checkFnCallSpecShape
      GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsMachCFG
      GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsHints
      GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsIR
      (CallSig.sret 2 528 .sysv).argLocs (CallSig.sret 2 528 .sysv).retLocs = true := by
  decide

private theorem addAff_chkCall_mul (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsMachCFG
      GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsHints 224 .sysv).checkCall
      (some 0) 3 0 (CallSig.sret 2 224 .sysv) false
      ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsMachCFG
        GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsHints 224 .sysv).symSimdSig 0).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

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
  have hMulCtx : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded addAffAtom pl ∗ ctxMul)
        (fe51MulSpec dst pA pB dA dB a b) :=
    fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hMul dst pA pB dA dB a b)
  have hvenL : (CodeAtomLoaded addAffAtom pl ∗ ctxMul) ⊢ AtomSep.ABI.V2.AtomVeneersLoaded addAffAtom pl :=
    atomVeneersLoaded_of_offsets edAffineNielsCallOffsets addAff_relocs_mem hven
  have hv2 : (CodeAtomLoaded addAffAtom pl ∗ ctxMul) ⊢
      FnSpecAt onExit (pl.atomAddr addAffAtom.id)
        (edAddAffineNielsCallSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      addAffAtom
      GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsMachCFG
      GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsHints
      GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsIR
      (edAddAffineNielsCallSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
      224 (sepConj_elim_left _ _) hvenL
      GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNiels_decompiled
      ?_
      (hstack := by dsimp only [edAddAffineNielsCallSpec, CallSpec.sret2, CallSig.sret,
        GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsHints])
      (hnonnull := by decide)
      (hchkShape := addAff_chkShape)
    dsimp only [edAddAffineNielsCallSpec]
    v2_start as [#hctx [[%hp [hout [hself hother]]] halloca]]
    rcases hp with ⟨rfl, rfl, rfl, hpt, hn, _hout_bnd, hself_bnd, hother_bnd⟩
    have hab208 : (allocaBase 0).toNat + 208 ≤ Arm64.USER_VA_LIMIT := (hab 0 208 rfl).2
    have hchkM := addAff_chkCall_mul pl
    have haddrM : (VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsMachCFG
        GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNielsHints 224 .sysv).symAddr 0 =
        pl.symAddr fe51MulSym := rfl
    iDestruct (affNiels_alloca_split (allocaBase 0)) with [halloca] as
      [ha0 [ha16 [ha32 [ha40 [ha56 [ha72 [ha80 [ha120 [ha160 ha200]]]]]]]]]
    iDestruct (Entails.of_eq (ed51_split_xyz_t a1 dqSelf pt)) with [hself] as
      [hx0 [hx1 [hx2 [hx3 [hx4 [hy0 [hy1 [hy2 [hy3 [hy4 [hz0 [hz1 [hz2 [hz3 [hz4 ht]]]]]]]]]]]]]]]
    iDestruct (Entails.of_eq (ptsTo_affineNiels51Bytes_eq a2 dqOther n)) with [hother] as
      [hnYpX [hnYmX hnXy2d]]
    v2_enter_blk GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNiels_ir_0
    v2_steps_flat
    have hadd_eq : ptsTo (allocaBase 0) .full (Arm64.leBytes64 (pt.X.l0 + pt.Y.l0)) ∗
        ptsTo (allocaBase 0 + 8#64) .full (Arm64.leBytes64 (pt.X.l1 + pt.Y.l1)) ∗
        ptsTo (allocaBase 0 + 16#64) .full (Arm64.leBytes64 (pt.X.l2 + pt.Y.l2)) ∗
        ptsTo (allocaBase 0 + 24#64) .full (Arm64.leBytes64 (pt.X.l3 + pt.Y.l3)) ∗
        ptsTo (allocaBase 0 + 32#64) .full (Arm64.leBytes64 (pt.X.l4 + pt.Y.l4)) ⊢
        ptsTo (allocaBase 0) .full (fe51Bytes (fe51Add pt.X pt.Y)) :=
      Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full (fe51Add pt.X pt.Y)).symm
    have hsub_ent : ptsTo (allocaBase 0 + 40#64) .full (Arm64.leBytes64 (fe51Sub pt.Y pt.X).l0) ∗
        ptsTo (allocaBase 0 + 48#64) .full (Arm64.leBytes64 (fe51Sub pt.Y pt.X).l1) ∗
        ptsTo (allocaBase 0 + 56#64) .full (Arm64.leBytes64 (fe51Sub pt.Y pt.X).l2) ∗
        ptsTo (allocaBase 0 + 64#64) .full (Arm64.leBytes64 (fe51Sub pt.Y pt.X).l3) ∗
        ptsTo (allocaBase 0 + 72#64) .full (Arm64.leBytes64 (fe51Sub pt.Y pt.X).l4) ⊢
        ptsTo (allocaBase 0 + 40#64) .full (fe51Bytes (fe51Sub pt.Y pt.X)) :=
      fe51_join_off (allocaBase 0) 40 (fe51Sub pt.Y pt.X)
    subst_vars
    simp only [lit_bias16_k, lit_mask51, zext64_19, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
    iDestruct (hadd_eq) with [ha0_0 ha0_1 ha16_0 ha16_1 ha32] as hXpY
    conv at hsub_ent => lhs; dsimp only [fe51Sub, Field51Base.fe51WeakReduce]
    iDestruct (hsub_ent) with [ha40_0 ha40_1 ha56_0 ha56_1 ha72] as hYmX
    -- Call 1: PP = (X + Y) * n.y_plus_x
    iApply (wpOps_call_fe51Mul .full dqOther haddrM hchkM hMulCtx
      (fe51Add_wide_of_tight hpt.1.1 hpt.1.2.1).1 hn.1.1.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab208 (off := 80),
      by simpa using ab_slot_bnd hab208 (off := 0),
      by simpa using ptr_off_bnd hother_bnd (off := 0)⟩
    iSplitL []; · iExact hctx
    iFrame [ha80 hXpY hnYpX]
    iIntros PP %hPP_p hPP hXpY hnYpX
    v2_steps_flat
    -- Call 2: MM = (Y - X) * n.y_minus_x
    iApply (wpOps_call_fe51Mul .full dqOther haddrM hchkM hMulCtx
      (fe51Sub_props hpt.1.2.1.toWide hpt.1.1.toWide).1.toWide hn.1.2.1.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab208 (off := 120),
      ab_slot_bnd hab208 (off := 40), ptr_off_bnd hother_bnd (off := 40)⟩
    iSplitL []; · iExact hctx
    iFrame [ha120 hYmX hnYmX]
    iIntros MM %hMM_p hMM hYmX hnYmX
    v2_steps_flat
    -- Call 3: Txy2d = pt.T * n.xy2d
    iApply (wpOps_call_fe51Mul dqSelf dqOther haddrM hchkM hMulCtx
      hpt.1.2.2.2.toWide hn.1.2.2.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab208 (off := 160),
      ptr_off_bnd hself_bnd (off := 120), ptr_off_bnd hother_bnd (off := 80)⟩
    iSplitL []; · iExact hctx
    iFrame [ha160 ht hnXy2d]
    iIntros Txy2d %hTxy2d_p hTxy2d ht hnXy2d
    -- Rejoin `other` early, split PP, MM, Txy2d & sret
    iDestruct (Entails.of_eq (ptsTo_affineNiels51Bytes_eq a2 dqOther n).symm) with
      [hnYpX hnYmX hnXy2d] as hOther
    iDestruct (fe51_split_off (allocaBase 0) 80 PP) with [hPP] as [hpp0 [hpp1 [hpp2 [hpp3 hpp4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 120 MM) with [hMM] as [hmm0 [hmm1 [hmm2 [hmm3 hmm4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 160 Txy2d) with [hTxy2d] as [htt0 [htt1 [htt2 [htt3 htt4]]]]
    iDestruct (completed51Uninit160_split16 a0) with [hout] as
      [hs0 [hs16 [hs32 [hs48 [hs64 [hs80 [hs96 [hs112 [hs128 hs144]]]]]]]]]
    v2_steps_flat
    v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsAddAffineNielsDecomp.edwardsAddAffineNiels_ir_1
    v2_steps_flat
    let outC : Completed51Point :=
      ⟨fe51Sub PP MM, fe51Add MM PP, fe51Add Txy2d (fe51Double pt.Z), fe51Sub (fe51Double pt.Z) Txy2d⟩
    have hout_ent :
        ptsTo a0 .full (Arm64.leBytes64 outC.X.l0) ∗ ptsTo (a0 + 8#64) .full (Arm64.leBytes64 outC.X.l1) ∗
        ptsTo (a0 + 16#64) .full (Arm64.leBytes64 outC.X.l2) ∗ ptsTo (a0 + 24#64) .full (Arm64.leBytes64 outC.X.l3) ∗
        ptsTo (a0 + 32#64) .full (Arm64.leBytes64 outC.X.l4) ∗
        ptsTo (a0 + 40#64) .full (Arm64.leBytes64 outC.Y.l0) ∗ ptsTo (a0 + 48#64) .full (Arm64.leBytes64 outC.Y.l1) ∗
        ptsTo (a0 + 56#64) .full (Arm64.leBytes64 outC.Y.l2) ∗ ptsTo (a0 + 64#64) .full (Arm64.leBytes64 outC.Y.l3) ∗
        ptsTo (a0 + 72#64) .full (Arm64.leBytes64 outC.Y.l4) ∗
        ptsTo (a0 + 80#64) .full (Arm64.leBytes64 outC.Z.l0) ∗ ptsTo (a0 + 88#64) .full (Arm64.leBytes64 outC.Z.l1) ∗
        ptsTo (a0 + 96#64) .full (Arm64.leBytes64 outC.Z.l2) ∗ ptsTo (a0 + 104#64) .full (Arm64.leBytes64 outC.Z.l3) ∗
        ptsTo (a0 + 112#64) .full (Arm64.leBytes64 outC.Z.l4) ∗
        ptsTo (a0 + 120#64) .full (Arm64.leBytes64 outC.T.l0) ∗ ptsTo (a0 + 128#64) .full (Arm64.leBytes64 outC.T.l1) ∗
        ptsTo (a0 + 136#64) .full (Arm64.leBytes64 outC.T.l2) ∗ ptsTo (a0 + 144#64) .full (Arm64.leBytes64 outC.T.l3) ∗
        ptsTo (a0 + 152#64) .full (Arm64.leBytes64 outC.T.l4) ⊢
        ptsTo a0 .full (completed51Bytes outC) :=
      Entails.of_eq (ptsTo_completed51_u64x20 a0 .full outC).symm
    conv at hout_ent => lhs; dsimp only [outC, fe51Add, fe51Sub, fe51Double, Field51Base.fe51WeakReduce]
    subst_vars
    simp only [lit_mask51, zext64_19, zext64_trunc32_19,
      bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
    iDestruct (hout_ent) with
      [hs0_0 hs0_1 hs16_0 hs16_1 hs32_0 hs32_1 hs48_0 hs48_1 hs64_0 hs64_1
       hs80_0 hs80_1 hs96_0 hs96_1 hs112_0 hs112_1 hs128_0 hs128_1 hs144_0 hs144_1] as hOut
    iDestruct (Entails.of_eq (ed51_split_xyz_t a1 dqSelf pt).symm) with
      [hx0 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4 hz0 hz1 hz2 hz3 hz4 ht] as hSelf
    iDestruct (fe51_join_off (allocaBase 0) 80 PP) with [hpp0 hpp1 hpp2 hpp3 hpp4] as hPP
    iDestruct (fe51_join_off (allocaBase 0) 120 MM) with [hmm0 hmm1 hmm2 hmm3 hmm4] as hMM
    iDestruct (fe51_join_off (allocaBase 0) 160 Txy2d) with [htt0 htt1 htt2 htt3 htt4] as hTxy2d
    iMod (fe51_reclaim (allocaBase 0) (fe51Add pt.X pt.Y)) with [hXpY] as hu0
    iMod (fe51_reclaim (allocaBase 0 + 40#64) (fe51Sub pt.Y pt.X)) with [hYmX] as hu40
    iMod (fe51_reclaim (allocaBase 0 + 80#64) PP) with [hPP] as hu80
    iMod (fe51_reclaim (allocaBase 0 + 120#64) MM) with [hMM] as hu120
    iMod (fe51_reclaim (allocaBase 0 + 160#64) Txy2d) with [hTxy2d] as hu160
    iDestruct (affNiels_alloca_rejoin (allocaBase 0)) with [hu0 hu40 hu80 hu120 hu160 ha200] as hAlloca
    wp_ret
    have hvalid : Completed51Valid outC (edAdd P Q) := by
      dsimp only [outC]; rw [fe51Add_comm Txy2d (fe51Double pt.Z)]
      exact edAddAffineNiels_completed_valid hpt hn hPP_p.1 hMM_p.1 hTxy2d_p.1 hPP_p.2 hMM_p.2 hTxy2d_p.2
    iExists outC; iSplitL []; · iPureIntro; exact hvalid
    iExact hOut
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [edAddAffineNielsSpec, edAddAffineNielsCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]; exact Entails.rfl

/-! ## 4. `<&EdwardsPoint as Sub<&AffineNielsPoint>>::sub` -/

private def edSubAffineNielsCallSpec (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint) : CallSpec :=
  CallSpec.sret2 (stackNeed := 528)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = selfPtr ∧ x1 = otherPtr ∧
        Ed51Valid pt P ∧ AffineNiels51Valid n Q ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (affineNiels51Bytes n))
    (post := fun _ _ _ =>
      (AtomSep.sepExists fun out : Completed51Point =>
        ⌜Completed51Valid out (edSub P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (affineNiels51Bytes n))

private theorem subAff_relocs_mem :
    ∀ r ∈ subAffAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ edAffineNielsCallOffsets := by
  decide

private theorem subAff_chkShape :
    VDec.V2.checkFnCallSpecShape
      GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsMachCFG
      GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsHints
      GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsIR
      (CallSig.sret 2 528 .sysv).argLocs (CallSig.sret 2 528 .sysv).retLocs = true := by
  decide

private theorem subAff_chkCall_mul (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsMachCFG
      GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsHints 224 .sysv).checkCall
      (some 0) 3 0 (CallSig.sret 2 224 .sysv) false
      ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsMachCFG
        GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsHints 224 .sysv).symSimdSig 0).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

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
  have hMulCtx : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded subAffAtom pl ∗ ctxMul)
        (fe51MulSpec dst pA pB dA dB a b) :=
    fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hMul dst pA pB dA dB a b)
  have hvenL : (CodeAtomLoaded subAffAtom pl ∗ ctxMul) ⊢ AtomSep.ABI.V2.AtomVeneersLoaded subAffAtom pl :=
    atomVeneersLoaded_of_offsets edAffineNielsCallOffsets subAff_relocs_mem hven
  have hv2 : (CodeAtomLoaded subAffAtom pl ∗ ctxMul) ⊢
      FnSpecAt onExit (pl.atomAddr subAffAtom.id)
        (edSubAffineNielsCallSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      subAffAtom
      GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsMachCFG
      GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsHints
      GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsIR
      (edSubAffineNielsCallSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
      224 (sepConj_elim_left _ _) hvenL
      GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNiels_decompiled
      ?_
      (hstack := by dsimp only [edSubAffineNielsCallSpec, CallSpec.sret2, CallSig.sret,
        GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsHints])
      (hnonnull := by decide)
      (hchkShape := subAff_chkShape)
    dsimp only [edSubAffineNielsCallSpec]
    v2_start as [#hctx [[%hp [hout [hself hother]]] halloca]]
    rcases hp with ⟨rfl, rfl, rfl, hpt, hn, _hout_bnd, hself_bnd, hother_bnd⟩
    have hab208 : (allocaBase 0).toNat + 208 ≤ Arm64.USER_VA_LIMIT := (hab 0 208 rfl).2
    have hchkM := subAff_chkCall_mul pl
    have haddrM : (VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsMachCFG
        GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNielsHints 224 .sysv).symAddr 0 =
        pl.symAddr fe51MulSym := rfl
    iDestruct (affNiels_alloca_split (allocaBase 0)) with [halloca] as
      [ha0 [ha16 [ha32 [ha40 [ha56 [ha72 [ha80 [ha120 [ha160 ha200]]]]]]]]]
    iDestruct (Entails.of_eq (ed51_split_xyz_t a1 dqSelf pt)) with [hself] as
      [hx0 [hx1 [hx2 [hx3 [hx4 [hy0 [hy1 [hy2 [hy3 [hy4 [hz0 [hz1 [hz2 [hz3 [hz4 ht]]]]]]]]]]]]]]]
    iDestruct (Entails.of_eq (ptsTo_affineNiels51Bytes_eq a2 dqOther n)) with [hother] as
      [hnYpX [hnYmX hnXy2d]]
    v2_enter_blk GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNiels_ir_0
    v2_steps_flat
    have hadd_eq : ptsTo (allocaBase 0) .full (Arm64.leBytes64 (pt.X.l0 + pt.Y.l0)) ∗
        ptsTo (allocaBase 0 + 8#64) .full (Arm64.leBytes64 (pt.X.l1 + pt.Y.l1)) ∗
        ptsTo (allocaBase 0 + 16#64) .full (Arm64.leBytes64 (pt.X.l2 + pt.Y.l2)) ∗
        ptsTo (allocaBase 0 + 24#64) .full (Arm64.leBytes64 (pt.X.l3 + pt.Y.l3)) ∗
        ptsTo (allocaBase 0 + 32#64) .full (Arm64.leBytes64 (pt.X.l4 + pt.Y.l4)) ⊢
        ptsTo (allocaBase 0) .full (fe51Bytes (fe51Add pt.X pt.Y)) :=
      Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full (fe51Add pt.X pt.Y)).symm
    have hsub_ent : ptsTo (allocaBase 0 + 40#64) .full (Arm64.leBytes64 (fe51Sub pt.Y pt.X).l0) ∗
        ptsTo (allocaBase 0 + 48#64) .full (Arm64.leBytes64 (fe51Sub pt.Y pt.X).l1) ∗
        ptsTo (allocaBase 0 + 56#64) .full (Arm64.leBytes64 (fe51Sub pt.Y pt.X).l2) ∗
        ptsTo (allocaBase 0 + 64#64) .full (Arm64.leBytes64 (fe51Sub pt.Y pt.X).l3) ∗
        ptsTo (allocaBase 0 + 72#64) .full (Arm64.leBytes64 (fe51Sub pt.Y pt.X).l4) ⊢
        ptsTo (allocaBase 0 + 40#64) .full (fe51Bytes (fe51Sub pt.Y pt.X)) :=
      fe51_join_off (allocaBase 0) 40 (fe51Sub pt.Y pt.X)
    subst_vars
    simp only [lit_bias16_k, lit_mask51, zext64_19, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
    iDestruct (hadd_eq) with [ha0_0 ha0_1 ha16_0 ha16_1 ha32] as hXpY
    conv at hsub_ent => lhs; dsimp only [fe51Sub, Field51Base.fe51WeakReduce]
    iDestruct (hsub_ent) with [ha40_0 ha40_1 ha56_0 ha56_1 ha72] as hYmX
    -- Call 1: PM = (X + Y) * n.y_minus_x
    iApply (wpOps_call_fe51Mul .full dqOther haddrM hchkM hMulCtx
      (fe51Add_wide_of_tight hpt.1.1 hpt.1.2.1).1 hn.1.2.1.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab208 (off := 80),
      by simpa using ab_slot_bnd hab208 (off := 0),
      ptr_off_bnd hother_bnd (off := 40)⟩
    iSplitL []; · iExact hctx
    iFrame [ha80 hXpY hnYmX]
    iIntros PM %hPM_p hPM hXpY hnYmX
    v2_steps_flat
    -- Call 2: MP = (Y - X) * n.y_plus_x
    iApply (wpOps_call_fe51Mul .full dqOther haddrM hchkM hMulCtx
      (fe51Sub_props hpt.1.2.1.toWide hpt.1.1.toWide).1.toWide hn.1.1.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab208 (off := 120),
      ab_slot_bnd hab208 (off := 40),
      by simpa using ptr_off_bnd hother_bnd (off := 0)⟩
    iSplitL []; · iExact hctx
    iFrame [ha120 hYmX hnYpX]
    iIntros MP %hMP_p hMP hYmX hnYpX
    v2_steps_flat
    -- Call 3: Txy2d = pt.T * n.xy2d
    iApply (wpOps_call_fe51Mul dqSelf dqOther haddrM hchkM hMulCtx
      hpt.1.2.2.2.toWide hn.1.2.2.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab208 (off := 160),
      ptr_off_bnd hself_bnd (off := 120), ptr_off_bnd hother_bnd (off := 80)⟩
    iSplitL []; · iExact hctx
    iFrame [ha160 ht hnXy2d]
    iIntros Txy2d %hTxy2d_p hTxy2d ht hnXy2d
    -- Rejoin `other` early, split PM, MP, Txy2d & sret
    iDestruct (Entails.of_eq (ptsTo_affineNiels51Bytes_eq a2 dqOther n).symm) with
      [hnYpX hnYmX hnXy2d] as hOther
    iDestruct (fe51_split_off (allocaBase 0) 80 PM) with [hPM] as [hpm0 [hpm1 [hpm2 [hpm3 hpm4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 120 MP) with [hMP] as [hmp0 [hmp1 [hmp2 [hmp3 hmp4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 160 Txy2d) with [hTxy2d] as [htt0 [htt1 [htt2 [htt3 htt4]]]]
    iDestruct (completed51Uninit160_split16 a0) with [hout] as
      [hs0 [hs16 [hs32 [hs48 [hs64 [hs80 [hs96 [hs112 [hs128 hs144]]]]]]]]]
    v2_steps_flat
    v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsSubAffineNielsDecomp.edwardsSubAffineNiels_ir_1
    v2_steps_flat
    let outC : Completed51Point :=
      ⟨fe51Sub PM MP, fe51Add MP PM, fe51Sub (fe51Double pt.Z) Txy2d, fe51Add Txy2d (fe51Double pt.Z)⟩
    have hout_ent :
        ptsTo a0 .full (Arm64.leBytes64 outC.X.l0) ∗ ptsTo (a0 + 8#64) .full (Arm64.leBytes64 outC.X.l1) ∗
        ptsTo (a0 + 16#64) .full (Arm64.leBytes64 outC.X.l2) ∗ ptsTo (a0 + 24#64) .full (Arm64.leBytes64 outC.X.l3) ∗
        ptsTo (a0 + 32#64) .full (Arm64.leBytes64 outC.X.l4) ∗
        ptsTo (a0 + 40#64) .full (Arm64.leBytes64 outC.Y.l0) ∗ ptsTo (a0 + 48#64) .full (Arm64.leBytes64 outC.Y.l1) ∗
        ptsTo (a0 + 56#64) .full (Arm64.leBytes64 outC.Y.l2) ∗ ptsTo (a0 + 64#64) .full (Arm64.leBytes64 outC.Y.l3) ∗
        ptsTo (a0 + 72#64) .full (Arm64.leBytes64 outC.Y.l4) ∗
        ptsTo (a0 + 80#64) .full (Arm64.leBytes64 outC.Z.l0) ∗ ptsTo (a0 + 88#64) .full (Arm64.leBytes64 outC.Z.l1) ∗
        ptsTo (a0 + 96#64) .full (Arm64.leBytes64 outC.Z.l2) ∗ ptsTo (a0 + 104#64) .full (Arm64.leBytes64 outC.Z.l3) ∗
        ptsTo (a0 + 112#64) .full (Arm64.leBytes64 outC.Z.l4) ∗
        ptsTo (a0 + 120#64) .full (Arm64.leBytes64 outC.T.l0) ∗ ptsTo (a0 + 128#64) .full (Arm64.leBytes64 outC.T.l1) ∗
        ptsTo (a0 + 136#64) .full (Arm64.leBytes64 outC.T.l2) ∗ ptsTo (a0 + 144#64) .full (Arm64.leBytes64 outC.T.l3) ∗
        ptsTo (a0 + 152#64) .full (Arm64.leBytes64 outC.T.l4) ⊢
        ptsTo a0 .full (completed51Bytes outC) :=
      Entails.of_eq (ptsTo_completed51_u64x20 a0 .full outC).symm
    conv at hout_ent => lhs; dsimp only [outC, fe51Add, fe51Sub, fe51Double, Field51Base.fe51WeakReduce]
    subst_vars
    simp only [lit_mask51, zext64_19, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
    iDestruct (hout_ent) with
      [hs0_0 hs0_1 hs16_0 hs16_1 hs32_0 hs32_1 hs48_0 hs48_1 hs64_0 hs64_1
       hs80_0 hs80_1 hs96_0 hs96_1 hs112_0 hs112_1 hs128_0 hs128_1 hs144_0 hs144_1] as hOut
    iDestruct (Entails.of_eq (ed51_split_xyz_t a1 dqSelf pt).symm) with
      [hx0 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4 hz0 hz1 hz2 hz3 hz4 ht] as hSelf
    iDestruct (fe51_join_off (allocaBase 0) 80 PM) with [hpm0 hpm1 hpm2 hpm3 hpm4] as hPM
    iDestruct (fe51_join_off (allocaBase 0) 120 MP) with [hmp0 hmp1 hmp2 hmp3 hmp4] as hMP
    iDestruct (fe51_join_off (allocaBase 0) 160 Txy2d) with [htt0 htt1 htt2 htt3 htt4] as hTxy2d
    iMod (fe51_reclaim (allocaBase 0) (fe51Add pt.X pt.Y)) with [hXpY] as hu0
    iMod (fe51_reclaim (allocaBase 0 + 40#64) (fe51Sub pt.Y pt.X)) with [hYmX] as hu40
    iMod (fe51_reclaim (allocaBase 0 + 80#64) PM) with [hPM] as hu80
    iMod (fe51_reclaim (allocaBase 0 + 120#64) MP) with [hMP] as hu120
    iMod (fe51_reclaim (allocaBase 0 + 160#64) Txy2d) with [hTxy2d] as hu160
    iDestruct (affNiels_alloca_rejoin (allocaBase 0)) with [hu0 hu40 hu80 hu120 hu160 ha200] as hAlloca
    wp_ret
    have hvalid : Completed51Valid outC (edSub P Q) := by
      dsimp only [outC]; rw [fe51Add_comm Txy2d (fe51Double pt.Z)]
      exact edSubAffineNiels_completed_valid hpt hn hPM_p.1 hMP_p.1 hTxy2d_p.1 hPM_p.2 hMP_p.2 hTxy2d_p.2
    iExists outC; iSplitL []; · iPureIntro; exact hvalid
    iExact hOut
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [edSubAffineNielsSpec, edSubAffineNielsCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]; exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels
