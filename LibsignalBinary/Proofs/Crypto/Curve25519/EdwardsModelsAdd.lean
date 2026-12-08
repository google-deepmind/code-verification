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
import GeneratedLean.VDec.EdwardsAddProjNielsDecomp
import GeneratedLean.VDec.EdwardsSubProjNielsDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2

/-!
# Verification of Twisted Edwards Projective Niels `add` & `sub` (`EdwardsModelsAdd`)

Proves shared curve-model helpers and `0-sorry` `AbiCallOk` contracts via ProofLib V2 verified
decompilation (`EdwardsAddProjNielsDecomp`, `EdwardsSubProjNielsDecomp`) for:
1. `<&EdwardsPoint as Add<&ProjectiveNielsPoint>>::add` (`ed_add_proj_niels_atom_ok`), and
2. `<&EdwardsPoint as Sub<&ProjectiveNielsPoint>>::sub` (`ed_sub_proj_niels_atom_ok`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk CalleeSavedPreserved Entails emp
  ptsTo ptsToUninit ptsToUninit_add sepConj_assoc sepConj_elim_left sepConj_elim_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt AtomVeneersLoaded abiCallOk_of_fnSpecAt_conseq
)
open VerifiedLibraries.Common (EdPoint edAdd edSub)
open LibsignalBinary.Generated.Crypto (
  rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom
  rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51Add fe51Add_wide_of_tight
  fe51Sub fe51Sub_props fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec edAddProjNielsSpec edSubProjNielsSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51Double edAddProjNiels_completed_valid edSubProjNiels_completed_valid
  ptsTo_projNiels51Bytes_eq bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  fe51Bytes_eq_u64x5 fe51_split_off fe51_join_off fe51_reclaim ab_slot_bnd ptr_off_bnd
  atomVeneersLoaded_of_offsets sret2_readArgs wpOps_call_fe51Mul
  lit_bias16_0_movk zext64_19 bv64_shl1_eq_add
  ptsTo_completed51_u64x20 completed51Uninit160_split16
)

/-! ## 1. Shared Call-Site Offset Lists & Helpers -/

@[expose] def edProjNielsCallOffsets : List Nat := [0xe0, 0xf0, 0x100, 0x110]

@[expose] def edAffineNielsCallOffsets : List Nat := [0xe0, 0xf0, 0x100]

@[expose] def SimdLow8 (a b : MachineRegs) : Prop :=
  b.simd.v8.truncate 64 = a.simd.v8.truncate 64 ∧
  b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
  b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
  b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
  b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
  b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
  b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
  b.simd.v15.truncate 64 = a.simd.v15.truncate 64

theorem csp_iff (a b : MachineRegs) :
    CalleeSavedPreserved a b ↔
      (b.x19 = a.x19 ∧ b.x20 = a.x20 ∧ b.x21 = a.x21 ∧ b.x22 = a.x22 ∧
       b.x23 = a.x23 ∧ b.x24 = a.x24 ∧ b.x25 = a.x25 ∧ b.x26 = a.x26 ∧
       b.x27 = a.x27 ∧ b.x28 = a.x28 ∧ b.x29 = a.x29 ∧ b.sp = a.sp ∧
       b.simd.v8.truncate 64 = a.simd.v8.truncate 64 ∧
       b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
       b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
       b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
       b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
       b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
       b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
       b.simd.v15.truncate 64 = a.simd.v15.truncate 64) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

theorem fe51Add_comm (a b : Fe51) : fe51Add a b = fe51Add b a := by
  dsimp only [fe51Add]; congr 1 <;> exact BitVec.add_comm _ _

theorem zext64_trunc32_19 : BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) = 19#64 := rfl
theorem lit_bias16_0 : (36028797018963664#64 : BitVec 64) = bias16_0 := rfl
theorem lit_bias16_k : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
theorem lit_mask51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl

private abbrev addProjAtom :=
  rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom

private abbrev subProjAtom :=
  rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom

private theorem ed51_split_xy_zt (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (Arm64.leBytes64 pt.X.l0) ∗ ptsTo (p + 8#64) dq (Arm64.leBytes64 pt.X.l1) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes64 pt.X.l2) ∗ ptsTo (p + 24#64) dq (Arm64.leBytes64 pt.X.l3) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 pt.X.l4) ∗
       ptsTo (p + 40#64) dq (Arm64.leBytes64 pt.Y.l0) ∗ ptsTo (p + 48#64) dq (Arm64.leBytes64 pt.Y.l1) ∗
       ptsTo (p + 56#64) dq (Arm64.leBytes64 pt.Y.l2) ∗ ptsTo (p + 64#64) dq (Arm64.leBytes64 pt.Y.l3) ∗
       ptsTo (p + 72#64) dq (Arm64.leBytes64 pt.Y.l4) ∗
       ptsTo (p + 80#64) dq (fe51Bytes pt.Z) ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51Bytes_eq]; dsimp only [ed51PtsTo]
  rw [fe51Bytes_eq_u64x5 p, fe51Bytes_eq_u64x5 (p + 40#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem projNiels_alloca_split (p : BitVec 64) :
    ptsToUninit p 248 ⊢
      ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8 ∗
      ptsToUninit (p + 40#64) 16 ∗ ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 8 ∗
      ptsToUninit (p + 80#64) 40 ∗ ptsToUninit (p + 120#64) 40 ∗
      ptsToUninit (p + 160#64) 40 ∗ ptsToUninit (p + 200#64) 40 ∗ ptsToUninit (p + 240#64) 8 := by
  refine Entails.of_eq ?_
  rw [show (248 : Nat) = 16 + (16 + (8 + (16 + (16 + (8 + (40 + (40 + (40 + (40 + 8))))))))) from rfl]
  iterate 10 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem projNiels_alloca_rejoin (p : BitVec 64) :
    ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40 ∗
    ptsToUninit (p + 120#64) 40 ∗ ptsToUninit (p + 160#64) 40 ∗ ptsToUninit (p + 200#64) 40 ∗
    ptsToUninit (p + 240#64) 8 ⊢ ptsToUninit p 248 := by
  refine Entails.of_eq ?_
  rw [show (248 : Nat) = 40 + (40 + (40 + (40 + (40 + (40 + 8))))) from rfl]
  iterate 6 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

/-! ## 2. `<&EdwardsPoint as Add<&ProjectiveNielsPoint>>::add` -/

private def edAddProjNielsCallSpec (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint) : CallSpec :=
  CallSpec.sret2 (stackNeed := 576)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = selfPtr ∧ x1 = otherPtr ∧
        Ed51Valid pt P ∧ ProjNiels51Valid n Q ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n))
    (post := fun _ _ _ =>
      (AtomSep.sepExists fun out : Completed51Point =>
        ⌜Completed51Valid out (edAdd P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n))

private theorem addProj_relocs_mem :
    ∀ r ∈ addProjAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ edProjNielsCallOffsets := by
  decide

private theorem addProj_chkShape :
    VDec.V2.checkFnCallSpecShape
      GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsMachCFG
      GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsHints
      GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsIR
      (CallSig.sret 2 576 .sysv).argLocs (CallSig.sret 2 576 .sysv).retLocs = true := by
  decide

private theorem addProj_chkCall_mul (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsMachCFG
      GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsHints 224 .sysv).checkCall
      (some 0) 3 0 (CallSig.sret 2 224 .sysv) false
      ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsMachCFG
        GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsHints 224 .sysv).symSimdSig 0).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

theorem ed_add_proj_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edProjNielsCallOffsets,
      pl.veneerAt
        rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id)
      (CodeAtomLoaded
          rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom
          pl ∗
        ctxMul)
      (edAddProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hvenL : (CodeAtomLoaded addProjAtom pl ∗ ctxMul) ⊢ AtomVeneersLoaded addProjAtom pl :=
    atomVeneersLoaded_of_offsets edProjNielsCallOffsets addProj_relocs_mem hven
  have hMulCtx : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded addProjAtom pl ∗ ctxMul)
        (fe51MulSpec dst pA pB dA dB a b) :=
    fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hMul dst pA pB dA dB a b)
  have hv2 : (CodeAtomLoaded addProjAtom pl ∗ ctxMul) ⊢ FnSpecAt onExit (pl.atomAddr addProjAtom.id)
      (edAddProjNielsCallSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      addProjAtom
      GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsMachCFG
      GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsHints
      GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsIR
      (edAddProjNielsCallSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
      224 (sepConj_elim_left _ _) hvenL
      GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNiels_decompiled
      ?_
      (hstack := by dsimp only [edAddProjNielsCallSpec, CallSpec.sret2, CallSig.sret,
        GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsHints])
      (hnonnull := by decide)
      (hchkShape := addProj_chkShape)
    dsimp only [edAddProjNielsCallSpec]
    v2_start as [#hctx [[%hp [hout [hself hother]]] halloca]]
    rcases hp with ⟨rfl, rfl, rfl, hpt, hn, _hout_bnd, hself_bnd, hother_bnd⟩
    have hab248 : (allocaBase 0).toNat + 248 ≤ Arm64.USER_VA_LIMIT := (hab 0 248 rfl).2
    have hchkM := addProj_chkCall_mul pl
    have haddrM : (VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsMachCFG
        GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNielsHints 224 .sysv).symAddr 0 =
        pl.symAddr fe51MulSym := rfl
    iDestruct (projNiels_alloca_split (allocaBase 0)) with [halloca] as
      [ha0 [ha16 [ha32 [ha40 [ha56 [ha72 [ha80 [ha120 [ha160 [ha200 ha240]]]]]]]]]]
    iDestruct (Entails.of_eq (ed51_split_xy_zt a1 dqSelf pt)) with [hself] as
      [hx0 [hx1 [hx2 [hx3 [hx4 [hy0 [hy1 [hy2 [hy3 [hy4 [hz ht]]]]]]]]]]]
    iDestruct (Entails.of_eq (ptsTo_projNiels51Bytes_eq a2 dqOther n)) with [hother] as
      [hnYpX [hnYmX [hnZ hnT2d]]]
    v2_enter_blk GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNiels_ir_0
    v2_steps_flat
    -- Rejoin `fe51Add pt.X pt.Y` at `allocaBase 0` and `fe51Sub pt.Y pt.X` at `allocaBase 0 + 40`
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
    simp only [lit_bias16_k, lit_mask51, zext64_19,
      bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
    iDestruct (hadd_eq) with [ha0_0 ha0_1 ha16_0 ha16_1 ha32] as hXpY
    conv at hsub_ent => lhs; dsimp only [fe51Sub, Field51Base.fe51WeakReduce]
    iDestruct (hsub_ent) with [ha40_0 ha40_1 ha56_0 ha56_1 ha72] as hYmX
    -- Call 1: PP = (X + Y) * n.Y_plus_X
    iApply (wpOps_call_fe51Mul .full dqOther haddrM hchkM hMulCtx
      (fe51Add_wide_of_tight hpt.1.1 hpt.1.2.1).1 (EdwardsDefs.Fe51Med.toWide hn.1.1))
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab248 (off := 80) (sz := 40),
      by simpa using ab_slot_bnd hab248 (off := 0) (sz := 40),
      by simpa using ptr_off_bnd hother_bnd (off := 0) (sz := 40)⟩
    iSplitL []; · iExact hctx
    iFrame [ha80 hXpY hnYpX]
    iIntros PP %hPP_p hPP hXpY hnYpX
    v2_steps_flat
    -- Call 2: MM = (Y - X) * n.Y_minus_X
    iApply (wpOps_call_fe51Mul .full dqOther haddrM hchkM hMulCtx
      (fe51Sub_props hpt.1.2.1.toWide hpt.1.1.toWide).1.toWide (EdwardsDefs.Fe51Med.toWide hn.1.2.1))
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab248 (off := 120) (sz := 40),
      ab_slot_bnd hab248 (off := 40) (sz := 40), ptr_off_bnd hother_bnd (off := 40) (sz := 40)⟩
    iSplitL []; · iExact hctx
    iFrame [ha120 hYmX hnYmX]
    iIntros MM %hMM_p hMM hYmX hnYmX
    v2_steps_flat
    -- Call 3: TT2d = pt.T * n.T2d
    iApply (wpOps_call_fe51Mul dqSelf dqOther haddrM hchkM hMulCtx
      hpt.1.2.2.2.toWide hn.1.2.2.2.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab248 (off := 160) (sz := 40),
      ptr_off_bnd hself_bnd (off := 120) (sz := 40), ptr_off_bnd hother_bnd (off := 120) (sz := 40)⟩
    iSplitL []; · iExact hctx
    iFrame [ha160 ht hnT2d]
    iIntros TT2d %hTT2d_p hTT2d ht hnT2d
    v2_steps_flat
    -- Call 4: ZZ = pt.Z * n.Z
    iApply (wpOps_call_fe51Mul dqSelf dqOther haddrM hchkM hMulCtx
      hpt.1.2.2.1.toWide hn.1.2.2.1.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab248 (off := 200) (sz := 40),
      ptr_off_bnd hself_bnd (off := 80) (sz := 40), ptr_off_bnd hother_bnd (off := 80) (sz := 40)⟩
    iSplitL []; · iExact hctx
    iFrame [ha200 hz hnZ]
    iIntros ZZ %hZZ_p hZZ hz hnZ
    -- Rejoin inputs early to keep Δs small, then split outputs & sret
    iDestruct (Entails.of_eq (ed51_split_xy_zt a1 dqSelf pt).symm) with
      [hx0 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4 hz ht] as hSelf
    iDestruct (Entails.of_eq (ptsTo_projNiels51Bytes_eq a2 dqOther n).symm) with
      [hnYpX hnYmX hnZ hnT2d] as hOther
    iDestruct (fe51_split_off (allocaBase 0) 80 PP) with [hPP] as [hpp0 [hpp1 [hpp2 [hpp3 hpp4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 120 MM) with [hMM] as [hmm0 [hmm1 [hmm2 [hmm3 hmm4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 160 TT2d) with [hTT2d] as [htt0 [htt1 [htt2 [htt3 htt4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 200 ZZ) with [hZZ] as [hzz0 [hzz1 [hzz2 [hzz3 hzz4]]]]
    iDestruct (completed51Uninit160_split16 a0) with [hout] as
      [hs0 [hs16 [hs32 [hs48 [hs64 [hs80 [hs96 [hs112 [hs128 hs144]]]]]]]]]
    v2_steps_flat
    v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsAddProjNielsDecomp.edwardsAddProjNiels_ir_1
    v2_steps_flat
    -- Rejoin everything & reclaim stack alloca BEFORE `wp_ret` (which consumes `|==>` & frames)
    let outC : Completed51Point :=
      ⟨fe51Sub PP MM, fe51Add MM PP, fe51Add TT2d (fe51Double ZZ), fe51Sub (fe51Double ZZ) TT2d⟩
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
    iDestruct (fe51_join_off (allocaBase 0) 80 PP) with [hpp0 hpp1 hpp2 hpp3 hpp4] as hPP
    iDestruct (fe51_join_off (allocaBase 0) 120 MM) with [hmm0 hmm1 hmm2 hmm3 hmm4] as hMM
    iDestruct (fe51_join_off (allocaBase 0) 160 TT2d) with [htt0 htt1 htt2 htt3 htt4] as hTT2d
    iDestruct (fe51_join_off (allocaBase 0) 200 ZZ) with [hzz0 hzz1 hzz2 hzz3 hzz4] as hZZ
    iMod (fe51_reclaim (allocaBase 0) (fe51Add pt.X pt.Y)) with [hXpY] as hu0
    iMod (fe51_reclaim (allocaBase 0 + 40#64) (fe51Sub pt.Y pt.X)) with [hYmX] as hu40
    iMod (fe51_reclaim (allocaBase 0 + 80#64) PP) with [hPP] as hu80
    iMod (fe51_reclaim (allocaBase 0 + 120#64) MM) with [hMM] as hu120
    iMod (fe51_reclaim (allocaBase 0 + 160#64) TT2d) with [hTT2d] as hu160
    iMod (fe51_reclaim (allocaBase 0 + 200#64) ZZ) with [hZZ] as hu200
    iDestruct (projNiels_alloca_rejoin (allocaBase 0)) with [hu0 hu40 hu80 hu120 hu160 hu200 ha240] as hAlloca
    wp_ret
    have hvalid : Completed51Valid outC (edAdd P Q) := by
      dsimp only [outC]; rw [fe51Add_comm TT2d (fe51Double ZZ)]
      exact edAddProjNiels_completed_valid hpt hn hPP_p.1 hMM_p.1 hTT2d_p.1 hZZ_p.1
        hPP_p.2 hMM_p.2 hTT2d_p.2 hZZ_p.2
    iExists outC; iSplitL []; · iPureIntro; exact hvalid
    iExact hOut
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [edAddProjNielsSpec, edAddProjNielsCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]; exact Entails.rfl

/-! ## 3. `<&EdwardsPoint as Sub<&ProjectiveNielsPoint>>::sub` -/

private def edSubProjNielsCallSpec (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint) : CallSpec :=
  CallSpec.sret2 (stackNeed := 576)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = selfPtr ∧ x1 = otherPtr ∧
        Ed51Valid pt P ∧ ProjNiels51Valid n Q ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n))
    (post := fun _ _ _ =>
      (AtomSep.sepExists fun out : Completed51Point =>
        ⌜Completed51Valid out (edSub P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n))

private theorem subProj_relocs_mem :
    ∀ r ∈ subProjAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ edProjNielsCallOffsets := by
  decide

private theorem subProj_chkShape :
    VDec.V2.checkFnCallSpecShape
      GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsMachCFG
      GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsHints
      GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsIR
      (CallSig.sret 2 576 .sysv).argLocs (CallSig.sret 2 576 .sysv).retLocs = true := by
  decide

private theorem subProj_chkCall_mul (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsMachCFG
      GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsHints 224 .sysv).checkCall
      (some 0) 3 0 (CallSig.sret 2 224 .sysv) false
      ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsMachCFG
        GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsHints 224 .sysv).symSimdSig 0).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

theorem ed_sub_proj_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edProjNielsCallOffsets,
      pl.veneerAt
        rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id)
      (CodeAtomLoaded
          rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom
          pl ∗
        ctxMul)
      (edSubProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hvenL : (CodeAtomLoaded subProjAtom pl ∗ ctxMul) ⊢ AtomVeneersLoaded subProjAtom pl :=
    atomVeneersLoaded_of_offsets edProjNielsCallOffsets subProj_relocs_mem hven
  have hMulCtx : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded subProjAtom pl ∗ ctxMul)
        (fe51MulSpec dst pA pB dA dB a b) :=
    fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hMul dst pA pB dA dB a b)
  have hv2 : (CodeAtomLoaded subProjAtom pl ∗ ctxMul) ⊢ FnSpecAt onExit (pl.atomAddr subProjAtom.id)
      (edSubProjNielsCallSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      subProjAtom
      GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsMachCFG
      GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsHints
      GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsIR
      (edSubProjNielsCallSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
      224 (sepConj_elim_left _ _) hvenL
      GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNiels_decompiled
      ?_
      (hstack := by dsimp only [edSubProjNielsCallSpec, CallSpec.sret2, CallSig.sret,
        GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsHints])
      (hnonnull := by decide)
      (hchkShape := subProj_chkShape)
    dsimp only [edSubProjNielsCallSpec]
    v2_start as [#hctx [[%hp [hout [hself hother]]] halloca]]
    rcases hp with ⟨rfl, rfl, rfl, hpt, hn, _hout_bnd, hself_bnd, hother_bnd⟩
    have hab248 : (allocaBase 0).toNat + 248 ≤ Arm64.USER_VA_LIMIT := (hab 0 248 rfl).2
    have hchkM := subProj_chkCall_mul pl
    have haddrM : (VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsMachCFG
        GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNielsHints 224 .sysv).symAddr 0 =
        pl.symAddr fe51MulSym := rfl
    iDestruct (projNiels_alloca_split (allocaBase 0)) with [halloca] as
      [ha0 [ha16 [ha32 [ha40 [ha56 [ha72 [ha80 [ha120 [ha160 [ha200 ha240]]]]]]]]]]
    iDestruct (Entails.of_eq (ed51_split_xy_zt a1 dqSelf pt)) with [hself] as
      [hx0 [hx1 [hx2 [hx3 [hx4 [hy0 [hy1 [hy2 [hy3 [hy4 [hz ht]]]]]]]]]]]
    iDestruct (Entails.of_eq (ptsTo_projNiels51Bytes_eq a2 dqOther n)) with [hother] as
      [hnYpX [hnYmX [hnZ hnT2d]]]
    v2_enter_blk GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNiels_ir_0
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
    simp only [lit_bias16_k, lit_mask51, zext64_19,
      bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
    iDestruct (hadd_eq) with [ha0_0 ha0_1 ha16_0 ha16_1 ha32] as hXpY
    conv at hsub_ent => lhs; dsimp only [fe51Sub, Field51Base.fe51WeakReduce]
    iDestruct (hsub_ent) with [ha40_0 ha40_1 ha56_0 ha56_1 ha72] as hYmX
    -- Call 1: PM = (X + Y) * n.Y_minus_X
    iApply (wpOps_call_fe51Mul .full dqOther haddrM hchkM hMulCtx
      (fe51Add_wide_of_tight hpt.1.1 hpt.1.2.1).1 (EdwardsDefs.Fe51Med.toWide hn.1.2.1))
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab248 (off := 80) (sz := 40),
      by simpa using ab_slot_bnd hab248 (off := 0) (sz := 40),
      ptr_off_bnd hother_bnd (off := 40) (sz := 40)⟩
    iSplitL []; · iExact hctx
    iFrame [ha80 hXpY hnYmX]
    iIntros PM %hPM_p hPM hXpY hnYmX
    v2_steps_flat
    -- Call 2: MP = (Y - X) * n.Y_plus_X
    iApply (wpOps_call_fe51Mul .full dqOther haddrM hchkM hMulCtx
      (fe51Sub_props hpt.1.2.1.toWide hpt.1.1.toWide).1.toWide (EdwardsDefs.Fe51Med.toWide hn.1.1))
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab248 (off := 120) (sz := 40),
      ab_slot_bnd hab248 (off := 40) (sz := 40),
      by simpa using ptr_off_bnd hother_bnd (off := 0) (sz := 40)⟩
    iSplitL []; · iExact hctx
    iFrame [ha120 hYmX hnYpX]
    iIntros MP %hMP_p hMP hYmX hnYpX
    v2_steps_flat
    -- Call 3: TT2d = pt.T * n.T2d
    iApply (wpOps_call_fe51Mul dqSelf dqOther haddrM hchkM hMulCtx
      hpt.1.2.2.2.toWide hn.1.2.2.2.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab248 (off := 160) (sz := 40),
      ptr_off_bnd hself_bnd (off := 120) (sz := 40), ptr_off_bnd hother_bnd (off := 120) (sz := 40)⟩
    iSplitL []; · iExact hctx
    iFrame [ha160 ht hnT2d]
    iIntros TT2d %hTT2d_p hTT2d ht hnT2d
    v2_steps_flat
    -- Call 4: ZZ = pt.Z * n.Z
    iApply (wpOps_call_fe51Mul dqSelf dqOther haddrM hchkM hMulCtx
      hpt.1.2.2.1.toWide hn.1.2.2.1.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab248 (off := 200) (sz := 40),
      ptr_off_bnd hself_bnd (off := 80) (sz := 40), ptr_off_bnd hother_bnd (off := 80) (sz := 40)⟩
    iSplitL []; · iExact hctx
    iFrame [ha200 hz hnZ]
    iIntros ZZ %hZZ_p hZZ hz hnZ
    -- Rejoin inputs early to keep Δs small, then split outputs & sret
    iDestruct (Entails.of_eq (ed51_split_xy_zt a1 dqSelf pt).symm) with
      [hx0 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4 hz ht] as hSelf
    iDestruct (Entails.of_eq (ptsTo_projNiels51Bytes_eq a2 dqOther n).symm) with
      [hnYpX hnYmX hnZ hnT2d] as hOther
    iDestruct (fe51_split_off (allocaBase 0) 80 PM) with [hPM] as [hpm0 [hpm1 [hpm2 [hpm3 hpm4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 120 MP) with [hMP] as [hmp0 [hmp1 [hmp2 [hmp3 hmp4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 160 TT2d) with [hTT2d] as [htt0 [htt1 [htt2 [htt3 htt4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 200 ZZ) with [hZZ] as [hzz0 [hzz1 [hzz2 [hzz3 hzz4]]]]
    iDestruct (completed51Uninit160_split16 a0) with [hout] as
      [hs0 [hs16 [hs32 [hs48 [hs64 [hs80 [hs96 [hs112 [hs128 hs144]]]]]]]]]
    v2_steps_flat
    v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsSubProjNielsDecomp.edwardsSubProjNiels_ir_1
    v2_steps_flat
    let outC : Completed51Point :=
      ⟨fe51Sub PM MP, fe51Add MP PM, fe51Sub (fe51Double ZZ) TT2d, fe51Add TT2d (fe51Double ZZ)⟩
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
    iDestruct (fe51_join_off (allocaBase 0) 80 PM) with [hpm0 hpm1 hpm2 hpm3 hpm4] as hPM
    iDestruct (fe51_join_off (allocaBase 0) 120 MP) with [hmp0 hmp1 hmp2 hmp3 hmp4] as hMP
    iDestruct (fe51_join_off (allocaBase 0) 160 TT2d) with [htt0 htt1 htt2 htt3 htt4] as hTT2d
    iDestruct (fe51_join_off (allocaBase 0) 200 ZZ) with [hzz0 hzz1 hzz2 hzz3 hzz4] as hZZ
    iMod (fe51_reclaim (allocaBase 0) (fe51Add pt.X pt.Y)) with [hXpY] as hu0
    iMod (fe51_reclaim (allocaBase 0 + 40#64) (fe51Sub pt.Y pt.X)) with [hYmX] as hu40
    iMod (fe51_reclaim (allocaBase 0 + 80#64) PM) with [hPM] as hu80
    iMod (fe51_reclaim (allocaBase 0 + 120#64) MP) with [hMP] as hu120
    iMod (fe51_reclaim (allocaBase 0 + 160#64) TT2d) with [hTT2d] as hu160
    iMod (fe51_reclaim (allocaBase 0 + 200#64) ZZ) with [hZZ] as hu200
    iDestruct (projNiels_alloca_rejoin (allocaBase 0)) with [hu0 hu40 hu80 hu120 hu160 hu200 ha240] as hAlloca
    wp_ret
    have hvalid : Completed51Valid outC (edSub P Q) := by
      dsimp only [outC]; rw [fe51Add_comm TT2d (fe51Double ZZ)]
      exact edSubProjNiels_completed_valid hpt hn hPM_p.1 hMP_p.1 hTT2d_p.1 hZZ_p.1
        hPM_p.2 hMP_p.2 hTT2d_p.2 hZZ_p.2
    iExists outC; iSplitL []; · iPureIntro; exact hvalid
    iExact hOut
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [edSubProjNielsSpec, edSubProjNielsCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]; exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
