/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 2 Part B: Shared Error Tail (`StatesFromPbArm2b`)

Proves the shared error tail (`0x1144..0x11c8 -> 0x286c`) for jump-table Arm `2` (`headerSent`)
in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm2b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_mono_right sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left ptsTo_uninit_of_full
  ptsToUninit_add)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder Error V1State States
  pbToProtoPolyEncoder spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecSliceOwn ProtoPolyEncoderOwn
  SpqrErrorOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec_frameX16 dropGlueSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  ptsTo_leBytes64_pair forget_vec_hdr24 add_ofNat_bound
  ofNat64_eq_iff_of_lt ofNat64_eq_zero_iff_of_lt ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in open_dropVecSlot_in forget_optNiche_none
  cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots SpqrErrWitness
  spqrErrWitness_of_tag_stateDecode spqrErrWitness_of_tag_msgDecode pack_spqrErr_3u64
  exec_err_286c mul24_shift_eq byteVecSlice_cons_to_dropSlot csStatesFrame_step
  csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (NestedVecHeap ProtoPolyEncHeap)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (materialize_u64_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a (bfi_8_56_trunc8 OptEncHeap
  repack_optPolyEnc_some OptDecHeap optDec_some_pure unpack_optDec_some_drop Arm2Env Arm2Goal
  ErrTagOk)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## Shared Error Tail (`0x1144..0x11c8 -> 0x286c`) -/

theorem arm2_err_11b4 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {pa0 sa0 : Nat}
    (e : Arm2Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs) (err : Error) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (htag : ErrTagOk err rb.x23) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x11b4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_bnd := e.hb.sp0_bound
  have hc8_bnd : (sp0 + 0xc8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hs8_bnd : (sretPtr + 8#64).toNat + 0x18 ≤ 2 ^ 64 := add_ofNat_bound e.hb.hsret_bnd (by decide)
  rw [ptsToUninit_add (addr := sp0) (m := 0xc8) (n := 0x848) (by decide),
    ptsToUninit_add (addr := sp0 + 0xc8#64) (m := 8) (n := 0x840) (by decide),
    ptsToUninit_add (addr := sretPtr) (m := 8) (n := 0x398) (by decide),
    ptsToUninit_add (addr := sretPtr + 8#64) (m := 0x18) (n := 0x380) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine materialize_u64_in (sp0 + 0xc8#64) (by sep_frame; exact Entails.rfl) fun wc8 => ?_
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr } := by
    cases rb; dsimp only [sp0] at hsp hx19 ⊢; rw [hsp, hx19]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x286c
  set w0 := rb.x23 &&& 0xff#64 ||| ((rb.x26 &&& 0x00ffffffffffffff#64) <<< 8)
  have hw0_tr : w0.truncate 8 = rb.x23.truncate 8 := bfi_8_56_trunc8 rb.x23 rb.x26
  have hwit : emp ⊢ SpqrErrWitness w0 wc8 rb.x25 err := by
    rcases htag with ⟨rfl, h0⟩ | ⟨rfl, h2⟩
    · exact spqrErrWitness_of_tag_stateDecode w0 wc8 rb.x25 (hw0_tr.trans h0)
    · exact spqrErrWitness_of_tag_msgDecode w0 wc8 rb.x25 (hw0_tr.trans h2)
  have herr_pack := pack_spqrErr_3u64 (sretPtr + 8#64) w0 wc8 rb.x25 err hs8_bnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at herr_pack
  dsimp only [ptsToU64] at herr_pack
  have hpack_sret :
      (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗
        ptsTo (sretPtr + 0x10#64) .full (leBytes64 wc8 ++ leBytes64 rb.x25)) ⊢
      SpqrErrorOwn (sretPtr + 8#64) .full err := by
    rw [ptsTo_leBytes64_pair]
    dsimp only [ptsToU64]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine Entails.trans ?_ herr_pack
    sep_rw [← emp_sepConj (ptsTo (sretPtr + 8#64) .full (leBytes64 w0))]
    sep_rw [hwit]; sep_perm
  refine reaches_rw_in hpack_sret (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (ptsTo_uninit_of_full ((rb0.sp - 0x980#64) + 0xc8#64) (leBytes64 wc8))
    (by sep_frame; exact Entails.rfl) ?_
  simp only [StatesFromPbBase.leBytes64_length]
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xc8 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd0 0x840 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  exact jump_join (exec_err_286c m rb0 _ pbPtr sretPtr pb err pa0 sa0
      (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
      pa sa hcode e.hb.hsp0 e.hb.hsp980 e.hb.hsret_bnd herr (csStatesFrame_step hcsF _)
      rfl rfl rfl hpa hsa)
    (by sep_perm)

private theorem exec_drop_nested_body_1184 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (subSN pa sa : Nat) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ Carbon.ObjLink.CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x1194 = none)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsub : deps.deallocSN ≤ subSN)
    (v0 : List (BitVec 8)) (vs : List (List (BitVec 8)))
    (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx21 : rb.x21 = BitVec.ofNat 64 (v0 :: vs).length) (hx24 : rb.x24 = curPtr + 8#64)
    (h1178 : ∀ rb1 : MachineRegs,
      CsStatesFrame rb0 rb1 → rb1.sp = rb0.sp - 0x980#64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x21 = BitVec.ofNat 64 (v0 :: vs).length → rb1.x22 = rb.x22 →
      rb1.x23 = rb.x23 → rb1.x24 = curPtr + 8#64 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1178#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit curPtr 24 ∗ SpqrByteVecSliceOwn m.Block (curPtr + 24#64) .full vs ∗
          m.Heap pa sa ∗ R_loop) post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1184#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (v0 :: vs) ∗ m.Heap pa sa ∗ R_loop) post := by
  refine reaches_bupd_in (byteVecSlice_cons_to_dropSlot m curPtr v0 vs)
    (by sep_frame; exact Entails.rfl) ?_
  refine open_dropVecSlot_in m curPtr (by sep_frame; exact Entails.rfl)
    fun ic ibuf ilen hcur24 hic63 hibuf_ne _ => ?_
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x21 := BitVec.ofNat 64 (v0 :: vs).length, x24 := curPtr + 8#64 } := by
    cases rb; subst hsp hx21 hx24; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1188; sym_branch hbr_ic
  · have hic0 : ic = 0 := cbz_zero_of_lt hic63 hbr_ic
    subst hic0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_vec_hdr24 curPtr 0#64 ibuf ilen hcur24)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (h1178 _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
  · have hic_ne : ic ≠ 0 := cbz_ne_zero hbr_ic
    simp only [hic_ne, ↓reduceIte]
    sym_steps to 0x1194
    sym_call (dealloc_no_refund_ok deps ibuf ic pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1178
    refine reaches_bupd_in (forget_vec_hdr24 curPtr (BitVec.ofNat 64 ic) ibuf ilen hcur24)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (h1178 _ (csStatesFrame_after_call hcsF hcs_d) rfl rfl rfl rfl rfl rfl rfl)
      (by sep_perm)

private theorem exec_drop_nested_loop_1184 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (subSN pa sa : Nat) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ Carbon.ObjLink.CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x1194 = none)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsub : deps.deallocSN ≤ subSN)
    (v0 : List (BitVec 8)) (vs : List (List (BitVec 8)))
    (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp)
    (hcur_bnd : curPtr.toNat + (v0 :: vs).length * 24 ≤ 2 ^ 64)
    (hlen24 : (v0 :: vs).length * 24 < 2 ^ 63)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx21 : rb.x21 = BitVec.ofNat 64 (v0 :: vs).length) (hx24 : rb.x24 = curPtr + 8#64)
    (hk : ∀ rbEnd : MachineRegs,
      CsStatesFrame rb0 rbEnd → rbEnd.sp = rb0.sp - 0x980#64 →
      rbEnd.x19 = rb.x19 → rbEnd.x20 = rb.x20 → rbEnd.x22 = rb.x22 → rbEnd.x23 = rb.x23 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x119c#64)
        (ctx ∗ regsOwn rbEnd ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit curPtr ((v0 :: vs).length * 24) ∗ m.Heap pa sa ∗ R_loop) post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1184#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (v0 :: vs) ∗ m.Heap pa sa ∗ R_loop) post := by
  induction vs generalizing v0 curPtr rb R_loop with
  | nil =>
    refine exec_drop_nested_body_1184 deps rb0 subSN pa sa hcode hven hsp0_16 hsub
      v0 [] curPtr rb R_loop hcsF hsp hx21 hx24 ?_
    intro rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1
    have hrb1 : rb1 = { rb1 with sp := rb0.sp - 0x980#64, x21 := 1#64, x24 := curPtr + 8#64 } := by
      change rb1.x21 = 1#64 at hx21_1; cases rb1; subst hsp1 hx21_1 hx24_1; rfl
    conv in regsOwn _ => rw [hrb1]
    sym_steps to 0x1180; sym_branch _hbr_eq
    dsimp only [SpqrByteVecSliceOwn]
    exact jump_join (hk _ (csStatesFrame_step hcs1 _) rfl hx19_1 hx20_1 hx22_1 hx23_1)
      (by simp only [List.length_singleton, Nat.one_mul, emp_sepConj]; sep_perm)
  | cons v2 vs2 ih =>
    have hlen_c : (v0 :: v2 :: vs2).length = (v2 :: vs2).length + 1 := rfl
    have hc2 : (v2 :: vs2).length = vs2.length + 1 := rfl
    refine exec_drop_nested_body_1184 deps rb0 subSN pa sa hcode hven hsp0_16 hsub
      v0 (v2 :: vs2) curPtr rb R_loop hcsF hsp hx21 hx24 ?_
    intro rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1
    have hrb1 : rb1 =
        { rb1 with
          sp := rb0.sp - 0x980#64, x21 := BitVec.ofNat 64 ((v2 :: vs2).length + 1),
          x24 := curPtr + 8#64 } := by
      cases rb1; rw [hlen_c] at hx21_1; subst hsp1 hx21_1 hx24_1; rfl
    conv in regsOwn _ => rw [hrb1]
    have hsub1 : BitVec.ofNat 64 ((v2 :: vs2).length + 1) - 1#64 = BitVec.ofNat 64 (v2 :: vs2).length := by
      rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
    sym_steps to 0x1180
    rw [hlen_c] at hlen24 hcur_bnd
    sym_branch hbr_eq
    · exfalso
      rw [hc2] at hlen24
      have heq1 : vs2.length + 1 + 1 = 1 :=
        (ofNat64_eq_iff_of_lt (by omega) (by decide)).mp (beq_iff_eq.mp hbr_eq)
      omega
    · have hnext_bnd : (curPtr + 24#64).toNat + (v2 :: vs2).length * 24 ≤ 2 ^ 64 := by
        rw [hc2] at hcur_bnd ⊢
        rw [BitVec.toNat_add_of_lt (by change curPtr.toNat + 24 < 2 ^ 64; omega)]
        change curPtr.toNat + 24 + (vs2.length + 1) * 24 ≤ 2 ^ 64; omega
      have hx24_next : curPtr + BitVec.ofNat 64 (8 + 24) = (curPtr + 24#64) + 8#64 := by bv_omega
      refine jump_join
        (ih v2 (curPtr + 24#64) _ (ptsToUninit curPtr 24 ∗ R_loop)
          hnext_bnd (by omega) (csStatesFrame_step hcs1 _) rfl hsub1 hx24_next
          fun rbEnd hcsE hspE hx19E hx20E hx22E hx23E => ?_)
        (by sep_perm)
      have hm24 : (ptsToUninit curPtr 24 ∗ ptsToUninit (curPtr + 24#64) ((v2 :: vs2).length * 24)) =
          ptsToUninit curPtr ((v0 :: v2 :: vs2).length * 24) := by
        rw [← ptsToUninit_add (by rw [hc2] at hlen24 ⊢; omega)]
        congr 1; rw [hc2, hlen_c]; omega
      refine reaches_rw_in (Entails.of_eq hm24) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join
        (hk rbEnd hcsE hspE (hx19E.trans hx19_1) (hx20E.trans hx20_1)
          (hx22E.trans hx22_1) (hx23E.trans hx23_1))
        (by sep_perm)

theorem arm2_err_1164 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {pa0 sa0 : Nat}
    (e : Arm2Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs) (err : Error)
    (dpb : PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8)) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (htag : ErrTagOk err rb.x23) (h32 : src32.length = 32)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = w22)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1164#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x418 ∗ ptsToU64 (sp0 + 0x418#64) .full w22 ∗
        ptsTo (sp0 + 0x420#64) .full src32 ∗ ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        OptDecHeap m.Block (some dpb) w22 src32 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16; have hsp0_bnd := e.hb.sp0_bound
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hven94 := e.hpl.ven_states_from_pb 0x1194 (by decide)
  have _hvenb0 := e.hpl.ven_states_from_pb 0x11b0 (by decide)
  have h418_24 : (sp0 + 0x418#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  refine reaches_rw_in (unpack_optDec_some_drop m.Block (sp0 + 0x420#64) dpb w22 src32 h32)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [NestedVecHeap]
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun cap => Reaches.exists_left fun bufPtr =>
    Reaches.exists_left fun ⟨hle, hc24, hne, _hal, hbnd⟩ =>
    Reaches.exists_left fun ⟨hc63, hw22⟩ => ?_
  subst hw22
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x22 := BitVec.ofNat 64 cap } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx22 ⊢; rw [hsp, hx19, hx22]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x116c
  have h430_un : ptsTo ((rb0.sp - 0x980#64) + 0x430#64) .full (src32.drop 16) ⊢
      |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x430#64) 16 := by
    have hl : (src32.drop 16).length = 16 := by simp [List.length_drop, h32]
    simpa [hl] using ptsTo_uninit_of_full ((rb0.sp - 0x980#64) + 0x430#64) (src32.drop 16)
  refine reaches_bupd_in h430_un (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in
    (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x418#64) (BitVec.ofNat 64 cap) bufPtr
      (BitVec.ofNat 64 dpb.pts.length) h418_24)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x418 24 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x430 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x440 0x4d0 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  suffices h119c : ∀ rbM : MachineRegs,
      CsStatesFrame rb0 rbM → rbM.sp = rb0.sp - 0x980#64 →
      rbM.x19 = sretPtr → rbM.x20 = bufPtr → rbM.x22 = BitVec.ofNat 64 cap →
      rbM.x23 = rb.x23 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x119c#64)
        (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (cap * 24) ∗ m.Block bufPtr (cap * 24)) ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
        (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) by
    sym_branch hbr_len
    · have hv0 : dpb.pts.length = 0 := cbz_zero_of_lt (by omega) hbr_len
      have hvnil : dpb.pts = [] := List.eq_nil_of_length_eq_zero hv0
      rw [hvnil]; simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
      by_cases hc0 : cap = 0
      · subst hc0
        exact jump_join (h119c _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl)
          (by simp only [↓reduceIte]; sep_perm)
      · simp only [hc0, ↓reduceIte, SpqrByteVecSliceOwn, emp_sepConj]
        exact jump_join (h119c _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl)
          (by simp only [hc0, ↓reduceIte]; sep_perm)
    · have hv_ne : dpb.pts.length ≠ 0 := cbz_ne_zero hbr_len
      have hc_ne : cap ≠ 0 := by omega
      rcases hpts : dpb.pts with _ | ⟨v0, vs⟩
      · exact absurd (by simp [hpts]) hv_ne
      · simp only [hc_ne, ↓reduceIte]
        sym_steps to 0x1184
        refine jump_join
          (exec_drop_nested_loop_1184 deps rb0 (statesSubStackNeed deps) pa sa hcode hven94 hsp0_16 hsub
            v0 vs bufPtr _
            (ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
              StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((v0 :: vs).length * 24))
                ((cap - (v0 :: vs).length) * 24) ∗
              m.Block bufPtr (cap * 24) ∗ ptsToUninit pbPtr 0xe0)
            (by rw [← hpts]; omega) (by rw [← hpts]; omega)
            (csStatesFrame_step hcsF _) rfl (by rw [← hpts]) rfl
            fun rbE hcsE hspE hx19E hx20E hx22E hx23E => ?_)
          (by sep_perm)
        have hm : (ptsToUninit bufPtr ((v0 :: vs).length * 24) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 ((v0 :: vs).length * 24))
              ((cap - (v0 :: vs).length) * 24)) =
            ptsToUninit bufPtr (cap * 24) := by
          rw [← ptsToUninit_add (by rw [← hpts]; omega)]; congr 1; rw [← hpts]; omega
        refine reaches_rw_in (Entails.of_eq hm) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join (h119c rbE hcsE hspE hx19E hx20E hx22E hx23E)
          (by simp only [hc_ne, ↓reduceIte]; sep_perm)
  intro rbM hcsM hspM hx19M hx20M hx22M hx23M
  have hrbM : rbM =
      { rbM with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufPtr,
        x22 := BitVec.ofNat 64 cap, x23 := rb.x23 } := by
    cases rbM; subst hspM hx19M hx20M hx22M hx23M; rfl
  conv in regsOwn _ => rw [hrbM]
  sym_steps to 0x119c; sym_branch hbr_cap
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff_of_lt hc63).mp (beq_iff_eq.mp hbr_cap)
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    exact jump_join (arm2_err_11b4 e _ err pa sa herr htag (csStatesFrame_step hcsM _) rfl rfl hpa hsa)
      (by sep_perm)
  · have hc_ne : cap ≠ 0 := cbz_ne_zero hbr_cap
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x11b0
    rw [mul24_shift_eq hc24]
    sym_call (dealloc_no_refund_ok deps bufPtr (cap * 24) pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    exact jump_join (arm2_err_11b4 e _ err pa sa herr htag
        (csStatesFrame_after_call (csStatesFrame_step hcsM _) hcs_d) rfl rfl hpa hsa)
      (by sep_perm)

theorem arm2_err_115c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {pa0 sa0 : Nat}
    (e : Arm2Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs) (err : Error)
    (w22 : BitVec 64) (src32 : List (BitVec 8)) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (htag : ErrTagOk err rb.x23) (h32 : src32.length = 32)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = w22)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x115c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x418 ∗ ptsToU64 (sp0 + 0x418#64) .full w22 ∗
        ptsTo (sp0 + 0x420#64) .full src32 ∗ ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        OptDecHeap m.Block v.receivingCt1 w22 src32 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x22 := w22 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx22 ⊢; rw [hsp, hx19, hx22]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases hdec : v.receivingCt1 with _ | dpb
  · dsimp only [OptDecHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜w22 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hw22 => ?_)
    subst hw22
    sym_steps to 0x11b4
    refine reaches_bupd_in
      (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x418#64) vecNoneNicheWord src32 0x28 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x418 0x28 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x440 0x4d0 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_11b4 e _ err pa sa herr htag (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by sep_perm)
  · refine reaches_rw_in (optDec_some_pure m.Block dpb w22 src32) (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜∃ cap0 : Nat, cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0 ∧
          word32OfBytesLE (readSlice src32 16 4) 0 = dpb.ptsNeeded⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨cap0, hc0, hw22, _⟩ => ?_)
    subst hw22
    sym_steps to 0x1160; sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 hc0 ((cmn_minus1_beq_iff _).mp hcond)
    · exact jump_join (arm2_err_1164 e _ err dpb (BitVec.ofNat 64 cap0) src32 pa sa herr htag h32
          (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
        (by sep_perm)

theorem arm2_err_1144 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {pa0 sa0 : Nat}
    (e : Arm2Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs) (err : Error)
    (wEnc0 w22 : BitVec 64) (src48 src32 : List (BitVec 8)) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (htag : ErrTagOk err rb.x23) (h48 : src48.length = 48) (h32 : src32.length = 32)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = w22)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1144#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x3e0 ∗ ptsToU64 (sp0 + 0x3e0#64) .full wEnc0 ∗
        ptsTo (sp0 + 0x3e8#64) .full src48 ∗ ptsToU64 (sp0 + 0x418#64) .full w22 ∗
        ptsTo (sp0 + 0x420#64) .full src32 ∗ ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16; have hsp0_bnd := e.hb.sp0_bound
  have h3e0_bnd : (sp0 + 0x3e0#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x22 := w22 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx22 ⊢; rw [hsp, hx19, hx22]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases hsnd : v.sendingEk with _ | epb
  · dsimp only [OptEncHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜wEnc0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hwEnc0 => ?_)
    subst hwEnc0
    sym_steps to 0x115c
    refine reaches_bupd_in
      (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x3e0#64) vecNoneNicheWord src48 0x38 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x3e0 0x38 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_115c e _ err w22 src32 pa sa herr htag h32
        (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by sep_perm)
  · have hpack := repack_optPolyEnc_some m.Block ((rb0.sp - 0x980#64) + 0x3e0#64) epb wEnc0 src48 h3e0_bnd h48
    dsimp only [OptEncHeap]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.mono_pre
      (show _ ⊢ ⌜cap0 < 2 ^ 63 ∧ wEnc0 = BitVec.ofNat 64 cap0⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨hc0, hwEnc0⟩ => ?_)
    subst hwEnc0
    have hsn : deps.dropProtoEncSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    have _hven := e.hpl.ven_states_from_pb 0x1158 (by decide)
    sym_steps to 0x114c; sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 hc0 ((cmn_minus1_beq_iff _).mp hcond)
    · have hpack0 : (ptsToU64 ((rb0.sp - 0x980#64) + 0x3e0#64) .full (BitVec.ofNat 64 cap0) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x3e8#64) .full src48 ∗
          ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)) ⊢
          ProtoPolyEncoderOwn m.Block ((rb0.sp - 0x980#64) + 0x3e0#64) .full (pbToProtoPolyEncoder epb) := by
        refine Entails.trans ?_ hpack; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_); dsimp only [OptEncHeap]
        refine Entails.trans ?_ (sepExists_intro _ cap0)
        exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl
      refine reaches_rw_in hpack0 (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1158
      sym_call (deps.drop_proto_poly_enc_ok ((rb0.sp - 0x980#64) + 0x3e0#64) (pbToProtoPolyEncoder epb) pa sa)
      have hcs_d := ‹CalleeSavedPreserved _ _›
      have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_d
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun physAfter => Reaches.mono_pre
        (show _ ⊢ ⌜pa ≤ physAfter⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun hpa_after => ?_)
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x3e0 0x38 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (arm2_err_115c e _ err w22 src32 physAfter sa herr
          htag h32 hcs1 rfl rfl rfl (by omega) hsa)
        (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm2b
