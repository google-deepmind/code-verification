/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionMerge4a
import LibsignalBinary.Proofs.Protocol.SessionMerge4c
import LibsignalBinary.Proofs.Protocol.SessionRecord6b
import LibsignalBinary.Proofs.Protocol.SessionRecord6c
import LibsignalBinary.Proofs.Protocol.SessionRecord6g

/-!
# `SessionRecord::deserialize` Outer Key Validation & Tag Dispatch (`P055`, `Protocol.SessionRecord6h`)

Proves `err0_to_box4` and `p055_outer_key_validate_at_0d8` (`+0x0d8..+0x1ec`, `+0x3f8..+0x42c`)
parameterized over `RecordDeserEnv` for [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6h

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails Reaches
  regsOwn ptsTo ptsToU64 ptsToUninit CodeAtomLoaded ptsTo_append)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord ProstDecodeErrorBoxOwn
  ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP decodeSubmessageLoop
  skipUnknownAt decodeKey_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  prostDecodeErrLe_of_err0 prostDecodeErrLe_to_box4 prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeSubStack
  reaches_materialize_any uninit_split
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (reaches_forget_cursor)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (mov_w_trunc8 mov_w_trunc32)
open LibsignalBinary.Proofs.Protocol.SessionMerge4c (ubfm_self ubfm_self_and)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  FILE_CAP sessionRecordDeserializeAtom mergeRecordField)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  P055SavedRegs p055SavedRegs_call P055SavedArea P055Post p055_sp_facts)
open LibsignalBinary.Proofs.Protocol.SessionRecord6b (p055SavedRegs_sret p055_err_at_430)
open LibsignalBinary.Proofs.Protocol.SessionRecord6c (p055_err_kind_at_420)
open LibsignalBinary.Proofs.Protocol.SessionRecord6d (
  optSsMaxVecLen RecordDeserEnv reaches_exit_err_heap reaches_exit_err_tier p055_tag2_at_180)
open LibsignalBinary.Proofs.Protocol.SessionRecord6g (p055_tag1_at_104)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30)
open LibsignalBinary.Generated.Protocol (cst16_off250Atom)

attribute [local simp]
  ubfm_self ubfm_self_and mov_w_trunc8 mov_w_trunc32
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30
attribute [local irreducible] chainMergeSubStack sessDeserSubStack

/-- Weakens `ProstDecodeErr0Own` (`maxDepth = 0`) to `ProstDecodeErrorBoxOwn block 4 p`. -/
theorem err0_to_box4 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    ProstDecodeErr0Own block p ⊢ ProstDecodeErrorBoxOwn block 4 p :=
  Entails.trans (prostDecodeErrLe_of_err0 block 0 p) (prostDecodeErrLe_to_box4 block 0 p)

set_option maxHeartbeats 400000 in
/-- Unified outer key validation & tag dispatch at `+0x0d8..+0x1ec` parameterized over
`RecordDeserEnv`. -/
theorem p055_outer_key_validate_at_0d8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) {physOut slotsOut : Nat}
    (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)
    (rb0 : MachineRegs) (fuel : Nat)
    (sretPtr slicePtr key : BitVec 64) (dqSlice : Dfrac) (bs cur bs1 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (paCur saCur : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hbs_fc : bs.length ≤ FILE_CAP) (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hprev_cap : prev.length + cur.length ≤ FILE_CAP)
    (hcurr_cap : optSsMaxVecLen curr + cur.length ≤ FILE_CAP)
    (hne_cur : cur ≠ []) (hdv : decodeVarint cur = some (key, bs1))
    (hpa_in : genLoopCost mergeRecordField R.recordFieldP R.errP
        0 (fuel + 1) (prev, curr) cur ≤ paCur)
    (hsa_in : genLoopCost mergeRecordField R.recordFieldS R.errS
        0 (fuel + 1) (prev, curr) cur ≤ saCur)
    (herr_none : decodeSubmessageLoop mergeRecordField 0 (fuel + 1) (prev, curr) cur = none →
      optRes = none)
    (herr_pa : decodeSubmessageLoop mergeRecordField 0 (fuel + 1) (prev, curr) cur = none →
      R.floorP ≤ paCur - genLoopCost mergeRecordField R.recordFieldP R.errP
        0 (fuel + 1) (prev, curr) cur)
    (herr_sa : decodeSubmessageLoop mergeRecordField 0 (fuel + 1) (prev, curr) cur = none →
      R.floorS ≤ saCur - genLoopCost mergeRecordField R.recordFieldS R.errS
        0 (fuel + 1) (prev, curr) cur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr)
    (hx20 : r.x20 = key) (hx21 : r.x21 = rb0.sp - 1904#64 + 1040#64)
    (hx22 : r.x22 = 1#64) (hx23 : r.x23 = 24#64) (hx24 : r.x24 = 8#64) (hx25 : r.x25 = vecNoneNicheWord)
    (hk_step : ∀ (rOk : MachineRegs) (prev' : List (List (BitVec 8)))
        (curr' : Option ProtoSessionData) (bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) →
      mergeRecordField (prev, curr) tag wt bs1 = some ((prev', curr'), bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) →
      P055SavedRegs rb0 rOk → rOk.x21 = rb0.sp - 1904#64 + 1040#64 →
      rOk.x22 = 1#64 → rOk.x23 = 24#64 → rOk.x24 = 8#64 → rOk.x25 = vecNoneNicheWord →
      paCur - R.recordFieldP (prev, curr) tag wt bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) tag wt bs1 ≤ saNext →
      let sp0 := rb0.sp - 1904#64
      Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x1ec#64)
        (ctx ∗ regsOwn rOk ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
          ptsTo sp0 .full cst16_off250Atom.bytes ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
          SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev' curr' ∗
          ptsToUninit (sp0 + 1408#64) 368 ∗
          ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
          ptsTo slicePtr dqSlice bs ∗ R.Heap paNext saNext)
        (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut)) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x0d8#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full cst16_off250Atom.bytes ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
        SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗
        ptsToUninit (sp0 + 1408#64) 368 ∗
        ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice bs ∗ R.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have hbs_cap : bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbounds := sessDeserSubStack_bounds m
  have h1904_eq := hbounds.1; have hst_skip := hbounds.2.2.2.1
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hv1e4 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x1e4
  have hcur_pos : 0 < cur.length := List.length_pos_iff.mpr hne_cur
  have hnle0 : ¬ cur.length ≤ 0 := by omega
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x19 := sretPtr, x20 := key, x21 := sp0 + 1040#64,
      x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord,
      x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx20 hx21 hx22 hx23 hx24 hx25 ⊢
    subst hsp_r hx29_r hx20 hx21 hx22 hx23 hx24 hx25; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
  sym_steps to 0x0dc; sym_branch hhi32
  · have hdk_n := decodeKey_none_of_hi32 hdv hhi32
    simp only [decodeSubmessageLoop, genLoopCost, hnle0, ↓reduceIte,
      hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
    refine reaches_exit_err_heap R
      (by sep_frame; exact Entails.rfl)
      (by clear *- hpa_in herr_pa; omega) (by clear *- hsa_in herr_sa; omega)
      fun paE saE hpaE hsaE => ?_
    refine reaches_forget_cursor (sp0 + 1776#64) (sp0 + 1024#64) _ bs1
      (by sep_frame; exact Entails.rfl) ?_
    rw [show ptsToUninit (sp0 + 1408#64) 368 =
          ptsToUninit (sp0 + 1408#64) 8 ∗ ptsToUninit (sp0 + 1416#64) 8 ∗
          ptsToUninit (sp0 + 1424#64) 32 ∗ ptsToUninit (sp0 + 1456#64) 320 by
        rw [uninit_split sp0 1408 8 1776 (by decide) (by omega),
            uninit_split sp0 1416 8 1776 (by decide) (by omega),
            uninit_split sp0 1424 32 1776 (by decide) (by omega)]]
    refine reaches_materialize_any (sp0 + 1424#64) 32 (by sep_frame; exact Entails.rfl)
      fun tail32 ht32 => ?_
    sym_steps to 0x420; sym_bind_regs r420
    let tail40 := leBytes64 key ++ tail32
    have hj40 : (ptsToU64 (sp0 + 1416#64) .full key ∗ ptsTo (sp0 + 1424#64) .full tail32) =
        ptsTo (sp0 + 1416#64) .full tail40 := by
      dsimp only [ptsToU64, tail40]; symm
      rw [ptsTo_append (bs1 := leBytes64 key) (bs2 := tail32) (by simp [ht32])]
      simp only [Carbon.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hj40]
    exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
      (p055_err_kind_at_420 (r := r420) m R.hext_m rb0 sretPtr slicePtr
        0x8000000000000004#64 dqSlice tail40 bs prev curr optRes cst16_off250Atom.bytes
        (sp0 + 1024#64) paE saE physOut slotsOut hsp0 hsp_sn hsret368 (by decide)
        (by simp [tail40, ht32])
        (prostKindNonOwning_of_word tail40 (by simp [tail40, ht32]) (k := 4) (by decide) rfl)
        herr_none (by clear *- hpaE; omega) (by clear *- hsaE; omega)
        (by clear *- hpaE; omega) (by clear *- hsaE; omega)
        hpl hcode halloc hro hrt hm (p055SavedRegs_sret r420 hs hx8_rb0) hx8_rb0 rfl)
  · have hhi32' : (key >>> 32 != 0#64) = false := by clear *- hhi32; simp at hhi32; rw [hhi32]; rfl
    sym_steps to 0x0e8; sym_branch hge6
    · have hdk_n := decodeKey_none_of_wt_ge6 hdv hhi32' (by simpa using hge6)
      simp only [decodeSubmessageLoop, genLoopCost, hnle0, ↓reduceIte,
        hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
      refine reaches_exit_err_heap R
        (by sep_frame; exact Entails.rfl)
        (by clear *- hpa_in herr_pa; omega) (by clear *- hsa_in herr_sa; omega)
        fun paE saE hpaE hsaE => ?_
      refine reaches_forget_cursor (sp0 + 1776#64) (sp0 + 1024#64) _ bs1
        (by sep_frame; exact Entails.rfl) ?_
      rw [show ptsToUninit (sp0 + 1408#64) 368 =
            ptsToUninit (sp0 + 1408#64) 8 ∗ ptsToUninit (sp0 + 1416#64) 8 ∗
            ptsToUninit (sp0 + 1424#64) 32 ∗ ptsToUninit (sp0 + 1456#64) 320 by
          rw [uninit_split sp0 1408 8 1776 (by decide) (by omega),
              uninit_split sp0 1416 8 1776 (by decide) (by omega),
              uninit_split sp0 1424 32 1776 (by decide) (by omega)]]
      refine reaches_materialize_any (sp0 + 1424#64) 32 (by sep_frame; exact Entails.rfl)
        fun tail32 ht32 => ?_
      sym_steps to 0x420; sym_bind_regs r420
      let tail40 := leBytes64 (key &&& 0x7#64) ++ tail32
      have hj40 : (ptsToU64 (sp0 + 1416#64) .full (key &&& 0x7#64) ∗
          ptsTo (sp0 + 1424#64) .full tail32) = ptsTo (sp0 + 1416#64) .full tail40 := by
        dsimp only [ptsToU64, tail40]; symm
        rw [ptsTo_append (bs1 := leBytes64 (key &&& 0x7#64)) (bs2 := tail32) (by simp [ht32])]
        simp only [Carbon.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq hj40]
      exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
        (p055_err_kind_at_420 (r := r420) m R.hext_m rb0 sretPtr slicePtr
          0x8000000000000003#64 dqSlice tail40 bs prev curr optRes cst16_off250Atom.bytes
          (sp0 + 1024#64) paE saE physOut slotsOut hsp0 hsp_sn hsret368 (by decide)
          (by simp [tail40, ht32])
          (prostKindNonOwning_of_word tail40 (by simp [tail40, ht32]) (k := 3) (by decide) rfl)
          herr_none (by clear *- hpaE; omega) (by clear *- hsaE; omega)
          (by clear *- hpaE; omega) (by clear *- hsaE; omega)
          hpl hcode halloc hro hrt hm (p055SavedRegs_sret r420 hs hx8_rb0) hx8_rb0 rfl)
    · have hlt6 : key &&& 0x7#64 < 6#64 := by clear *- hge6; simp at hge6; exact hge6
      sym_steps to 0x0f0; sym_branch htag0
      · have htag0' : (key.truncate 32 >>> 3 == 0#32) = true := by
          clear *- htag0; simp at htag0 ⊢; bv_omega
        have hdk_n := decodeKey_none_of_tag0 hdv hhi32' hlt6 htag0'
        simp only [decodeSubmessageLoop, genLoopCost, hnle0, ↓reduceIte,
          hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        refine reaches_exit_err_heap R
          (by sep_frame; exact Entails.rfl)
          (by clear *- hpa_in herr_pa; omega) (by clear *- hsa_in herr_sa; omega)
          fun paE saE hpaE hsaE => ?_
        refine reaches_forget_cursor (sp0 + 1776#64) (sp0 + 1024#64) _ bs1
          (by sep_frame; exact Entails.rfl) ?_
        rw [show ptsToUninit (sp0 + 1408#64) 368 =
              ptsToUninit (sp0 + 1408#64) 8 ∗ ptsToUninit (sp0 + 1416#64) 40 ∗
              ptsToUninit (sp0 + 1456#64) 320 by
            rw [uninit_split sp0 1408 8 1776 (by decide) (by omega),
                uninit_split sp0 1416 40 1776 (by decide) (by omega)]]
        refine reaches_materialize_any (sp0 + 1416#64) 40 (by sep_frame; exact Entails.rfl)
          fun tail40 ht40 => ?_
        sym_steps to 0x420; sym_bind_regs r420
        exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
          (p055_err_kind_at_420 (r := r420) m R.hext_m rb0 sretPtr slicePtr
            0x8000000000000005#64 dqSlice tail40 bs prev curr optRes cst16_off250Atom.bytes
            (sp0 + 1024#64) paE saE physOut slotsOut hsp0 hsp_sn hsret368 (by decide) ht40
            (prostKindNonOwning_of_word tail40 ht40 (k := 5) (by decide) rfl)
            herr_none (by clear *- hpaE; omega) (by clear *- hsaE; omega)
            (by clear *- hpaE; omega) (by clear *- hsaE; omega)
            hpl hcode halloc hro hrt hm (p055SavedRegs_sret r420 hs hx8_rb0) hx8_rb0 rfl)
      · have htag_nz : (key.truncate 32 >>> 3 == 0#32) = false := by
          clear *- htag0; simp at htag0 ⊢; bv_omega
        obtain ⟨wt, hwt_eq, htag_eq, htag1, htag29, hdk_s⟩ :=
          decodeKey_some_of_valid hdv hhi32' hlt6 htag_nz
        obtain ⟨k1, hk1_pos, hk1_le, hbs1_cur, _, _⟩ := decodeKey_some_drop hdk_s
        have hbs1_cur_le : bs1.length ≤ cur.length := by rw [hbs1_cur, List.length_drop]; omega
        simp only [decodeSubmessageLoop, genLoopCost, hnle0, ↓reduceIte,
          hdk_s] at hpa_in hsa_in herr_none herr_pa herr_sa
        have hx0_wt : key &&& 0x7#64 = BitVec.ofNat 64 wt.toNat := hwt_eq
        have hw1_eq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3) =
            BitVec.ofNat 32 (key.toNat / 8) := by rw [← htag_eq]; clear *- ; bv_omega
        have htag32 : key.toNat / 8 < 2 ^ 32 := Nat.lt_trans htag29 (by decide)
        sym_steps to 0x0f8; sym_branch hbeq2
        · have htag_is2 : key.toNat / 8 = 2 := by
            have hb : BitVec.ofNat 32 (key.toNat / 8) = 2#32 := by
              rw [← hw1_eq]; simpa [beq_iff_eq] using hbeq2
            have ht := congrArg BitVec.toNat hb
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag32] at ht
          rw [htag_is2] at hdk_s hpa_in hsa_in herr_none herr_pa herr_sa
          sym_bind_regs r180
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
            (p055_tag2_at_180 (r := r180) m R rb0 wt sretPtr slicePtr dqSlice
              bs bs1 prev curr optRes cst16_off250Atom.bytes paCur saCur
              hsp0 hsp_sn hsret368 (by decide) (by omega) hbs_cap hbnd hbs1_le hbs1_drop
              (by clear *- hpa_in; omega) (by clear *- hsa_in; omega)
              (fun hm_n => herr_none (by simp [hm_n]))
              (fun hm_n => by
                have hp := herr_pa (by simp [hm_n]); simp only [hm_n] at hp; clear *- hp; omega)
              (fun hm_n => by
                have hs0 := herr_sa (by simp [hm_n]); simp only [hm_n] at hs0; clear *- hs0; omega)
              hpl hcode halloc hro hrt hm (p055SavedRegs_sret r180 hs hx8_rb0) hx8_rb0 hx0_wt
              rfl rfl rfl rfl rfl
              (fun rOk valBs bs2 paN saN hm_ok hbs2_le hbs2_drop hsOk
                  h21Ok h22Ok h23Ok h24Ok h25Ok hpaN hsaN =>
                hk_step rOk (prev ++ [valBs]) curr bs2 2 wt paN saN hdk_s hm_ok hbs2_le hbs2_drop
                  hsOk h21Ok h22Ok h23Ok h24Ok h25Ok hpaN hsaN))
        · have htag_ne2 : key.toNat / 8 ≠ 2 := by
            intro heq
            have hb : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3) = 2#32 := by
              rw [hw1_eq, heq]
            simp [hb] at hbeq2
          sym_steps to 0x100; sym_branch hbne1
          · have htag_ne1 : key.toNat / 8 ≠ 1 := by
              intro heq
              have hb : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3) = 1#32 := by
                rw [hw1_eq, heq]
              simp [hb] at hbne1
            have hmrf_eq : mergeRecordField (prev, curr) (key.toNat / 8) wt bs1 =
                (skipUnknownAt 100 (key.toNat / 8) wt bs1).map (fun r => ((prev, curr), r)) := by
              unfold mergeRecordField
              split
              · exact absurd ‹_› htag_ne1
              · exact absurd ‹_› htag_ne2
              · rfl
            have hrf_p : R.recordFieldP (prev, curr) (key.toNat / 8) wt bs1 = R.errP := by
              unfold RecordDeserEnv.recordFieldP
              split
              · exact absurd ‹_› htag_ne1
              · exact absurd ‹_› htag_ne2
              · rfl
            have hrf_s : R.recordFieldS (prev, curr) (key.toNat / 8) wt bs1 = R.errS := by
              unfold RecordDeserEnv.recordFieldS
              split
              · exact absurd ‹_› htag_ne1
              · exact absurd ‹_› htag_ne2
              · rfl
            sym_steps to 0x1e4
            have hwt_tr : BitVec.truncate 8 (key &&& 0x7#64) = BitVec.ofNat 8 wt.toNat := by
              rw [hwt_eq]; cases wt <;> rfl
            have ho1776 : (sp0 + 1808#64) - 32#64 = sp0 + 1776#64 := by clear *- ; bv_omega
            have hpa_sk : R.errP ≤ paCur := by rw [hrf_p] at hpa_in; omega
            have hsa_sk : R.errS ≤ saCur := by rw [hrf_s] at hsa_in; omega
            sym_call (R.sub_skip_field_ok wt (key.toNat / 8) 100
              (sp0 + 1776#64) (sp0 + 1024#64) slicePtr dqSlice bs bs1 paCur saCur)
            have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
            cases hsk : skipUnknownAt 100 (key.toNat / 8) wt bs1 with
            | some bs2 =>
              dsimp only
              sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
              rw [hx0_0]; sym_steps to 0x1ec; sym_bind_regs rOk
              have hm_ok : mergeRecordField (prev, curr) (key.toNat / 8) wt bs1 =
                  some ((prev, curr), bs2) := by rw [hmrf_eq, hsk]; rfl
              exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
                (hk_step rOk prev curr bs2 (key.toNat / 8) wt paCur saCur
                  hdk_s hm_ok hbs2_le hbs2_drop (p055SavedRegs_sret rOk hs1 hx8_rb0)
                  rfl rfl rfl rfl rfl (Nat.sub_le _ _) (Nat.sub_le _ _))
            | none =>
              dsimp only
              sym_open_inv as ⟨hx0_nz⟩
              have hm_n : mergeRecordField (prev, curr) (key.toNat / 8) wt bs1 = none := by
                rw [hmrf_eq, hsk]; rfl
              have hres_n := herr_none (by simp [hm_n])
              have hpa_out_n := herr_pa (by simp [hm_n])
              have hsa_out_n := herr_sa (by simp [hm_n])
              simp only [hm_n, hrf_p, hrf_s, Nat.add_zero] at hpa_in hsa_in hpa_out_n hsa_out_n
              refine reaches_exit_err_tier R
                (by sep_frame; exact Entails.rfl) (by decide)
                (by clear *- hsumP hpa_in hpa_out_n; omega)
                (by clear *- hsumS hsa_in hsa_out_n; omega)
                fun paE saE hpaE hsaE => ?_
              sym_branch hcbnz0
              · sym_steps to 0x430; sym_bind_regs r430
                sep_rw [err0_to_box4 m.Block rb_ret.x0]
                exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
                  (p055_err_at_430 (r := r430) m rb0 sretPtr slicePtr rb_ret.x0 dqSlice bs
                    prev curr optRes cst16_off250Atom.bytes (sp0 + 1024#64)
                    paE saE physOut slotsOut hsp0 hsp_sn hsret368 (by decide) hres_n
                    (by clear *- hpaE; omega) (by clear *- hsaE; omega)
                    hpl hcode halloc hro hrt hm (p055SavedRegs_sret r430 hs1 hx8_rb0) hx8_rb0 rfl)
              · exact absurd (by simpa using hcbnz0) hx0_nz
          · have htag_is1 : key.toNat / 8 = 1 := by
              have hb : BitVec.ofNat 32 (key.toNat / 8) = 1#32 := by
                rw [← hw1_eq]; simpa [bne_eq_false_iff_eq] using hbne1
              have ht := congrArg BitVec.toNat hb
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag32] at ht
            rw [htag_is1] at hdk_s hpa_in hsa_in herr_none herr_pa herr_sa
            sym_bind_regs r104
            exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
              (p055_tag1_at_104 (r := r104) m R rb0 wt sretPtr slicePtr dqSlice bs bs1 prev curr
                optRes paCur saCur hsp0 hsp_sn hsret368 hbs_fc hbnd
                hbs1_le hbs1_drop (by omega)
                (by clear *- hpa_in; omega) (by clear *- hsa_in; omega)
                (fun hm_n => herr_none (by simp [hm_n]))
                (fun hm_n => by
                  have hp := herr_pa (by simp [hm_n]); simp only [hm_n] at hp; clear *- hp; omega)
                (fun hm_n => by
                  have hs0 := herr_sa (by simp [hm_n]); simp only [hm_n] at hs0; clear *- hs0; omega)
                hpl hcode halloc hro hrt hm (p055SavedRegs_sret r104 hs hx8_rb0) hx8_rb0 hx0_wt
                rfl rfl rfl rfl rfl
                (fun rOk sd' bs2 paN saN hm_ok hbs2_le hbs2_drop hsOk
                    h21Ok h22Ok h23Ok h24Ok h25Ok hpaN hsaN =>
                  hk_step rOk prev (some sd') bs2 1 wt paN saN hdk_s hm_ok hbs2_le hbs2_drop
                    hsOk h21Ok h22Ok h23Ok h24Ok h25Ok hpaN hsaN))

end LibsignalBinary.Proofs.Protocol.SessionRecord6h
