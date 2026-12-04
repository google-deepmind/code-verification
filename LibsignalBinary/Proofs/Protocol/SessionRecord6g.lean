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
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord6b
import LibsignalBinary.Proofs.Protocol.SessionRecord6c
import LibsignalBinary.Proofs.Protocol.SessionRecord6e
import LibsignalBinary.Proofs.Protocol.SessionRecord6f

/-!
# `SessionRecord::deserialize` Tag `1` (`current_session`) Arm (`P055`, `Protocol.SessionRecord6g`)

Proves `p055_sublen_check_at_244` (`+0x244..+0x254`, `+0x5c0`) and the Tag `1` (`current_session`)
arm `p055_tag1_at_104` (`+0x104..+0x254`, `+0x328..+0x340`, `+0x530`, `+0x574`) parameterized over
`RecordDeserEnv` for [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6g

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails Reaches
  regsOwn ptsTo ptsToU64 ptsToUninit CodeAtomLoaded ptsTo_append pure_sepConj_intro_left
  sepConj_assoc)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord
  RustVecVecU8Own ProtoSessionData SessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptySessionData
  mergeLengthDelimited mergeSessionStructureField)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ssMaxVecLen
  decodeVarint_fast1 prostDecodeErrLe_of_err0 prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeSubStack
  reaches_materialize_any uninit_split)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 sub_ptr_bound
  reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq reaches_forget_cursor
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (FILE_CAP sessionRecordDeserializeAtom mergeRecordField)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  P055SavedRegs p055SavedRegs_call P055SavedArea P055Post p055_sp_facts)
open LibsignalBinary.Proofs.Protocol.SessionRecord6b (
  p055SavedRegs_sret p055_err_push_curr_at_3cc)
open LibsignalBinary.Proofs.Protocol.SessionRecord6c (p055_err_kind_curr_at_3c0)
open LibsignalBinary.Proofs.Protocol.SessionRecord6d (
  optSsMaxVecLen optSsMaxVecLen_getD sp0_add1040_props
  RecordDeserEnv reaches_exit_err_heap reaches_exit_err_tier)
open LibsignalBinary.Proofs.Protocol.SessionRecord6e (
  pack_curr_record forget_sret24_at_1408)
open LibsignalBinary.Proofs.Protocol.SessionRecord6f (
  p055_inner_loop_at_254 p055_lazy_init_curr_at_104)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost genDelimitedCost
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30)
open LibsignalBinary.Generated.Protocol (cst16_off250Atom)

attribute [local simp]
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
attribute [local irreducible] chainMergeSubStack sessDeserSubStack

set_option maxHeartbeats 400000 in
/-- Unified submessage length check at `+0x244..+0x254` parameterized over `RecordDeserEnv`. -/
private theorem p055_sublen_check_at_244 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) {physOut slotsOut : Nat}
    (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)
    (rb0 : MachineRegs) (sretPtr slicePtr subLen : BitVec 64)
    (dqSlice : Dfrac) (bs bs1 bsSub : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (paCur saCur : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hbs_fc : bs.length ≤ FILE_CAP) (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbsSub_le : bsSub.length ≤ bs.length) (hbsSub_drop : bsSub = bs.drop (bs.length - bsSub.length))
    (hss_vec : ssMaxVecLen (curr.getD emptySessionData) + bsSub.length ≤ FILE_CAP)
    (hdv : decodeVarint bs1 = some (subLen, bsSub))
    (hpa_in : R.recordFieldP (prev, curr) 1 .lengthDelimited bs1 ≤ paCur)
    (hsa_in : R.recordFieldS (prev, curr) 1 .lengthDelimited bs1 ≤ saCur)
    (herr_none : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none → optRes = none)
    (herr_pa : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none →
      R.floorP ≤ paCur - R.recordFieldP (prev, curr) 1 .lengthDelimited bs1)
    (herr_sa : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none →
      R.floorS ≤ saCur - R.recordFieldS (prev, curr) 1 .lengthDelimited bs1)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr)
    (hx0 : r.x0 = subLen) (hx21 : r.x21 = rb0.sp - 1904#64 + 1040#64)
    (hx22 : r.x22 = 1#64) (hx23 : r.x23 = 24#64) (hx24 : r.x24 = 8#64) (hx25 : r.x25 = vecNoneNicheWord)
    (hk_ok : ∀ (rOk : MachineRegs) (sd' : ProtoSessionData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = some ((prev, some sd'), bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) →
      P055SavedRegs rb0 rOk → rOk.x21 = rb0.sp - 1904#64 + 1040#64 →
      rOk.x22 = 1#64 → rOk.x23 = 24#64 → rOk.x24 = 8#64 → rOk.x25 = vecNoneNicheWord →
      paCur - R.recordFieldP (prev, curr) 1 .lengthDelimited bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) 1 .lengthDelimited bs1 ≤ saNext →
      let sp0 := rb0.sp - 1904#64
      Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x1ec#64)
        (ctx ∗ regsOwn rOk ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
          ptsTo sp0 .full cst16_off250Atom.bytes ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
          SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev (some sd') ∗
          ptsToUninit (sp0 + 1408#64) 368 ∗
          ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
          ptsTo slicePtr dqSlice bs ∗ R.Heap paNext saNext)
        (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut)) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x244#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full cst16_off250Atom.bytes ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
        RustVecVecU8Own m.Block (sp0 + 1040#64) .full prev ∗
        SessionStructureOwn m.Block (sp0 + 1064#64) .full (curr.getD emptySessionData) ∗
        ptsToUninit (sp0 + 1408#64) 368 ∗
        ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - bsSub.length)) bsSub ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice bs ∗ R.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have hbs_cap : bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have h1904_eq := (sessDeserSubStack_bounds m).1
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  obtain ⟨_, _, _, _, h1040_368⟩ := sp0_add1040_props hsp_al hf1904
  have ho1032 : (sp0 + 1024#64) + 8#64 = sp0 + 1032#64 := by rw [BitVec.add_assoc]; rfl
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hbsSub_lt64 : bsSub.length < 2 ^ 64 := Nat.lt_of_le_of_lt hbsSub_le hbs_lt64
  dsimp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS, genDelimitedCost]
    at hpa_in hsa_in herr_pa herr_sa
  simp only [beq_self_eq_true, ↓reduceIte, hdv] at hpa_in hsa_in herr_pa herr_sa
  sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hsub_bd⟩
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x0 := subLen, x19 := sretPtr, x21 := sp0 + 1040#64,
      x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord,
      x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx0 hx21 hx22 hx23 hx24 hx25 ⊢
    subst hsp_r hx29_r hx0 hx21 hx22 hx23 hx24 hx25; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea, SliceRefOwn]; rw [← hsp0_def, ho1032]
  sym_steps to 0x250; sym_branch hblo_sub
  · have hlt_sub : bsSub.length < subLen.toNat := by
      have hb : BitVec.ofNat 64 bsSub.length < subLen := by simpa using hblo_sub
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsSub_lt64] at hb; exact hb
    have hmrf_n : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none := by
      simp [mergeRecordField, mergeLengthDelimited, hdv, hlt_sub]
    have hres_n := herr_none hmrf_n
    have hpa_out_n := herr_pa hmrf_n; have hsa_out_n := herr_sa hmrf_n
    simp only [hlt_sub, ↓reduceIte, Nat.add_zero] at hpa_in hsa_in hpa_out_n hsa_out_n
    refine reaches_exit_err_heap R
      (by sep_frame; exact Entails.rfl)
      (by clear *- hpa_in hpa_out_n; omega) (by clear *- hsa_in hsa_out_n; omega)
      fun paE saE hpaE hsaE => ?_
    rw [← ho1032]
    refine reaches_forget_sliceRef (sp0 + 1024#64) _ _
      (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
    rw [show ptsToUninit (sp0 + 1408#64) 368 =
          ptsToUninit (sp0 + 1408#64) 8 ∗ ptsToUninit (sp0 + 1416#64) 40 ∗
          ptsToUninit (sp0 + 1456#64) 320 by
        rw [uninit_split sp0 1408 8 1776 (by decide) (by omega),
            uninit_split sp0 1416 40 1776 (by decide) (by omega)]]
    refine reaches_materialize_any (sp0 + 1416#64) 40 (by sep_frame; exact Entails.rfl)
      fun tail40 ht40 => ?_
    sym_steps to 0x3c0; sym_bind_regs r3c0
    sep_rw [pack_curr_record sp0 prev (curr.getD emptySessionData) h1040_368]
    exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
      (p055_err_kind_curr_at_3c0 (r := r3c0) m R.hext_m rb0 sretPtr slicePtr
        0x8000000000000007#64 dqSlice tail40 bs prev (some (curr.getD emptySessionData))
        optRes cst16_off250Atom.bytes (sp0 + 1024#64) paE saE physOut slotsOut
        hsp0 hsp_sn hsret368 (by decide) ht40
        (prostKindNonOwning_of_word tail40 ht40 (k := 7) (by decide) rfl)
        hres_n (by clear *- hpaE; omega) (by clear *- hsaE; omega)
        (by clear *- hpaE; omega) (by clear *- hsaE; omega)
        hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3c0 hs hx8_rb0) hx8_rb0 rfl)
  · have hnlt_sub : ¬ bsSub.length < subLen.toNat := by
      have hnb : ¬ (BitVec.ofNat 64 bsSub.length < subLen) := by simpa using hblo_sub
      intro hlt; apply hnb
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsSub_lt64]; exact hlt
    simp only [hnlt_sub, ↓reduceIte] at hpa_in hsa_in herr_pa herr_sa
    sym_bind_regs rLoop
    have hx20_rem : BitVec.ofNat 64 bsSub.length - subLen =
        BitVec.ofNat 64 (bsSub.length - subLen.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le]
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsSub_lt64,
          Nat.mod_eq_of_lt (by omega : bsSub.length - subLen.toNat < 2 ^ 64)]
      · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsSub_lt64]; omega
    have hcur_pack :
        (ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
          ptsToU64 (sp0 + 1024#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - bsSub.length)) ∗
          ptsToU64 (sp0 + 1032#64) .full (BitVec.ofNat 64 bsSub.length)) ⊢
        ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - bsSub.length)) bsSub := by
      rw [← ho1032]; exact pure_sepConj_intro_left ⟨hbp8, hsl16, hsub_bd⟩ (by sep_frame)
    sep_rw [hcur_pack]
    exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
      (p055_inner_loop_at_254 m R rb0 (bsSub.length - subLen.toNat)
        sretPtr slicePtr dqSlice bs prev optRes cst16_off250Atom.bytes
        hsp0 hsp_sn hsret368 (by decide) hbs_fc hbnd (by omega)
        hpl hcode halloc hro hrt hm hx8_rb0
        (bsSub.length + 1) (r := rLoop) (curr.getD emptySessionData) bsSub paCur saCur
        (by omega) hbsSub_le hbsSub_drop hss_vec
        (by clear *- hpa_in; omega) (by clear *- hsa_in; omega)
        (fun hln => herr_none (by simp [mergeRecordField, mergeLengthDelimited, hdv, hnlt_sub, hln]))
        (fun hln => by
          have hp := herr_pa (by simp [mergeRecordField, mergeLengthDelimited, hdv, hnlt_sub, hln])
          clear *- hp; omega)
        (fun hln => by
          have hs0 := herr_sa (by simp [mergeRecordField, mergeLengthDelimited, hdv, hnlt_sub, hln])
          clear *- hs0; omega)
        (p055SavedRegs_sret rLoop hs hx8_rb0) hx20_rem rfl rfl rfl rfl rfl
        (fun rOk sd' bs2 paN saN hloop_ok hbs2_le hbs2_drop hsOk
            h21Ok h22Ok h23Ok h24Ok h25Ok hpaN hsaN => by
          have hmrf_s : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 =
              some ((prev, some sd'), bs2) := by
            simp [mergeRecordField, mergeLengthDelimited, hdv, hnlt_sub, hloop_ok]
          have hrf_p : R.recordFieldP (prev, curr) 1 .lengthDelimited bs1 =
              R.errP + genLoopCost (mergeSessionStructureField 99) R.ssP R.errP
                (bsSub.length - subLen.toNat) (bsSub.length + 1)
                (curr.getD emptySessionData) bsSub + R.errPushP := by
            simp [RecordDeserEnv.recordFieldP, genDelimitedCost, hdv, hnlt_sub]
          have hrf_s : R.recordFieldS (prev, curr) 1 .lengthDelimited bs1 =
              R.errS + genLoopCost (mergeSessionStructureField 99) R.ssS R.errS
                (bsSub.length - subLen.toNat) (bsSub.length + 1)
                (curr.getD emptySessionData) bsSub + R.errPushS := by
            simp [RecordDeserEnv.recordFieldS, genDelimitedCost, hdv, hnlt_sub]
          exact hk_ok rOk sd' bs2 paN saN hmrf_s hbs2_le hbs2_drop hsOk
            h21Ok h22Ok h23Ok h24Ok h25Ok
            (by rw [hrf_p]; clear *- hpa_in hpaN; omega)
            (by rw [hrf_s]; clear *- hsa_in hsaN; omega)))

set_option maxHeartbeats 400000 in
/-- Unified Tag `1` (`current_session`) arm at `+0x104` parameterized over `RecordDeserEnv`. -/
theorem p055_tag1_at_104 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) {physOut slotsOut : Nat}
    (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)
    (rb0 : MachineRegs) (wt : WireType)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs bs1 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (paCur saCur : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hbs_fc : bs.length ≤ FILE_CAP) (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hcurr_vec : optSsMaxVecLen curr + bs1.length ≤ FILE_CAP)
    (hpa_in : R.recordFieldP (prev, curr) 1 wt bs1 ≤ paCur)
    (hsa_in : R.recordFieldS (prev, curr) 1 wt bs1 ≤ saCur)
    (herr_none : mergeRecordField (prev, curr) 1 wt bs1 = none → optRes = none)
    (herr_pa : mergeRecordField (prev, curr) 1 wt bs1 = none →
      R.floorP ≤ paCur - R.recordFieldP (prev, curr) 1 wt bs1)
    (herr_sa : mergeRecordField (prev, curr) 1 wt bs1 = none →
      R.floorS ≤ saCur - R.recordFieldS (prev, curr) 1 wt bs1)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr)
    (hx0 : r.x0 = BitVec.ofNat 64 wt.toNat) (hx21 : r.x21 = rb0.sp - 1904#64 + 1040#64)
    (hx22 : r.x22 = 1#64) (hx23 : r.x23 = 24#64) (hx24 : r.x24 = 8#64) (hx25 : r.x25 = vecNoneNicheWord)
    (hk_ok : ∀ (rOk : MachineRegs) (sd' : ProtoSessionData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeRecordField (prev, curr) 1 wt bs1 = some ((prev, some sd'), bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) →
      P055SavedRegs rb0 rOk → rOk.x21 = rb0.sp - 1904#64 + 1040#64 →
      rOk.x22 = 1#64 → rOk.x23 = 24#64 → rOk.x24 = 8#64 → rOk.x25 = vecNoneNicheWord →
      paCur - R.recordFieldP (prev, curr) 1 wt bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) 1 wt bs1 ≤ saNext →
      let sp0 := rb0.sp - 1904#64
      Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x1ec#64)
        (ctx ∗ regsOwn rOk ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
          ptsTo sp0 .full cst16_off250Atom.bytes ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
          SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev (some sd') ∗
          ptsToUninit (sp0 + 1408#64) 368 ∗
          ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
          ptsTo slicePtr dqSlice bs ∗ R.Heap paNext saNext)
        (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut)) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x104#64)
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
  let F1 : SepProp := P055SavedArea rb0 (sessDeserSubStack m) ∗
    ptsToUninit (sp0 + 16#64) 1008 ∗ ptsToUninit (sp0 + 1408#64) 368 ∗
    ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
      (slicePtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
    ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
    ptsTo slicePtr dqSlice bs ∗ R.Heap paCur saCur
  refine Reaches.mono_pre ?_
    (p055_lazy_init_curr_at_104 (F := F1) m rb0 sretPtr wt prev curr hsp0 hsp_sn hcode hs hx8_rb0
      hx0 hx21 hx22 hx23 hx24 hx25 fun r1 hs1 h0_1 h21_1 h22_1 h23_1 h24_1 h25_1 => ?_)
  · dsimp only [F1, sp0]; sep_frame
  have hbounds := sessDeserSubStack_bounds m
  have h1904_eq := hbounds.1; have hst_sl := hbounds.2.2.2.2.2.1; have hst_slow := hbounds.2.2.2.2.2.2.1
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  obtain ⟨_, _, _, _, h1040_368⟩ := sp0_add1040_props hsp_al hf1904
  have hv218 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x218
  have hv32c := hpl.no_veneers sessionRecordDeserializeAtom.id 0x32c
  have ho1032 : (sp0 + 1024#64) + 8#64 = sp0 + 1032#64 := by rw [BitVec.add_assoc]; rfl
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hbs1_lt64 : bs1.length < 2 ^ 64 := Nat.lt_of_le_of_lt hbs1_le hbs_lt64
  have hbs1_bd := sub_ptr_bound hbs_lt64 hbnd hbs1_le
  have hss_vec1 : ssMaxVecLen (curr.getD emptySessionData) + bs1.length ≤ FILE_CAP := by
    rw [optSsMaxVecLen_getD]; exact hcurr_vec
  have hsp_r1 := hs1.1; have hx29_r1 := hs1.2.1; have hx19_r1 := hs1.2.2.1
  have hr1_eq : r1 = { r1 with
      x0 := BitVec.ofNat 64 wt.toNat, x19 := sretPtr, x21 := sp0 + 1040#64,
      x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord,
      x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r1; dsimp only [sp0] at hsp_r1 hx29_r1 hx19_r1 hx8_rb0 h0_1 h21_1 h22_1 h23_1 h24_1 h25_1 ⊢
    subst hsp_r1 hx29_r1 h0_1 h21_1 h22_1 h23_1 h24_1 h25_1; rw [hx19_r1, hx8_rb0]
  rw [hr1_eq]; dsimp only [F1, P055SavedArea]; rw [← hsp0_def]
  sym_steps to 0x158; sym_branch hne_ld
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by subst h; simp [WireType.toNat] at hne_ld
    have hwt_f : (wt == .lengthDelimited) = false := beq_false_of_ne hwt_ne
    have hmrf_n : mergeRecordField (prev, curr) 1 wt bs1 = none := by
      simp [mergeRecordField, mergeLengthDelimited, hwt_f]
    have hres_n := herr_none hmrf_n
    have hpa_out_n := herr_pa hmrf_n; have hsa_out_n := herr_sa hmrf_n
    dsimp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS, genDelimitedCost]
      at hpa_in hsa_in hpa_out_n hsa_out_n
    simp only [hwt_f, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      at hpa_in hsa_in hpa_out_n hsa_out_n
    refine reaches_exit_err_heap R
      (by sep_frame; exact Entails.rfl)
      (by clear *- hpa_in hpa_out_n; omega) (by clear *- hsa_in hsa_out_n; omega)
      fun paE saE hpaE hsaE => ?_
    refine reaches_forget_cursor (sp0 + 1776#64) (sp0 + 1024#64) _ bs1
      (by sep_frame; exact Entails.rfl) ?_
    rw [show ptsToUninit (sp0 + 1408#64) 368 =
          ptsToUninit (sp0 + 1408#64) 8 ∗ ptsToUninit (sp0 + 1416#64) 1 ∗
          ptsToUninit (sp0 + 1417#64) 1 ∗ ptsToUninit (sp0 + 1418#64) 38 ∗
          ptsToUninit (sp0 + 1456#64) 320 by
        rw [uninit_split sp0 1408 8 1776 (by decide) (by omega),
            uninit_split sp0 1416 1 1776 (by decide) (by omega),
            uninit_split sp0 1417 1 1776 (by decide) (by omega),
            uninit_split sp0 1418 38 1776 (by decide) (by omega)]]
    refine reaches_materialize_any (sp0 + 1418#64) 38 (by sep_frame; exact Entails.rfl)
      fun tail38 ht38 => ?_
    sym_steps to 0x3c0; sym_bind_regs r3c0
    let bWt : BitVec 8 := BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat)
    let bExp : BitVec 8 := BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64))
    let tail40 : List (BitVec 8) := [bWt, bExp] ++ tail38
    have hj40 : (ptsTo (sp0 + 1416#64) .full [bWt] ∗
        ptsTo (sp0 + 1417#64) .full [bExp] ∗ ptsTo (sp0 + 1418#64) .full tail38) =
        ptsTo (sp0 + 1416#64) .full tail40 := by
      dsimp only [tail40]; symm
      rw [show [bWt, bExp] ++ tail38 = [bWt] ++ ([bExp] ++ tail38) from rfl,
          ptsTo_append (bs1 := [bWt]) (bs2 := [bExp] ++ tail38) (by simp [ht38]),
          ptsTo_append (bs1 := [bExp]) (bs2 := tail38) (by simp [ht38])]
      simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hj40]
    sep_rw [pack_curr_record sp0 prev (curr.getD emptySessionData) h1040_368]
    exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
      (p055_err_kind_curr_at_3c0 (r := r3c0) m R.hext_m rb0 sretPtr slicePtr
        0x8000000000000006#64 dqSlice tail40 bs prev (some (curr.getD emptySessionData))
        optRes cst16_off250Atom.bytes (sp0 + 1024#64) paE saE physOut slotsOut
        hsp0 hsp_sn hsret368 (by decide) (by simp [tail40, ht38])
        (prostKindNonOwning_of_word tail40 (by simp [tail40, ht38]) (k := 6) (by decide) rfl)
        hres_n (by clear *- hpaE; omega) (by clear *- hsaE; omega)
        (by clear *- hpaE; omega) (by clear *- hsaE; omega)
        hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3c0 hs1 hx8_rb0) hx8_rb0 rfl)
  · have hwt_eq : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    subst hwt_eq
    have hpa_ve : R.errP + R.errPushP ≤ paCur := by
      simp only [RecordDeserEnv.recordFieldP, genDelimitedCost] at hpa_in; omega
    have hsa_ve : R.errS + R.errPushS ≤ saCur := by
      simp only [RecordDeserEnv.recordFieldS, genDelimitedCost] at hsa_in; omega
    sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, _⟩
    rw [ho1032]
    rcases bs1 with _ | ⟨b0, rest⟩
    · have hmrf_n : mergeRecordField (prev, curr) 1 .lengthDelimited [] = none := rfl
      have hres_n := herr_none hmrf_n
      have hpa_out_n := herr_pa hmrf_n; have hsa_out_n := herr_sa hmrf_n
      dsimp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS, genDelimitedCost]
        at hpa_out_n hsa_out_n
      simp only [beq_self_eq_true, ↓reduceIte, decodeVarint] at hpa_out_n hsa_out_n
      refine reaches_exit_err_heap R
        (by sep_frame; exact Entails.rfl)
        (by clear *- hpa_ve hpa_out_n; omega) (by clear *- hsa_ve hsa_out_n; omega)
        fun paE saE hpaE hsaE => ?_
      sym_steps to 0x164
      rw [← ho1032]
      refine reaches_forget_sliceRef (sp0 + 1024#64) _ _
        (by unfold SliceRefOwn; simp only [List.length_nil]; sep_frame; exact Entails.rfl) ?_
      rw [show ptsToUninit (sp0 + 1408#64) 368 =
            ptsToUninit (sp0 + 1408#64) 8 ∗ ptsToUninit (sp0 + 1416#64) 40 ∗
            ptsToUninit (sp0 + 1456#64) 320 by
          rw [uninit_split sp0 1408 8 1776 (by decide) (by omega),
              uninit_split sp0 1416 40 1776 (by decide) (by omega)]]
      refine reaches_materialize_any (sp0 + 1416#64) 40 (by sep_frame; exact Entails.rfl)
        fun tail40 ht40 => ?_
      sym_steps to 0x3c0; sym_bind_regs r3c0
      sep_rw [pack_curr_record sp0 prev (curr.getD emptySessionData) h1040_368]
      exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
        (p055_err_kind_curr_at_3c0 (r := r3c0) m R.hext_m rb0 sretPtr slicePtr
          0x8000000000000001#64 dqSlice tail40 bs prev (some (curr.getD emptySessionData))
          optRes cst16_off250Atom.bytes (sp0 + 1024#64) paE saE physOut slotsOut
          hsp0 hsp_sn hsret368 (by decide) ht40
          (prostKindNonOwning_of_word tail40 ht40 (k := 1) (by decide) rfl)
          hres_n (by clear *- hpaE; omega) (by clear *- hsaE; omega)
          (by clear *- hpaE; omega) (by clear *- hsaE; omega)
          hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3c0 hs1 hx8_rb0) hx8_rb0 rfl)
    · have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have hc_nz : (BitVec.ofNat 64 (b0 :: rest).length == 0#64) = false := by
        apply beq_false_of_ne; intro hz
        have ht := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt64] at ht; simp at ht
      have hcons_bs := ptsTo_sub_cons_u8 (dq := dqSlice) hbs_cap hbnd hbs1_le hbs1_drop
      dsimp only at hcons_bs; rw [hcons_bs]
      sym_steps to 0x164; sym_branch hcbz_len
      · simp only [List.length_cons] at hc_nz; rw [hc_nz] at hcbz_len; cases hcbz_len
      · sym_steps to 0x170; sym_branch htbnz63
        · sep_rw [Entails.of_eq hcons_bs.symm]
          have hslice_path : ∀ (rS : MachineRegs), P055SavedRegs rb0 rS →
              rS.x1 = slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) →
              rS.x2 = BitVec.ofNat 64 (b0 :: rest).length →
              rS.x20 = sp0 + 1024#64 → rS.x21 = sp0 + 1040#64 →
              rS.x22 = 1#64 → rS.x23 = 24#64 → rS.x24 = 8#64 → rS.x25 = vecNoneNicheWord →
              (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
              Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x214#64)
                (ctx ∗ regsOwn rS ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
                  ptsTo sp0 .full cst16_off250Atom.bytes ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
                  ptsToU64 (sp0 + 1024#64) .full
                    (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) ∗
                  ptsToU64 (sp0 + 1032#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗
                  RustVecVecU8Own m.Block (sp0 + 1040#64) .full prev ∗
                  SessionStructureOwn m.Block (sp0 + 1064#64) .full (curr.getD emptySessionData) ∗
                  ptsToUninit (sp0 + 1408#64) 368 ∗
                  ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
                  ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
                  ptsTo slicePtr dqSlice bs ∗ R.Heap paCur saCur)
                (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
            intro rS hsS hx1S hx2S h20S h21S h22S h23S h24S h25S hcond
            have hspS := hsS.1; have hx29S := hsS.2.1; have hx19S := hsS.2.2.1
            have hrS_eq : rS = { rS with
                x1 := slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length),
                x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := sretPtr,
                x20 := sp0 + 1024#64, x21 := sp0 + 1040#64,
                x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord,
                x29 := sp0 + 1808#64, sp := sp0 } := by
              cases rS
              dsimp only [sp0] at hspS hx29S hx19S hx8_rb0 hx1S hx2S h20S h21S h22S h23S h24S h25S ⊢
              subst hspS hx29S hx1S hx2S h20S h21S h22S h23S h24S h25S; rw [hx19S, hx8_rb0]
            rw [hrS_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
            rw [show ptsToUninit (sp0 + 1408#64) 368 =
                  ptsToUninit (sp0 + 1408#64) 24 ∗ ptsToUninit (sp0 + 1432#64) 344 from
                uninit_split sp0 1408 24 1776 (by decide) (by omega)]
            sym_steps to 0x218
            have hsret24 : (sp0 + 1408#64).toNat + 24 ≤ 2 ^ 64 := by
              rw [BitVec.toNat_add, show (1408#64 : BitVec 64).toNat = 1408 from rfl,
                  Nat.mod_eq_of_lt (by omega)]; omega
            have hex : ∃ (hne' : b0 :: rest ≠ []),
                10 ≤ rest.length ∨ ((b0 :: rest).getLast hne').getLsbD 7 = false :=
              ⟨hne, by simpa using hcond⟩
            sym_call (R.sub_decode_varint_slice_ok (sp0 + 1408#64) slicePtr dqSlice
              bs (b0 :: rest) paCur saCur)
            have hsS1 := p055SavedRegs_call hsS ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
            cases hdv : decodeVarint (b0 :: rest) with
            | some p =>
              rcases p with ⟨subLen, bsSub⟩; dsimp only
              obtain ⟨hnlt, hbsSub_le, hbsSub_drop, hcur_adv⟩ :=
                slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hbs1_le hbs1_drop hdv
              have hsub_le1 : bsSub.length ≤ (b0 :: rest).length :=
                Nat.le_of_lt (decodeVarint_len_drop hdv).2.1
              rw [← ho1032]
              sym_steps to 0x230; sym_branch hblo
              · exact absurd (by simpa using hblo) hnlt
              · sym_steps to 0x244; sym_bind_regs rChk
                have h24 : ptsToU64 (sp0 + 1424#64) .full
                    (BitVec.ofNat 64 (rest.length + 1 - bsSub.length)) =
                    ptsTo (sp0 + 1424#64) .full
                      (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bsSub.length))) := rfl
                refine forget_sret24_at_1408 sp0 0#64 subLen
                  (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bsSub.length)))
                  hf1904 (by simp [leBytes64]) (by rw [h24]; sep_frame; exact Entails.rfl) ?_
                exact Reaches.mono_pre
                  (by dsimp only [P055SavedArea, sp0]; sep_rw [hcur_adv]; sep_frame)
                  (p055_sublen_check_at_244 (r := rChk) m R rb0 sretPtr slicePtr subLen dqSlice
                    bs (b0 :: rest) bsSub prev curr optRes paCur saCur
                    hsp0 hsp_sn hsret368 hbs_fc hbnd hbsSub_le hbsSub_drop (by omega) hdv
                    hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode halloc hro hrt hm
                    (p055SavedRegs_sret rChk hsS1 hx8_rb0) hx8_rb0 rfl rfl rfl rfl rfl rfl hk_ok)
            | none =>
              dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
              have hmrf_n : mergeRecordField (prev, curr) 1 .lengthDelimited (b0 :: rest) = none := by
                simp [mergeRecordField, mergeLengthDelimited, hdv]
              have hres_n := herr_none hmrf_n
              have hpa_out_n := herr_pa hmrf_n; have hsa_out_n := herr_sa hmrf_n
              dsimp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS, genDelimitedCost]
                at hpa_out_n hsa_out_n
              simp only [beq_self_eq_true, ↓reduceIte, hdv, Nat.add_zero] at hpa_out_n hsa_out_n
              refine reaches_exit_err_tier R
                (by sep_frame; exact Entails.rfl) (by decide)
                (by clear *- hsumP hpa_ve hpa_out_n; omega)
                (by clear *- hsumS hsa_ve hsa_out_n; omega)
                fun paE saE hpaE hsaE => ?_
              rw [← ho1032]
              sym_steps to 0x3cc; sym_bind_regs r3cc
              refine reaches_forget_sliceRef (sp0 + 1024#64) _ _
                (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
              refine forget_sret24_at_1408 sp0 1#64 boxPtr pad8 hf1904 hpad8
                (by sep_frame; exact Entails.rfl) ?_
              sep_rw [prostDecodeErrLe_of_err0 m.Block 3 boxPtr]
              sep_rw [pack_curr_record sp0 prev (curr.getD emptySessionData) h1040_368]
              exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
                (p055_err_push_curr_at_3cc (r := r3cc) m R.hext_m rb0 sretPtr slicePtr boxPtr
                  dqSlice bs prev (some (curr.getD emptySessionData)) optRes cst16_off250Atom.bytes
                  (sp0 + 1024#64) paE saE physOut slotsOut hsp0 hsp_sn hsret368 (by decide) hres_n
                  (by clear *- hpaE; omega) (by clear *- hsaE; omega)
                  (by clear *- hpaE; omega) (by clear *- hsaE; omega)
                  hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3cc hsS1 hx8_rb0) hx8_rb0 rfl)
          sym_steps to 0x204; sym_branch hbhi10
          · have h11 : 11 ≤ (b0 :: rest).length := by
              have hlt10 : 10#64 < BitVec.ofNat 64 (rest.length + 1) := by simpa using hbhi10
              rw [BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hbs1_lt64)] at hlt10
              simp; omega
            sym_bind_regs rS
            exact Reaches.mono_pre
              (by dsimp only [P055SavedArea, sp0]; simp only [List.length_cons]; sep_frame)
              (hslice_path rS (p055SavedRegs_sret rS hs1 hx8_rb0)
                (by dsimp only [rS]; simp only [List.length_cons])
                (by dsimp only [rS]; simp only [List.length_cons])
                rfl rfl rfl rfl rfl rfl (Or.inl h11))
          · have hlast_bs := ptsTo_sub_last_u8 (dq := dqSlice) hne hbs_cap hbnd hbs1_le hbs1_drop
            dsimp only at hlast_bs; simp only [List.length_cons] at hlast_bs; rw [hlast_bs]
            sym_steps to 0x210; sym_branch hlast31
            · sep_rw [Entails.of_eq hlast_bs.symm]
              sym_steps to 0x32c
              have hcur_pack :
                  (ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
                    ptsToU64 (sp0 + 1024#64) .full
                      (slicePtr + BitVec.ofNat 64 (bs.length - (rest.length + 1))) ∗
                    ptsToU64 (sp0 + 1032#64) .full (BitVec.ofNat 64 (rest.length + 1))) ⊢
                  ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
                    (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) (b0 :: rest) := by
                rw [← ho1032]; simp only [List.length_cons]
                exact pure_sepConj_intro_left ⟨hbp8, hsl16, by simpa using hbs1_bd⟩ (by sep_frame)
              sep_rw [hcur_pack]
              have ho1776 : (sp0 + 1808#64) - 32#64 = sp0 + 1776#64 := by clear *- ; bv_omega
              have hpa_ve1 : R.errP ≤ paCur := by omega
              have hsa_ve1 : R.errS ≤ saCur := by omega
              sym_call (R.sub_decode_varint_slow_ok (sp0 + 1776#64) (sp0 + 1024#64) slicePtr
                dqSlice bs (b0 :: rest) paCur saCur)
              have hs2 := p055SavedRegs_call hs1 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
              cases hdv : decodeVarint (b0 :: rest) with
              | some p =>
                rcases p with ⟨subLen, bsSub⟩; dsimp only
                sym_open_inv as ⟨hx0_0, hx1_k, hbsSub_le, hbsSub_drop⟩
                have hsub_le1 : bsSub.length ≤ (b0 :: rest).length :=
                  Nat.le_of_lt (decodeVarint_len_drop hdv).2.1
                rw [hx0_0, hx1_k]; sym_steps to 0x244; sym_bind_regs rChk
                exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
                  (p055_sublen_check_at_244 (r := rChk) m R rb0 sretPtr slicePtr subLen dqSlice
                    bs (b0 :: rest) bsSub prev curr optRes paCur saCur
                    hsp0 hsp_sn hsret368 hbs_fc hbnd hbsSub_le hbsSub_drop (by omega) hdv
                    hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode halloc hro hrt hm
                    (p055SavedRegs_sret rChk hs2 hx8_rb0) hx8_rb0 rfl rfl rfl rfl rfl rfl hk_ok)
              | none =>
                dsimp only; sym_open_inv as ⟨hx0_1, hx1_nz⟩
                have hmrf_n : mergeRecordField (prev, curr) 1 .lengthDelimited (b0 :: rest) = none := by
                  simp [mergeRecordField, mergeLengthDelimited, hdv]
                have hres_n := herr_none hmrf_n
                have hpa_out_n := herr_pa hmrf_n; have hsa_out_n := herr_sa hmrf_n
                dsimp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS, genDelimitedCost]
                  at hpa_out_n hsa_out_n
                simp only [beq_self_eq_true, ↓reduceIte, hdv, Nat.add_zero] at hpa_out_n hsa_out_n
                refine reaches_exit_err_tier R
                  (by sep_frame; exact Entails.rfl) (by decide)
                  (by clear *- hsumP hpa_ve hpa_out_n; omega)
                  (by clear *- hsumS hsa_ve hsa_out_n; omega)
                  fun paE saE hpaE hsaE => ?_
                rw [hx0_1]; sym_steps to 0x33c; sym_branch hcbz_err
                · exact absurd (by simpa [beq_iff_eq] using hcbz_err) hx1_nz
                · sym_steps to 0x3cc; sym_bind_regs r3cc
                  refine reaches_forget_sliceRef (sp0 + 1024#64) _ _ (by sep_frame; exact Entails.rfl) ?_
                  sep_rw [prostDecodeErrLe_of_err0 m.Block 3 rb_ret.x1]
                  sep_rw [pack_curr_record sp0 prev (curr.getD emptySessionData) h1040_368]
                  exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
                    (p055_err_push_curr_at_3cc (r := r3cc) m R.hext_m rb0 sretPtr slicePtr rb_ret.x1
                      dqSlice bs prev (some (curr.getD emptySessionData)) optRes cst16_off250Atom.bytes
                      (sp0 + 1024#64) paE saE physOut slotsOut hsp0 hsp_sn hsret368 (by decide) hres_n
                      (by clear *- hpaE; omega) (by clear *- hsaE; omega)
                      (by clear *- hpaE; omega) (by clear *- hsaE; omega)
                      hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3cc hs2 hx8_rb0) hx8_rb0 rfl)
            · sep_rw [Entails.of_eq hlast_bs.symm]
              have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false := by
                clear *- hlast31; simp at hlast31 ⊢; bv_omega
              sym_bind_regs rS
              exact Reaches.mono_pre
                (by dsimp only [P055SavedArea, sp0]; simp only [List.length_cons]; sep_frame)
                (hslice_path rS (p055SavedRegs_sret rS hs1 hx8_rb0)
                  (by dsimp only [rS]; simp only [List.length_cons])
                  (by dsimp only [rS]; simp only [List.length_cons])
                  rfl rfl rfl rfl rfl rfl (Or.inr hb7))
        · sep_rw [Entails.of_eq hcons_bs.symm]
          have htbnz63' : (b0.signExtend 64).getLsbD 63 = false := by
            rw [signExtend64_lsb63_eq]; simpa using htbnz63
          have hdv := decodeVarint_fast1 (rest := rest) htbnz63'
          obtain ⟨hr_le, hr_drop, hcur_adv⟩ :=
            fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hbs1_le hbs1_drop
          rw [← ho1032]
          sym_steps to 0x244; sym_bind_regs rChk
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_rw [hcur_adv]; sep_frame)
            (p055_sublen_check_at_244 (r := rChk) m R rb0 sretPtr slicePtr (b0.signExtend 64)
              dqSlice bs (b0 :: rest) rest prev curr optRes paCur saCur
              hsp0 hsp_sn hsret368 hbs_fc hbnd hr_le hr_drop (by simp at hss_vec1; omega) hdv
              hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode halloc hro hrt hm
              (p055SavedRegs_sret rChk hs1 hx8_rb0) hx8_rb0 rfl rfl rfl rfl rfl rfl hk_ok)

end LibsignalBinary.Proofs.Protocol.SessionRecord6g
