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
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionMerge4a
import LibsignalBinary.Proofs.Protocol.SessionMerge4c
import LibsignalBinary.Proofs.Protocol.SessionRecord6b
import LibsignalBinary.Proofs.Protocol.SessionRecord6c

/-!
# `SessionRecord::deserialize` Tag `1` (`current_session`) Key Varint & Validation (`P055`, `Protocol.SessionRecord6e`)

Proves `pack_curr_record`, `forget_sret24_at_1408`, `p055_inner_key_validate_at_2c0`, and
`p055_inner_key_varint_at_264` (`+0x264..+0x2fc`) parameterized over `RecordDeserEnv` for
[LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6e

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails Reaches
  regsOwn ptsTo ptsToU64 ptsToUninit CodeAtomLoaded ptsTo_append pure_sepConj_intro_left
  sepConj_assoc emp_sepConj)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord
  RustVecVecU8Own ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP decodeSubmessageLoop
  mergeSessionStructureField decodeKey_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ssMaxVecLen mergeSessionStructureField_some_drop
  decodeVarint_fast1 prostDecodeErrLe_of_err0 prostDecodeErrLe_peek_nz prostKindNonOwning_of_word
  ptsTo_split_at_drop suffix_of_drop_k cursor_chain_ptr)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeSubStack
  reaches_materialize_any reaches_forget_any uninit_split
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 sub_ptr_bound
  reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq reaches_forget_cursor
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  decodeKey_none_of_varint_none)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (mov_w_trunc8 mov_w_trunc32)
open LibsignalBinary.Proofs.Protocol.SessionMerge4c (ubfm_self ubfm_self_and)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (FILE_CAP sessionRecordDeserializeAtom)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  P055SavedRegs p055SavedRegs_call
  P055SavedArea P055Post p055_sp_facts)
open LibsignalBinary.Proofs.Protocol.SessionRecord6b (p055SavedRegs_sret p055_err_push_curr_at_3cc)
open LibsignalBinary.Proofs.Protocol.SessionRecord6c (p055_err_kind_curr_at_3c0)
open LibsignalBinary.Proofs.Protocol.SessionRecord6d (
  sp0_add1040_props RecordDeserEnv
  uSsMergeField99Spec_frameX16 uSsMergeField99Spec_frameX30
  reaches_exit_err_heap reaches_exit_err_tier)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30)

attribute [local simp]
  ubfm_self ubfm_self_and mov_w_trunc8 mov_w_trunc32
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
  uSsMergeField99Spec_frameX16 uSsMergeField99Spec_frameX30
attribute [local irreducible] chainMergeSubStack sessDeserSubStack

theorem pack_curr_record {block : BitVec 64 → Nat → SepProp}
    (sp0 : BitVec 64) (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (h368 : (sp0 + 1040#64).toNat + 368 ≤ 2 ^ 64) :
    (RustVecVecU8Own block (sp0 + 1040#64) .full prev ∗
      SessionStructureOwn block (sp0 + 1064#64) .full sd) ⊢
    SessionRecordRawOwn block (sp0 + 1040#64) .full prev (some sd) := by
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  have ho : (sp0 + 1040#64) + 0x18#64 = sp0 + 1064#64 := by rw [BitVec.add_assoc]; rfl
  rw [ho, pure_eq_emp h368, emp_sepConj]; exact Entails.rfl

theorem forget_sret24_at_1408 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (sp0 w0 w1 : BitVec 64) (tail8 : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (_hf1904 : sp0.toNat + 1904 ≤ 2 ^ 64) (ht8 : tail8.length = 8)
    (hex : P ⊢ ptsToU64 (sp0 + 1408#64) .full w0 ∗
      ptsToU64 (sp0 + 1416#64) .full w1 ∗
      ptsTo (sp0 + 1424#64) .full tail8 ∗
      ptsToUninit (sp0 + 1432#64) 344 ∗ F)
    (hk : Reaches onExit pc (ptsToUninit (sp0 + 1408#64) 368 ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hex ?_
  have hj24 :
      (ptsToU64 (sp0 + 1408#64) .full w0 ∗
        ptsToU64 (sp0 + 1416#64) .full w1 ∗
        ptsTo (sp0 + 1424#64) .full tail8) =
      ptsTo (sp0 + 1408#64) .full (leBytes64 w0 ++ leBytes64 w1 ++ tail8) := by
    dsimp only [ptsToU64]; symm
    rw [ptsTo_append (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := tail8) (by simp [ht8]),
        ptsTo_append (bs1 := leBytes64 w0) (bs2 := leBytes64 w1) (by simp)]
    simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [Entails.of_eq hj24]
  refine reaches_forget_any (sp0 + 1408#64) (leBytes64 w0 ++ leBytes64 w1 ++ tail8) 24
    (by simp [ht8]) (by sep_frame; exact Entails.rfl) ?_
  have hu368 : (ptsToUninit (sp0 + 1408#64) 24 ∗ ptsToUninit (sp0 + 1432#64) 344) =
      ptsToUninit (sp0 + 1408#64) 368 :=
    (show ptsToUninit (sp0 + 1408#64) 368 =
        ptsToUninit (sp0 + 1408#64) 24 ∗ ptsToUninit (sp0 + 1432#64) 344 from
      uninit_split sp0 1408 24 1776 (by decide) (by omega)).symm
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hu368]; sep_frame) hk

/-! ## 1. Inner Key Validation (`+0x2c0`), Key Varint (`+0x264`), & Submessage Loop (`+0x254`) -/

set_option maxHeartbeats 400000 in
private theorem p055_inner_key_validate_at_2c0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) {physOut slotsOut : Nat}
    (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)
    (rb0 : MachineRegs) (targetRem fuel : Nat)
    (sretPtr slicePtr key : BitVec 64) (dqSlice : Dfrac) (bs cur bs1 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (q0Bs : List (BitVec 8)) (paCur saCur : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64) (hq0 : q0Bs.length = 16)
    (hbs_fc : bs.length ≤ FILE_CAP) (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hss_vec : ssMaxVecLen sd + cur.length ≤ FILE_CAP)
    (hgt_rem : targetRem < cur.length) (hdv : decodeVarint cur = some (key, bs1))
    (hpa_in : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur +
        R.errPushP ≤ paCur)
    (hsa_in : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur +
        R.errPushS ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur =
        none → optRes = none)
    (herr_pa : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur =
        none → R.floorP ≤ paCur -
          (genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur +
            R.errPushP))
    (herr_sa : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur =
        none → R.floorS ≤ saCur -
          (genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur +
            R.errPushS))
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr)
    (hx0 : r.x0 = key) (hx20 : r.x20 = BitVec.ofNat 64 targetRem)
    (hx21 : r.x21 = rb0.sp - 1904#64 + 1040#64) (hx22 : r.x22 = 1#64) (hx23 : r.x23 = 24#64)
    (hx24 : r.x24 = 8#64) (hx25 : r.x25 = vecNoneNicheWord)
    (hk_step : ∀ (rNext : MachineRegs) (sd' : ProtoSessionData) (bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) →
      mergeSessionStructureField 99 sd tag wt bs1 = some (sd', bs2) →
      P055SavedRegs rb0 rNext → rNext.x20 = BitVec.ofNat 64 targetRem →
      rNext.x21 = rb0.sp - 1904#64 + 1040#64 →
      rNext.x22 = 1#64 → rNext.x23 = 24#64 → rNext.x24 = 8#64 → rNext.x25 = vecNoneNicheWord →
      paCur - R.ssP sd tag wt bs1 ≤ paNext → saCur - R.ssS sd tag wt bs1 ≤ saNext →
      let sp0 := rb0.sp - 1904#64
      Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x254#64)
        (ctx ∗ regsOwn rNext ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
          ptsTo sp0 .full q0Bs ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
          RustVecVecU8Own m.Block (sp0 + 1040#64) .full prev ∗
          SessionStructureOwn m.Block (sp0 + 1064#64) .full sd' ∗
          ptsToUninit (sp0 + 1408#64) 368 ∗
          ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
          ptsTo slicePtr dqSlice bs ∗ R.Heap paNext saNext)
        (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut)) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x2c0#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full q0Bs ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
        RustVecVecU8Own m.Block (sp0 + 1040#64) .full prev ∗
        SessionStructureOwn m.Block (sp0 + 1064#64) .full sd ∗
        ptsToUninit (sp0 + 1408#64) 368 ∗
        ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice bs ∗ R.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have hbs_cap : bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbounds := sessDeserSubStack_bounds m
  have h1904_eq := hbounds.1
  have hst_mf := hbounds.2.2.1
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
  obtain ⟨_, _, _, _, h1040_368⟩ := sp0_add1040_props hsp_al' hf1904
  have hv2e8 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x2e8
  have hnle : ¬ cur.length ≤ targetRem := by omega
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x0 := key, x19 := sretPtr, x20 := BitVec.ofNat 64 targetRem,
      x21 := sp0 + 1040#64, x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord,
      x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx0 hx20 hx21 hx22 hx23 hx24 hx25 ⊢
    subst hsp_r hx29_r hx0 hx20 hx21 hx22 hx23 hx24 hx25; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
  sym_steps to 0x2c4; sym_branch hhi32
  · have hdk_n := decodeKey_none_of_hi32 hdv hhi32
    simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte,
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
    sym_steps to 0x3c0; sym_bind_regs r3c0
    let tail40 := leBytes64 key ++ tail32
    have hj40 : (ptsToU64 (sp0 + 1416#64) .full key ∗ ptsTo (sp0 + 1424#64) .full tail32) =
        ptsTo (sp0 + 1416#64) .full tail40 := by
      dsimp only [ptsToU64, tail40]; symm
      rw [ptsTo_append (bs1 := leBytes64 key) (bs2 := tail32) (by simp [ht32])]
      simp only [Carbon.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hj40]
    sep_rw [pack_curr_record sp0 prev sd h1040_368]
    exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
      (p055_err_kind_curr_at_3c0 (r := r3c0) m R.hext_m rb0 sretPtr slicePtr
        0x8000000000000004#64 dqSlice tail40 bs prev (some sd) optRes q0Bs (sp0 + 1024#64)
        paE saE physOut slotsOut hsp0 hsp_sn hsret368 hq0 (by simp [tail40, ht32])
        (prostKindNonOwning_of_word tail40 (by simp [tail40, ht32]) (k := 4) (by decide) rfl)
        herr_none (by clear *- hpaE; omega) (by clear *- hsaE; omega)
        (by clear *- hpaE; omega) (by clear *- hsaE; omega)
        hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3c0 hs hx8_rb0) hx8_rb0 rfl)
  · have hhi32' : (key >>> 32 != 0#64) = false := by clear *- hhi32; simp at hhi32; rw [hhi32]; rfl
    sym_steps to 0x2d0; sym_branch hge6
    · have hdk_n := decodeKey_none_of_wt_ge6 hdv hhi32' (by simpa using hge6)
      simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte,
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
      sym_steps to 0x3c0; sym_bind_regs r3c0
      let tail40 := leBytes64 (key &&& 0x7#64) ++ tail32
      have hj40 : (ptsToU64 (sp0 + 1416#64) .full (key &&& 0x7#64) ∗
          ptsTo (sp0 + 1424#64) .full tail32) = ptsTo (sp0 + 1416#64) .full tail40 := by
        dsimp only [ptsToU64, tail40]; symm
        rw [ptsTo_append (bs1 := leBytes64 (key &&& 0x7#64)) (bs2 := tail32) (by simp [ht32])]
        simp only [Carbon.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq hj40]
      sep_rw [pack_curr_record sp0 prev sd h1040_368]
      exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
        (p055_err_kind_curr_at_3c0 (r := r3c0) m R.hext_m rb0 sretPtr slicePtr
          0x8000000000000003#64 dqSlice tail40 bs prev (some sd) optRes q0Bs (sp0 + 1024#64)
          paE saE physOut slotsOut hsp0 hsp_sn hsret368 hq0 (by simp [tail40, ht32])
          (prostKindNonOwning_of_word tail40 (by simp [tail40, ht32]) (k := 3) (by decide) rfl)
          herr_none (by clear *- hpaE; omega) (by clear *- hsaE; omega)
          (by clear *- hpaE; omega) (by clear *- hsaE; omega)
          hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3c0 hs hx8_rb0) hx8_rb0 rfl)
    · have hlt6 : key &&& 0x7#64 < 6#64 := by clear *- hge6; simp at hge6; exact hge6
      sym_steps to 0x2d8; sym_branch htag0
      · have htag0' : (key.truncate 32 >>> 3 == 0#32) = true := by
          clear *- htag0; simp at htag0 ⊢; bv_omega
        have hdk_n := decodeKey_none_of_tag0 hdv hhi32' hlt6 htag0'
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte,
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
        sym_steps to 0x3c0; sym_bind_regs r3c0
        sep_rw [pack_curr_record sp0 prev sd h1040_368]
        exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
          (p055_err_kind_curr_at_3c0 (r := r3c0) m R.hext_m rb0 sretPtr slicePtr
            0x8000000000000005#64 dqSlice tail40 bs prev (some sd) optRes q0Bs (sp0 + 1024#64)
            paE saE physOut slotsOut hsp0 hsp_sn hsret368 hq0 ht40
            (prostKindNonOwning_of_word tail40 ht40 (k := 5) (by decide) rfl)
            herr_none (by clear *- hpaE; omega) (by clear *- hsaE; omega)
            (by clear *- hpaE; omega) (by clear *- hsaE; omega)
            hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3c0 hs hx8_rb0) hx8_rb0 rfl)
      · have htag_nz : (key.truncate 32 >>> 3 == 0#32) = false := by
          clear *- htag0; simp at htag0 ⊢; bv_omega
        obtain ⟨wt, hwt_eq, htag_eq, htag1, htag29, hdk_s⟩ :=
          decodeKey_some_of_valid hdv hhi32' hlt6 htag_nz
        obtain ⟨k1, hk1_pos, hk1_le, hbs1_cur, _, _⟩ := decodeKey_some_drop hdk_s
        have hbs1_cur_le : bs1.length ≤ cur.length := by rw [hbs1_cur, List.length_drop]; omega
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte,
          hdk_s] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_steps to 0x2e8
        have ho1064 : (sp0 + 1040#64) + 24#64 = sp0 + 1064#64 := by rw [BitVec.add_assoc]; rfl
        have hw1_eq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3) =
            BitVec.ofNat 32 (key.toNat / 8) := by rw [← htag_eq]; clear *- ; bv_omega
        have hwt_tr : BitVec.truncate 8 (key &&& 0x7#64) = BitVec.ofNat 8 wt.toNat := by
          rw [hwt_eq]; cases wt <;> rfl
        have ho1776 : (sp0 + 1808#64) - 32#64 = sp0 + 1776#64 := by clear *- ; bv_omega
        have hpa_ss : R.ssP sd (key.toNat / 8) wt bs1 ≤ paCur := by omega
        have hsa_ss : R.ssS sd (key.toNat / 8) wt bs1 ≤ saCur := by omega
        have hbs_lt64 := proto_cap_lt64 hbs_cap
        have hbs1_bd := sub_ptr_bound hbs_lt64 hbnd hbs1_le
        let subPtr := slicePtr + BitVec.ofNat 64 (bs.length - bs1.length)
        have hsplit := ptsTo_split_at_drop (dq := dqSlice) hbnd hbs1_le hbs1_drop
        rw [hsplit]
        sym_call (R.merge_field_ok (key.toNat / 8) wt (sp0 + 1064#64) (sp0 + 1776#64)
          (sp0 + 1024#64) subPtr dqSlice sd bs1 paCur saCur)
        have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
        cases hm_f : mergeSessionStructureField 99 sd (key.toNat / 8) wt bs1 with
        | none =>
          dsimp only
          simp only [hm_f, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
          sym_open_inv as ⟨sdErr⟩
          refine reaches_exit_err_tier R
            (by sep_frame; exact Entails.rfl) (by decide)
            (by clear *- hpa_in herr_pa; omega) (by clear *- hsa_in herr_sa; omega)
            fun paE saE hpaE hsaE => ?_
          sep_rw [prostDecodeErrLe_peek_nz m.Block 3 rb_ret.x0]
          sym_open_inv as ⟨herr_nz⟩
          sym_branch hcbz0
          · exfalso; exact herr_nz (by simpa [beq_iff_eq] using hcbz0)
          · sym_steps to 0x3cc; sym_bind_regs r3cc
            have hjoin_bs :
                (ptsTo slicePtr dqSlice (bs.take (bs.length - bs1.length)) ∗
                  ptsTo subPtr dqSlice bs1) = ptsTo slicePtr dqSlice bs := hsplit.symm
            sep_rw [Entails.of_eq hjoin_bs]
            sep_rw [pack_curr_record sp0 prev sdErr h1040_368]
            exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
              (p055_err_push_curr_at_3cc (r := r3cc) m R.hext_m rb0 sretPtr slicePtr rb_ret.x0
                dqSlice bs prev (some sdErr) optRes q0Bs (sp0 + 1024#64) paE saE physOut slotsOut
                hsp0 hsp_sn hsret368 hq0 herr_none
                (by clear *- hpaE; omega) (by clear *- hsaE; omega)
                (by clear *- hpaE; omega) (by clear *- hsaE; omega)
                hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3cc hs1 hx8_rb0) hx8_rb0 rfl)
        | some p =>
          rcases p with ⟨sd', bs2⟩; dsimp only
          sym_open_inv as ⟨hx0_0⟩
          obtain ⟨⟨k2, hk2_le, hbs2_eq⟩, _⟩ := mergeSessionStructureField_some_drop hm_f
          obtain ⟨hbs2_le1, _⟩ := suffix_of_drop_k hk2_le hbs2_eq
          have hptr_eq := cursor_chain_ptr slicePtr hbs_lt64 hbs1_le hbs2_le1
          rw [hx0_0]; sym_steps to 0x254; sym_bind_regs rNext
          have hjoin_bs :
              (ptsTo slicePtr dqSlice (bs.take (bs.length - bs1.length)) ∗
                ptsTo subPtr dqSlice bs1) = ptsTo slicePtr dqSlice bs := hsplit.symm
          sep_rw [Entails.of_eq hjoin_bs]
          dsimp only [subPtr] at hptr_eq ⊢
          rw [hptr_eq]
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
            (hk_step rNext sd' bs2 (key.toNat / 8) wt
              (paCur - R.ssP sd (key.toNat / 8) wt bs1)
              (saCur - R.ssS sd (key.toNat / 8) wt bs1) hdk_s hm_f
              (p055SavedRegs_sret rNext hs1 hx8_rb0) rfl rfl rfl rfl rfl rfl
              (Nat.le_refl _) (Nat.le_refl _))

set_option maxHeartbeats 400000 in
/-- Unified inner submessage key varint decode at `+0x264..+0x2fc` (`fast1` / `slice` / `slow`),
continuing to `p055_inner_key_validate_at_2c0`. -/
theorem p055_inner_key_varint_at_264 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) {physOut slotsOut : Nat}
    (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)
    (rb0 : MachineRegs) (targetRem fuel : Nat)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs cur : List (BitVec 8))
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (q0Bs : List (BitVec 8)) (paCur saCur : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64) (hq0 : q0Bs.length = 16)
    (hbs_fc : bs.length ≤ FILE_CAP) (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbp8 : (rb0.sp - 1904#64 + 1776#64).toNat + 8 ≤ 2 ^ 64)
    (hsl16 : (rb0.sp - 1904#64 + 1024#64).toNat + 16 ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hss_vec : ssMaxVecLen sd + cur.length ≤ FILE_CAP)
    (hgt_rem : targetRem < cur.length)
    (hpa_in : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur +
        R.errPushP ≤ paCur)
    (hsa_in : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur +
        R.errPushS ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur =
        none → optRes = none)
    (herr_pa : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur =
        none → R.floorP ≤ paCur -
          (genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur +
            R.errPushP))
    (herr_sa : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur =
        none → R.floorS ≤ saCur -
          (genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur +
            R.errPushS))
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr)
    (hx2 : r.x2 = BitVec.ofNat 64 cur.length)
    (hx20 : r.x20 = BitVec.ofNat 64 targetRem)
    (hx21 : r.x21 = rb0.sp - 1904#64 + 1040#64)
    (hx22 : r.x22 = 1#64) (hx23 : r.x23 = 24#64)
    (hx24 : r.x24 = 8#64) (hx25 : r.x25 = vecNoneNicheWord)
    (hx26 : r.x26 = rb0.sp - 1904#64 + 1024#64)
    (hk_step : ∀ (rNext : MachineRegs) (sd' : ProtoSessionData) (bs1 bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) →
      mergeSessionStructureField 99 sd tag wt bs1 = some (sd', bs2) →
      P055SavedRegs rb0 rNext →
      rNext.x20 = BitVec.ofNat 64 targetRem →
      rNext.x21 = rb0.sp - 1904#64 + 1040#64 →
      rNext.x22 = 1#64 → rNext.x23 = 24#64 → rNext.x24 = 8#64 → rNext.x25 = vecNoneNicheWord →
      paCur - R.ssP sd tag wt bs1 ≤ paNext →
      saCur - R.ssS sd tag wt bs1 ≤ saNext →
      let sp0 := rb0.sp - 1904#64
      Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x254#64)
        (ctx ∗ regsOwn rNext ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
          ptsTo sp0 .full q0Bs ∗
          ptsToUninit (sp0 + 16#64) 1008 ∗
          RustVecVecU8Own m.Block (sp0 + 1040#64) .full prev ∗
          SessionStructureOwn m.Block (sp0 + 1064#64) .full sd' ∗
          ptsToUninit (sp0 + 1408#64) 368 ∗
          ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsToUninit (sp0 + 1784#64) 24 ∗
          ptsToUninit sretPtr 368 ∗
          ptsTo slicePtr dqSlice bs ∗
          R.Heap paNext saNext)
        (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut)) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x264#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full q0Bs ∗
        ptsToUninit (sp0 + 16#64) 1008 ∗
        ptsToU64 (sp0 + 1024#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
        ptsToU64 (sp0 + 1032#64) .full (BitVec.ofNat 64 cur.length) ∗
        RustVecVecU8Own m.Block (sp0 + 1040#64) .full prev ∗
        SessionStructureOwn m.Block (sp0 + 1064#64) .full sd ∗
        ptsToUninit (sp0 + 1408#64) 368 ∗
        ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗
        ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice bs ∗
        R.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have hbs_cap : bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbounds := sessDeserSubStack_bounds m
  have h1904_eq := hbounds.1
  have hst_sl := hbounds.2.2.2.2.2.1
  have hst_slow := hbounds.2.2.2.2.2.2.1
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
  obtain ⟨_, _, _, _, h1040_368⟩ := sp0_add1040_props hsp_al' hf1904
  have hv294 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x294
  have hv2f8 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x2f8
  have ho1032 : (sp0 + 1024#64) + 8#64 = sp0 + 1032#64 := by rw [BitVec.add_assoc]; rfl
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hcur_bd := sub_ptr_bound hbs_lt64 hbnd hcur_le
  have hnle : ¬ cur.length ≤ targetRem := by omega
  have hpa_ve : R.errP ≤ paCur := by
    simp only [genLoopCost, hnle, ↓reduceIte] at hpa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hpa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hpa_in; omega
  have hsa_ve : R.errS ≤ saCur := by
    simp only [genLoopCost, hnle, ↓reduceIte] at hsa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hsa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hsa_in; omega
  rcases cur with _ | ⟨b0, rest⟩
  · simp at hgt_rem
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := sretPtr,
      x20 := BitVec.ofNat 64 targetRem, x21 := sp0 + 1040#64,
      x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord,
      x26 := sp0 + 1024#64, x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx2 hx20 hx21 hx22 hx23 hx24 hx25 hx26 ⊢
    subst hsp_r hx29_r hx2 hx20 hx21 hx22 hx23 hx24 hx25 hx26; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
  have hcons_bs := ptsTo_sub_cons_u8 (dq := dqSlice) hbs_cap hbnd hcur_le hdrop
  dsimp only at hcons_bs; rw [hcons_bs]
  sym_steps to 0x26c; sym_branch htbnz63
  · sep_rw [Entails.of_eq hcons_bs.symm]
    have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
    have hslice_path : ∀ (rS : MachineRegs), P055SavedRegs rb0 rS →
        rS.x1 = slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) →
        rS.x2 = BitVec.ofNat 64 (b0 :: rest).length →
        rS.x20 = BitVec.ofNat 64 targetRem →
        rS.x21 = sp0 + 1040#64 →
        rS.x22 = 1#64 → rS.x23 = 24#64 → rS.x24 = 8#64 → rS.x25 = vecNoneNicheWord →
        rS.x26 = sp0 + 1024#64 →
        (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
        Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x290#64)
          (ctx ∗ regsOwn rS ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
            ptsTo sp0 .full q0Bs ∗
            ptsToUninit (sp0 + 16#64) 1008 ∗
            ptsToU64 (sp0 + 1024#64) .full
              (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) ∗
            ptsToU64 (sp0 + 1032#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗
            RustVecVecU8Own m.Block (sp0 + 1040#64) .full prev ∗
            SessionStructureOwn m.Block (sp0 + 1064#64) .full sd ∗
            ptsToUninit (sp0 + 1408#64) 368 ∗
            ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
            ptsToUninit (sp0 + 1784#64) 24 ∗
            ptsToUninit sretPtr 368 ∗
            ptsTo slicePtr dqSlice bs ∗
            R.Heap paCur saCur)
          (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
      intro rS hsS hx1S hx2S h20S h21S h22S h23S h24S h25S h26S hcond
      have hspS := hsS.1; have hx29S := hsS.2.1; have hx19S := hsS.2.2.1
      have hrS_eq : rS = { rS with
          x1 := slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length),
          x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := sretPtr,
          x20 := BitVec.ofNat 64 targetRem, x21 := sp0 + 1040#64,
          x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord,
          x26 := sp0 + 1024#64, x29 := sp0 + 1808#64, sp := sp0 } := by
        cases rS
        dsimp only [sp0] at hspS hx29S hx19S hx8_rb0 hx1S hx2S h20S h21S h22S h23S h24S h25S h26S ⊢
        subst hspS hx29S hx1S hx2S h20S h21S h22S h23S h24S h25S h26S; rw [hx19S, hx8_rb0]
      rw [hrS_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
      rw [show ptsToUninit (sp0 + 1408#64) 368 =
            ptsToUninit (sp0 + 1408#64) 24 ∗ ptsToUninit (sp0 + 1432#64) 344 from
          uninit_split sp0 1408 24 1776 (by decide) (by omega)]
      sym_steps to 0x294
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
        rcases p with ⟨key, bs1⟩; dsimp only
        obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ :=
          slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
        rw [← ho1032]
        sym_steps to 0x2ac; sym_branch hblo
        · exact absurd (by simpa using hblo) hnlt
        · sym_steps to 0x2c0; sym_bind_regs rVal
          have h24 : ptsToU64 (sp0 + 1424#64) .full
              (BitVec.ofNat 64 (rest.length + 1 - bs1.length)) =
              ptsTo (sp0 + 1424#64) .full
                (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length))) := rfl
          refine forget_sret24_at_1408 sp0 0#64 key
            (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length)))
            hf1904 (by simp [leBytes64]) (by rw [h24]; sep_frame; exact Entails.rfl) ?_
          refine Reaches.mono_pre
            (by dsimp only [P055SavedArea, sp0]; sep_rw [hcur_adv]; sep_frame)
            (p055_inner_key_validate_at_2c0 (r := rVal) m R rb0 targetRem fuel
              sretPtr slicePtr key dqSlice bs (b0 :: rest) bs1 prev sd optRes q0Bs
              paCur saCur hsp0 hsp_sn hsret368 hq0 hbs_fc hbnd
              hbs1_le hbs1_drop hss_vec hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa
              hpl hcode halloc hro hrt hm (p055SavedRegs_sret rVal hsS1 hx8_rb0) hx8_rb0
              rfl rfl rfl rfl rfl rfl rfl
              (fun rNext sd' bs2 tag wt paN saN hdk hm_ok =>
                hk_step rNext sd' bs1 bs2 tag wt paN saN hdk hm_ok))
      | none =>
        dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
        have hdk_n := decodeKey_none_of_varint_none hdv
        simp only [decodeSubmessageLoop, genLoopCost,
          hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        refine reaches_exit_err_tier R
          (by sep_frame; exact Entails.rfl) (by decide)
          (by clear *- hsumP hpa_in herr_pa; omega) (by clear *- hsumS hsa_in herr_sa; omega)
          fun paE saE hpaE hsaE => ?_
        rw [← ho1032]
        sym_steps to 0x3cc; sym_bind_regs r3cc
        refine reaches_forget_sliceRef (sp0 + 1024#64) _ _
          (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
        refine forget_sret24_at_1408 sp0 1#64 boxPtr pad8 hf1904 hpad8
          (by sep_frame; exact Entails.rfl) ?_
        sep_rw [prostDecodeErrLe_of_err0 m.Block 3 boxPtr]
        sep_rw [pack_curr_record sp0 prev sd h1040_368]
        exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
          (p055_err_push_curr_at_3cc (r := r3cc) m R.hext_m rb0 sretPtr slicePtr boxPtr
            dqSlice bs prev (some sd) optRes q0Bs (sp0 + 1024#64)
            paE saE physOut slotsOut hsp0 hsp_sn hsret368 hq0 herr_none
            (by clear *- hpaE; omega) (by clear *- hsaE; omega)
            (by clear *- hpaE; omega) (by clear *- hsaE; omega)
            hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3cc hsS1 hx8_rb0) hx8_rb0 rfl)
    sym_steps to 0x280; sym_branch hbhi10
    · have h11 : 11 ≤ (b0 :: rest).length := by
        have hlt10 : 10#64 < BitVec.ofNat 64 (rest.length + 1) := by simpa using hbhi10
        rw [BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hcur_lt64)] at hlt10
        simp; omega
      sym_bind_regs rS
      exact Reaches.mono_pre
        (by dsimp only [P055SavedArea, sp0]; simp only [List.length_cons]; sep_frame)
        (hslice_path rS (p055SavedRegs_sret rS hs hx8_rb0)
          (by dsimp only [rS]; simp only [List.length_cons])
          (by dsimp only [rS]; simp only [List.length_cons])
          rfl rfl rfl rfl rfl rfl rfl (Or.inl h11))
    · have hlast_bs := ptsTo_sub_last_u8 (dq := dqSlice) hne hbs_cap hbnd hcur_le hdrop
      dsimp only at hlast_bs; simp only [List.length_cons] at hlast_bs; rw [hlast_bs]
      sym_steps to 0x28c; sym_branch hlast31
      · sep_rw [Entails.of_eq hlast_bs.symm]
        sym_steps to 0x2f8
        have hcur_pack :
            (ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
              ptsToU64 (sp0 + 1024#64) .full
                (slicePtr + BitVec.ofNat 64 (bs.length - (rest.length + 1))) ∗
              ptsToU64 (sp0 + 1032#64) .full (BitVec.ofNat 64 (rest.length + 1))) ⊢
            ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
              (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) (b0 :: rest) := by
          rw [← ho1032]; simp only [List.length_cons]
          exact pure_sepConj_intro_left ⟨hbp8, hsl16, by simpa using hcur_bd⟩ (by sep_frame)
        sep_rw [hcur_pack]
        have ho1776 : (sp0 + 1808#64) - 32#64 = sp0 + 1776#64 := by clear *- ; bv_omega
        have hpure_sl : (sp0 + 1808#64) - 32#64 = sp0 + 1776#64 ∧
            (b0 :: rest).length ≤ bs.length ∧
            b0 :: rest = bs.drop (bs.length - (b0 :: rest).length) ∧
            bs.length ≤ PROTO_LEN_CAP ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
            R.errP ≤ paCur ∧ R.errS ≤ saCur :=
          ⟨ho1776, hcur_le, hdrop, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
        sym_call (R.sub_decode_varint_slow_ok (sp0 + 1776#64) (sp0 + 1024#64) slicePtr
          dqSlice bs (b0 :: rest) paCur saCur)
        have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
        cases hdv : decodeVarint (b0 :: rest) with
        | some p =>
          rcases p with ⟨key, bs1⟩; dsimp only
          sym_open_inv as ⟨hx0_0, hx1_k, hbs1_le, hbs1_drop⟩
          rw [hx0_0, hx1_k]; sym_steps to 0x2c0; sym_bind_regs rVal
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
            (p055_inner_key_validate_at_2c0 (r := rVal) m R rb0 targetRem fuel
              sretPtr slicePtr key dqSlice bs (b0 :: rest) bs1 prev sd optRes q0Bs
              paCur saCur hsp0 hsp_sn hsret368 hq0 hbs_fc hbnd
              hbs1_le hbs1_drop hss_vec hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa
              hpl hcode halloc hro hrt hm (p055SavedRegs_sret rVal hs1 hx8_rb0) hx8_rb0
              rfl rfl rfl rfl rfl rfl rfl
              (fun rNext sd' bs2 tag wt paN saN hdk hm_ok =>
                hk_step rNext sd' bs1 bs2 tag wt paN saN hdk hm_ok))
        | none =>
          dsimp only; sym_open_inv as ⟨hx0_1, _⟩
          have hdk_n := decodeKey_none_of_varint_none hdv
          simp only [decodeSubmessageLoop, genLoopCost,
            hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
          refine reaches_exit_err_tier R
            (by sep_frame; exact Entails.rfl) (by decide)
            (by clear *- hsumP hpa_in herr_pa; omega) (by clear *- hsumS hsa_in herr_sa; omega)
            fun paE saE hpaE hsaE => ?_
          rw [hx0_1]; sym_steps to 0x3cc; sym_bind_regs r3cc
          refine reaches_forget_sliceRef (sp0 + 1024#64) _ _ (by sep_frame; exact Entails.rfl) ?_
          sep_rw [prostDecodeErrLe_of_err0 m.Block 3 rb_ret.x1]
          sep_rw [pack_curr_record sp0 prev sd h1040_368]
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
            (p055_err_push_curr_at_3cc (r := r3cc) m R.hext_m rb0 sretPtr slicePtr rb_ret.x1
              dqSlice bs prev (some sd) optRes q0Bs (sp0 + 1024#64)
              paE saE physOut slotsOut hsp0 hsp_sn hsret368 hq0 herr_none
              (by clear *- hpaE; omega) (by clear *- hsaE; omega)
              (by clear *- hpaE; omega) (by clear *- hsaE; omega)
              hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3cc hs1 hx8_rb0) hx8_rb0 rfl)
      · sep_rw [Entails.of_eq hlast_bs.symm]
        have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false := by
          clear *- hlast31; simp at hlast31 ⊢; bv_omega
        sym_bind_regs rS
        exact Reaches.mono_pre
          (by dsimp only [P055SavedArea, sp0]; simp only [List.length_cons]; sep_frame)
          (hslice_path rS (p055SavedRegs_sret rS hs hx8_rb0)
            (by dsimp only [rS]; simp only [List.length_cons])
            (by dsimp only [rS]; simp only [List.length_cons])
            rfl rfl rfl rfl rfl rfl rfl (Or.inr hb7))
  · sep_rw [Entails.of_eq hcons_bs.symm]
    have htbnz63' : (b0.signExtend 64).getLsbD 63 = false := by
      rw [signExtend64_lsb63_eq]; simpa using htbnz63
    have hdv := decodeVarint_fast1 (rest := rest) htbnz63'
    obtain ⟨hr_le, hr_drop, hcur_adv⟩ :=
      fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
    rw [← ho1032]
    sym_steps to 0x2c0; sym_bind_regs rVal
    exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_rw [hcur_adv]; sep_frame)
      (p055_inner_key_validate_at_2c0 (r := rVal) m R rb0 targetRem fuel
        sretPtr slicePtr (b0.signExtend 64) dqSlice bs (b0 :: rest) rest prev sd optRes q0Bs
        paCur saCur hsp0 hsp_sn hsret368 hq0 hbs_fc hbnd
        hr_le hr_drop hss_vec hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa
        hpl hcode halloc hro hrt hm (p055SavedRegs_sret rVal hs hx8_rb0) hx8_rb0
        rfl rfl rfl rfl rfl rfl rfl
        (fun rNext sd' bs2 tag wt paN saN hdk hm_ok =>
          hk_step rNext sd' rest bs2 tag wt paN saN hdk hm_ok))

end LibsignalBinary.Proofs.Protocol.SessionRecord6e
