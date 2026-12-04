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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge4c
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import

/-!
# Unified `P029` (`SessionStructure::merge_field`) `PendingKyberPreKey` Inner Loop (`SessionMerge4d`)

Proves `pkb_key_validate_at_650`, `pkb_key_varint_at_5e4`, and `pkb_loop_at_5d4` parameterized by
`ProtoMergeEnv`, for [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit regsOwn Reaches)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord
  ProtoPendingKyberData ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP
  decodeSubmessageLoop mergePendingKyberField varintErrPhys varintErrSlots decodeKey_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (mergePendingKyberField_some_drop
  decodeVarint_fast1 prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  reaches_materialize_any reaches_forget_any
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 sub_ptr_bound
  reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq reaches_forget_cursor
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  ule64_ofNat_iff decodeKey_none_of_varint_none
  uninit160_8_24_128 uninit160_16_8_136 uninit160_8_16_32_104 ptsTo_join_16_32
  len_ge11_of_hbhi10 pack_cursor_u64)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (sessionStructureMergeFieldAtom
  mov_w_trunc8 mov_w_trunc32 ss_sub240_bound ss_sp0_aligned
  SsSavedRegs ssSavedRegs_upd ssSavedRegs_post_call SsSavedArea
  reaches_ss_err_from_heap ss_ok_ret_at_760)
open LibsignalBinary.Proofs.Protocol.SessionMerge4c (ubfm_self ubfm_self_and
  forget_sret24_at_8_240 pkb_err_from_at_574 pkb_err_push_u_at_580 pkb_err_word_u_at_570
  pkb_inner_field_at_66c)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
  ProtoMergeEnv SsMergeUnifiedPost)

attribute [local simp] ubfm_self ubfm_self_and mov_w_trunc8 mov_w_trunc32
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30

/-! ## 1. Key Validation (`+0x650`), Key Varint (`+0x5e4`), & Loop (`+0x5d4`) -/

set_option maxHeartbeats 400000 in
private theorem pkb_key_validate_at_650 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth targetRem fuel : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr key : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (pkb : ProtoPendingKyberData) (bs cur bs1 : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hgt_rem : targetRem < cur.length) (hdv : decodeVarint cur = some (key, bs1))
    (hpa_in : genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldP E.errP targetRem (fuel + 1) pkb cur ≤ paCur)
    (hsa_in : genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldS E.errS targetRem (fuel + 1) pkb cur ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergePendingKyberField (depth - 1)) targetRem (fuel + 1) pkb cur = none → res = none)
    (herr_pa : decodeSubmessageLoop (mergePendingKyberField (depth - 1)) targetRem (fuel + 1) pkb cur = none →
      physOut ≤ paCur - genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldP E.errP targetRem (fuel + 1) pkb cur)
    (herr_sa : decodeSubmessageLoop (mergePendingKyberField (depth - 1)) targetRem (fuel + 1) pkb cur = none →
      slotsOut ≤ saCur - genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldS E.errS targetRem (fuel + 1) pkb cur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = selfPtr) (hx3 : r.x3 = bufPtrPtr) (hx9 : r.x9 = key)
    (hx19 : r.x19.truncate 32 = BitVec.ofNat 32 (depth - 1)) (hx21 : r.x21 = BitVec.ofNat 64 targetRem)
    (hk_step : ∀ (rNext : MachineRegs) (pkb' : ProtoPendingKyberData) (bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) → mergePendingKyberField (depth - 1) pkb tag wt bs1 = some (pkb', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → SsSavedRegs rb rNext →
      rNext.x0 = selfPtr → rNext.x3 = bufPtrPtr → rNext.x19.truncate 32 = BitVec.ofNat 32 (depth - 1) →
      rNext.x21 = BitVec.ofNat 64 targetRem →
      paCur - E.pkbFieldP pkb tag wt bs1 ≤ paNext → saCur - E.pkbFieldS pkb tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x5d4#64)
        (ctx ∗ regsOwn rNext ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
          SessionStructureOwn E.Block selfPtr .full { sd with pendingKyberPreKey := some pkb' } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x650#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full { sd with pendingKyberPreKey := some pkb } ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hnle : ¬ cur.length ≤ targetRem := by omega
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := selfPtr, x3 := bufPtrPtr, x9 := key, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx3 hx9; subst hsp_r hx29_r hx0 hx3 hx9; rfl
  rw [hr_eq]; dsimp only [SsSavedArea]; sym_steps; sym_branch hhi32
  · have hdk_n := decodeKey_none_of_hi32 hdv hhi32
    simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
    have hu160 := uninit160_16_8_136 (rb.sp - 240#64) (by omega)
    rw [hu160]; sym_steps to 0x570; sym_bind_regs rErr
    refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (rb.sp - 240#64 + 16#64) (leBytes64 key) 8 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [SsSavedArea]; rw [hu160]; sep_frame)
      (pkb_err_word_u_at_570 (r := rErr) E depth 4 selfPtr bufPtrPtr slicePtr dataPtr
        (speTagBaseWord + BitVec.ofNat 64 4) dq { sd with pendingKyberPreKey := some pkb } bs res
        paCur saCur physOut slotsOut rb hsp hsp512 hd2 herr_none (by decide) rfl
        (by omega) (by omega) hpl hcode (ssSavedRegs_upd rErr hs) rfl)
  · have hhi32' : (key >>> 32 != 0#64) = false := by clear *- hhi32; simp at hhi32; rw [hhi32]; rfl
    sym_steps; sym_branch hge6
    · have hdk_n := decodeKey_none_of_wt_ge6 hdv hhi32' (by simpa using hge6)
      simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
      rw [uninit160_8_16_32_104 (rb.sp - 240#64) (by omega)]; sym_steps to 0x574; sym_bind_regs rErr
      refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_materialize_any (rb.sp - 240#64 + 24#64) 32 (by sep_frame; exact Entails.rfl) fun tail32 htail32 => ?_
      let kw := 0x8000000000000003#64; let tail40 := leBytes64 (key &&& 0x7#64) ++ tail32
      have hcomb := ptsTo_join_16_32 (rb.sp - 240#64 + 8#64) kw (key &&& 0x7#64) tail32 htail32
      rw [show (rb.sp - 240#64 + 8#64) + 16#64 = rb.sp - 240#64 + 24#64 by bv_omega] at hcomb
      refine reaches_ss_err_from_heap E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res
        paCur saCur physOut slotsOut rb herr_none (by omega) (by omega) (by sep_frame; exact Entails.rfl)
        fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ _ _ => ?_
      refine Reaches.mono_pre ?_
        (pkb_err_from_at_574 (r := rErr) mErr depth selfPtr bufPtrPtr slicePtr dataPtr dq
          (leBytes64 kw ++ tail40) { sd with pendingKyberPreKey := some pkb } bs res
          paE saE paFloorE saFloorE rb hsp (by rw [hCh]; exact hsp512) hd2 herr_none
          (prostKindNonOwning_of_word tail40 (by simp [tail40, leBytes64, htail32]) (k := 3) (by decide) rfl)
          (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
          (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
          hpl hcode hext (ssSavedRegs_upd rErr hs))
      dsimp only [SsSavedArea]; rw [hSub, hBlk]; sep_rw [Entails.of_eq hcomb]; sep_frame
    · have hlt6 : key &&& 0x7#64 < 6#64 := by clear *- hge6; simp at hge6; exact hge6
      sym_steps; sym_branch htag0
      · have htag0' : (key.truncate 32 >>> 3 == 0#32) = true := by clear *- htag0; simp at htag0 ⊢; bv_omega
        have hdk_n := decodeKey_none_of_tag0 hdv hhi32' hlt6 htag0'
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_steps to 0x570; sym_bind_regs rErr
        refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
          (pkb_err_word_u_at_570 (r := rErr) E depth 5 selfPtr bufPtrPtr slicePtr dataPtr
            (speTagBaseWord + BitVec.ofNat 64 5) dq { sd with pendingKyberPreKey := some pkb } bs res
            paCur saCur physOut slotsOut rb hsp hsp512 hd2 herr_none (by decide) rfl
            (by omega) (by omega) hpl hcode (ssSavedRegs_upd rErr hs) rfl)
      · have htag_nz : (key.truncate 32 >>> 3 == 0#32) = false := by clear *- htag0; simp at htag0 ⊢; bv_omega
        obtain ⟨wt, hwt_eq, htag_eq, htag1, htag29, hdk_s⟩ := decodeKey_some_of_valid hdv hhi32' hlt6 htag_nz
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_s] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_bind_regs rFld
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
          (pkb_inner_field_at_66c (r := rFld) E depth (key.toNat / 8) wt
            selfPtr bufPtrPtr slicePtr dataPtr dq sd pkb bs bs1 res paCur saCur physOut slotsOut rb
            hsp hsp512 hd2 hd32 htag1 htag29 hbs_cap hbnd hbs1_le hbs1_drop (by omega) (by omega)
            (fun hm_n => herr_none (by rw [hm_n]))
            (fun hm_n => by have hp := herr_pa (by rw [hm_n]); rw [hm_n] at hp; dsimp at hp; omega)
            (fun hm_n => by have hs0 := herr_sa (by rw [hm_n]); rw [hm_n] at hs0; dsimp at hs0; omega)
            hpl hcode (ssSavedRegs_upd rFld hs) rfl
            (by dsimp only [rFld]; clear *- htag_eq; simp [← htag_eq]; bv_omega) rfl hwt_eq hx19
            (fun rNext pkb' bs2 paN saN hm_ok hbs2_le hbs2_drop hsN hx0N hx3N h19N h21N hpaN hsaN =>
              hk_step rNext pkb' bs2 (key.toNat / 8) wt paN saN hdk_s hm_ok hbs2_le hbs2_drop hsN
                hx0N hx3N (by rw [h19N]; exact hx19) (h21N.trans hx21) hpaN hsaN))

set_option maxHeartbeats 400000 in
private theorem pkb_key_varint_at_5e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth targetRem fuel : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (pkb : ProtoPendingKyberData) (bs cur : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length)) (hgt_rem : targetRem < cur.length)
    (hpa_in : genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldP E.errP targetRem (fuel + 1) pkb cur ≤ paCur)
    (hsa_in : genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldS E.errS targetRem (fuel + 1) pkb cur ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergePendingKyberField (depth - 1)) targetRem (fuel + 1) pkb cur = none → res = none)
    (herr_pa : decodeSubmessageLoop (mergePendingKyberField (depth - 1)) targetRem (fuel + 1) pkb cur = none →
      physOut ≤ paCur - genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldP E.errP targetRem (fuel + 1) pkb cur)
    (herr_sa : decodeSubmessageLoop (mergePendingKyberField (depth - 1)) targetRem (fuel + 1) pkb cur = none →
      slotsOut ≤ saCur - genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldS E.errS targetRem (fuel + 1) pkb cur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = selfPtr) (hx2 : r.x2 = BitVec.ofNat 64 cur.length) (hx3 : r.x3 = bufPtrPtr)
    (hx19 : r.x19.truncate 32 = BitVec.ofNat 32 (depth - 1))
    (hx20 : r.x20 = slicePtr) (hx21 : r.x21 = BitVec.ofNat 64 targetRem)
    (hk_step : ∀ (rNext : MachineRegs) (pkb' : ProtoPendingKyberData) (bs1 bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) → mergePendingKyberField (depth - 1) pkb tag wt bs1 = some (pkb', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → SsSavedRegs rb rNext →
      rNext.x0 = selfPtr → rNext.x3 = bufPtrPtr → rNext.x19.truncate 32 = BitVec.ofNat 32 (depth - 1) →
      rNext.x21 = BitVec.ofNat 64 targetRem →
      paCur - E.pkbFieldP pkb tag wt bs1 ≤ paNext → saCur - E.pkbFieldS pkb tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x5d4#64)
        (ctx ∗ regsOwn rNext ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
          SessionStructureOwn E.Block selfPtr .full { sd with pendingKyberPreKey := some pkb' } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x5e4#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full { sd with pendingKyberPreKey := some pkb } ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_bnds := E.ssSubStack_bounds depth hd2
  have hst_sl := hst_bnds.2.2.1; have hst_slow := hst_bnds.2.2.2.1
  have hv61c := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x61c
  have hv6cc := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x6cc
  have hsum := E.err_sum_eq; have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hcur_bd := sub_ptr_bound hbs_lt64 hbnd hcur_le; have hnle : ¬ cur.length ≤ targetRem := by omega
  have hpa_ve : E.errP ≤ paCur := by
    simp only [genLoopCost, hnle, ↓reduceIte] at hpa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hpa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by
    simp only [genLoopCost, hnle, ↓reduceIte] at hsa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hsa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hsa_in; omega
  rcases cur with _ | ⟨b0, rest⟩
  · simp at hgt_rem
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := selfPtr, x2 := BitVec.ofNat 64 (b0 :: rest).length, x3 := bufPtrPtr,
      x20 := slicePtr, x21 := BitVec.ofNat 64 targetRem,
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx2 hx3 hx20 hx21; subst hsp_r hx29_r hx0 hx2 hx3 hx20 hx21; rfl
  rw [hr_eq]; have hcons_bs := ptsTo_sub_cons_u8 (dq := dq) hbs_cap hbnd hcur_le hdrop
  dsimp only at hcons_bs; rw [hcons_bs]; dsimp only [SsSavedArea]; sym_steps; sym_branch htbnz63
  · sep_rw [Entails.of_eq hcons_bs.symm]; have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
    have hslice_path : ∀ (rS : MachineRegs), SsSavedRegs rb rS →
        rS.x1 = dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) →
        rS.x2 = BitVec.ofNat 64 (b0 :: rest).length → rS.x19.truncate 32 = BitVec.ofNat 32 (depth - 1) →
        rS.x20 = slicePtr → rS.x21 = BitVec.ofNat 64 targetRem → rS.x22 = selfPtr → rS.x23 = bufPtrPtr →
        (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
        Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x618#64)
          (ctx ∗ regsOwn rS ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
            SessionStructureOwn E.Block selfPtr .full { sd with pendingKyberPreKey := some pkb } ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗
            ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
          (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
      intro rS hsS hx1S hx2S hx19S hx20S hx21S hx22S hx23S hcond
      have hspS := hsS.1; have hx29S := hsS.2.1
      have hrS_eq : rS = { rS with
          x1 := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length),
          x2 := BitVec.ofNat 64 (b0 :: rest).length, x20 := slicePtr, x21 := BitVec.ofNat 64 targetRem,
          x22 := selfPtr, x23 := bufPtrPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
        cases rS; dsimp at hspS hx29S hx1S hx2S hx20S hx21S hx22S hx23S
        subst hspS hx29S hx1S hx2S hx20S hx21S hx22S hx23S; rfl
      rw [hrS_eq]; dsimp only [SsSavedArea]; rw [uninit160_8_24_128 (rb.sp - 240#64) (by omega)]; sym_steps
      have hsret24 : (rb.sp - 240#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hex : ∃ (hne' : b0 :: rest ≠ []), 10 ≤ rest.length ∨ ((b0 :: rest).getLast hne').getLsbD 7 = false :=
        ⟨hne, hcond.imp (fun h => by simp at h; omega) id⟩
      sym_call (E.sub_decode_varint_slice_ok (rb.sp - 240#64 + 8#64) dataPtr dq bs (b0 :: rest) paCur saCur)
      have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
      cases hdv : decodeVarint (b0 :: rest) with
      | some p =>
        rcases p with ⟨key, bs1⟩; dsimp only
        obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
        sym_steps; sym_branch hblo
        · exact absurd (by simpa using hblo) hnlt
        · sym_steps to 0x650; sym_bind_regs rVal
          have h24 : ptsToU64 (rb.sp - 240#64 + 24#64) .full (BitVec.ofNat 64 (rest.length + 1 - bs1.length)) =
              ptsTo (rb.sp - 240#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length))) := rfl
          refine forget_sret24_at_8_240 (rb.sp - 240#64) 0#64 key
            (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length)))
            hsp0_bd (by simp [leBytes64]) (by rw [h24]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hcur_adv]; sep_frame)
            (pkb_key_validate_at_650 (r := rVal) E depth targetRem fuel selfPtr bufPtrPtr slicePtr dataPtr key dq sd pkb
              bs (b0 :: rest) bs1 res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hd32 hbs_cap hbnd
              hbs1_le hbs1_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode
              (ssSavedRegs_post_call rVal hsS hcall_cs) rfl rfl rfl hx19S rfl
              (fun rNext pkb' bs2 tag wt paN saN hdk hm_ok => hk_step rNext pkb' bs1 bs2 tag wt paN saN hdk hm_ok))
      | none =>
        dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
        have hdk_n := decodeKey_none_of_varint_none hdv
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_steps to 0x580; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
        refine forget_sret24_at_8_240 (rb.sp - 240#64) 1#64 boxPtr pad8 hsp0_bd hpad8 (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
          (pkb_err_push_u_at_580 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr boxPtr dq
            { sd with pendingKyberPreKey := some pkb } bs res (paCur - E.err72P) (saCur - E.err72S)
            physOut slotsOut rb hsp hsp512 hd2 herr_none (by omega) (by omega)
            hpl hcode (ssSavedRegs_post_call rErr hsS hcall_cs) rfl)
    sym_steps; sym_branch hbhi10
    · sym_bind_regs rS
      exact Reaches.mono_pre (by dsimp only [SsSavedArea]; simp only [List.length_cons]; sep_frame)
        (hslice_path rS (ssSavedRegs_upd rS hs)
          (by dsimp only [rS]; simp only [List.length_cons]) (by dsimp only [rS]; simp only [List.length_cons])
          hx19 rfl rfl rfl rfl (Or.inl (len_ge11_of_hbhi10 hcur_lt64 (by simpa using hbhi10))))
    · have hlast_bs := ptsTo_sub_last_u8 (dq := dq) hne hbs_cap hbnd hcur_le hdrop
      dsimp only at hlast_bs; simp only [List.length_cons] at hlast_bs; rw [hlast_bs]; sym_steps; sym_branch hlast31
      · sep_rw [Entails.of_eq hlast_bs.symm]; sym_steps
        have hcur_pack := pack_cursor_u64 (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
          (dPtr := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) (cur := b0 :: rest) hbp8 hsl16 hcur_bd
        simp only [List.length_cons] at hcur_pack; sep_rw [hcur_pack]
        sym_call (E.sub_decode_varint_slow_ok bufPtrPtr slicePtr dataPtr dq bs (b0 :: rest) paCur saCur)
        have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
        cases hdv : decodeVarint (b0 :: rest) with
        | some p =>
          rcases p with ⟨key, bs1⟩; dsimp only; sym_open_inv as ⟨hx0_0, hx1_k, hbs1_le, hbs1_drop⟩
          rw [hx0_0, hx1_k]; sym_steps to 0x650; sym_bind_regs rVal
          exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
            (pkb_key_validate_at_650 (r := rVal) E depth targetRem fuel selfPtr bufPtrPtr slicePtr dataPtr key dq sd pkb
              bs (b0 :: rest) bs1 res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hd32 hbs_cap hbnd
              hbs1_le hbs1_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode
              (ssSavedRegs_post_call rVal hs hcall_cs) rfl rfl rfl hx19 rfl
              (fun rNext pkb' bs2 tag wt paN saN hdk hm_ok => hk_step rNext pkb' bs1 bs2 tag wt paN saN hdk hm_ok))
        | none =>
          dsimp only; sym_open_inv as ⟨hx0_1, _⟩; have hdk_n := decodeKey_none_of_varint_none hdv
          simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
          rw [hx0_1]; sym_steps to 0x580; sym_bind_regs rErr
          refine reaches_forget_sliceRef slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
            (pkb_err_push_u_at_580 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x1 dq
              { sd with pendingKyberPreKey := some pkb } bs res (paCur - E.err72P) (saCur - E.err72S)
              physOut slotsOut rb hsp hsp512 hd2 herr_none (by omega) (by omega)
              hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl)
      · sep_rw [Entails.of_eq hlast_bs.symm]
        have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false := by clear *- hlast31; simp at hlast31 ⊢; bv_omega
        sym_bind_regs rS
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; simp only [List.length_cons]; sep_frame)
          (hslice_path rS (ssSavedRegs_upd rS hs)
            (by dsimp only [rS]; simp only [List.length_cons]) (by dsimp only [rS]; simp only [List.length_cons])
            hx19 rfl rfl rfl rfl (Or.inr hb7))
  · sep_rw [Entails.of_eq hcons_bs.symm]
    have htbnz63' : (b0.signExtend 64).getLsbD 63 = false := by rw [signExtend64_lsb63_eq]; simpa using htbnz63
    have hdv := decodeVarint_fast1 (rest := rest) htbnz63'
    obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
    sym_steps to 0x650; sym_bind_regs rVal
    exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hcur_adv]; sep_frame)
      (pkb_key_validate_at_650 (r := rVal) E depth targetRem fuel selfPtr bufPtrPtr slicePtr dataPtr (b0.signExtend 64)
        dq sd pkb bs (b0 :: rest) rest res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hd32 hbs_cap hbnd
        hr_le hr_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode
        (ssSavedRegs_upd rVal hs) rfl rfl rfl hx19 rfl
        (fun rNext pkb' bs2 tag wt paN saN hdk hm_ok => hk_step rNext pkb' rest bs2 tag wt paN saN hdk hm_ok))

set_option maxHeartbeats 400000 in
theorem pkb_loop_at_5d4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx) (depth targetRem : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hrem_le : targetRem ≤ bs.length)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) :
    ∀ (fuel : Nat) {r : MachineRegs} (pkb : ProtoPendingKyberData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length - targetRem < fuel → cur.length ≤ bs.length → cur = bs.drop (bs.length - cur.length) →
      res = (decodeSubmessageLoop (mergePendingKyberField (depth - 1)) targetRem fuel pkb cur).map
        (fun (pkb', cur') => ({ sd with pendingKyberPreKey := some pkb' }, cur')) →
      genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldP E.errP targetRem fuel pkb cur ≤ paCur →
      genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldS E.errS targetRem fuel pkb cur ≤ saCur →
      physOut ≤ paCur - genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldP E.errP targetRem fuel pkb cur →
      slotsOut ≤ saCur - genLoopCost (mergePendingKyberField (depth - 1)) E.pkbFieldS E.errS targetRem fuel pkb cur →
      SsSavedRegs rb r → r.x0 = selfPtr → r.x3 = bufPtrPtr →
      r.x19.truncate 32 = BitVec.ofNat 32 (depth - 1) → r.x21 = BitVec.ofNat 64 targetRem →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x5d4#64)
        (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
          SessionStructureOwn E.Block selfPtr .full { sd with pendingKyberPreKey := some pkb } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
          ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
        (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)
  | 0, _, _, _, _, _, hfuel, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, r, pkb, cur, paCur, saCur, hfuel, hcur_le, hdrop, hres,
      hpa_in, hsa_in, hpa_out, hsa_out, hs, hx0, hx3, hx19, hx21 => by
    have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
    have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
    have hbs_lt64 := proto_cap_lt64 hbs_cap
    have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
    have hrem_lt64 : targetRem < 2 ^ 64 := Nat.lt_of_le_of_lt hrem_le hbs_lt64
    sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hcur_bd⟩
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr_eq : r = { r with
        x0 := selfPtr, x3 := bufPtrPtr, x21 := BitVec.ofNat 64 targetRem,
        x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
      cases r; dsimp at hsp_r hx29_r hx0 hx3 hx21; subst hsp_r hx29_r hx0 hx3 hx21; rfl
    rw [hr_eq]; dsimp only [SsSavedArea]; sym_steps; sym_branch hls
    · have hle_rem : cur.length ≤ targetRem := (ule64_ofNat_iff hcur_lt64 hrem_lt64).mp (by simpa using hls)
      sym_branch heq_rem
      · have heq : cur.length = targetRem := by
          simp only [beq_iff_eq] at heq_rem
          have ht := congrArg BitVec.toNat heq_rem
          rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hrem_lt64] at ht
        simp only [decodeSubmessageLoop, genLoopCost, heq, le_refl, ↓reduceIte, Option.map_some, Nat.sub_zero] at hres hpa_out hsa_out
        sym_steps to 0x760; sym_bind_regs rOk
        have hcur_pack := pack_cursor_u64 (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
          (dPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) (cur := cur) hbp8 hsl16 hcur_bd
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hcur_pack]; sep_frame)
          (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq
            { sd with pendingKyberPreKey := some pkb } bs cur res paCur saCur physOut slotsOut rb
            hsp hsp512 hres hpa_out hsa_out hcode (ssSavedRegs_upd rOk hs) rfl)
      · have hne : cur.length ≠ targetRem := by intro heq; subst heq; simp at heq_rem
        simp only [decodeSubmessageLoop, genLoopCost, hle_rem, hne, ↓reduceIte, Option.map_none] at hres hpa_in hsa_in hpa_out hsa_out
        sym_steps to 0x570; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
          (pkb_err_word_u_at_570 (r := rErr) E depth 8 selfPtr bufPtrPtr slicePtr dataPtr
            (speTagBaseWord + BitVec.ofNat 64 8) dq { sd with pendingKyberPreKey := some pkb } bs res
            paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres (by decide) rfl
            (by omega) (by omega) hpl hcode (ssSavedRegs_upd rErr hs) rfl)
    · have hgt_rem : targetRem < cur.length := by
        have hnot : ¬ (BitVec.ofNat 64 cur.length ≤ BitVec.ofNat 64 targetRem) := by simpa using hls
        rw [ule64_ofNat_iff hcur_lt64 hrem_lt64] at hnot; omega
      sym_bind_regs rKey
      exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
        (pkb_key_varint_at_5e4 (r := rKey) E depth targetRem fuel selfPtr bufPtrPtr slicePtr dataPtr dq sd pkb bs cur res
          paCur saCur physOut slotsOut rb hsp hsp512 hd2 hd32 hbs_cap hbnd hbp8 hsl16 hcur_le hdrop hgt_rem
          hpa_in hsa_in (fun hn => by rw [hres, hn]; rfl) (fun _ => hpa_out) (fun _ => hsa_out)
          hpl hcode (ssSavedRegs_upd rKey hs) rfl rfl rfl hx19 rfl rfl
          (fun rNext pkb' bs1 bs2 tag wt paN saN hdk hm_ok hbs2_le hbs2_drop hsN hx0N hx3N h19N h21N hpaN hsaN => by
            have hnle : ¬ cur.length ≤ targetRem := by omega
            simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk, hm_ok] at hres hpa_in hsa_in hpa_out hsa_out
            obtain ⟨k1, hk1, _, hbs1_eq, _, _⟩ := decodeKey_some_drop hdk
            obtain ⟨_, _, hbs2_eq⟩ := mergePendingKyberField_some_drop hm_ok
            have hbs2_lt : bs2.length < cur.length := by rw [hbs2_eq, hbs1_eq, List.length_drop, List.length_drop]; omega
            exact pkb_loop_at_5d4 E depth targetRem selfPtr bufPtrPtr slicePtr dataPtr dq sd bs res physOut slotsOut rb
              hsp hsp512 hd2 hd32 hbs_cap hbnd hrem_le hpl hcode fuel pkb' bs2 paN saN
              (by omega) hbs2_le hbs2_drop hres (by omega) (by omega) (by omega) (by omega) hsN hx0N hx3N h19N h21N))

end LibsignalBinary.Proofs.Protocol.SessionMerge4d
