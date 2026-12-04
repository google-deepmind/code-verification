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
import LibsignalBinary.Proofs.Protocol.SessionMerge4f
import LibsignalBinary.Proofs.Protocol.SessionMerge4g
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import

/-!
# Unified `P029` (`SessionStructure::merge_field`) `PendingPreKey` Inner Loop (`SessionMerge4h`)

Proves `ppk_key_varint_at_798` and `ppk_loop_at_788` parameterized by `ProtoMergeEnv`, for
[LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4h

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit regsOwn Reaches)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord
  ProtoPendingPreKeyData ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP
  decodeSubmessageLoop mergePendingPreKeyField decodeKey_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (mergePendingPreKeyField_some_drop
  decodeVarint_fast1)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 sub_ptr_bound
  reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  ule64_ofNat_iff decodeKey_none_of_varint_none
  uninit160_8_24_128 len_ge11_of_hbhi10 pack_cursor_u64)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (sessionStructureMergeFieldAtom
  mov_w_trunc8 mov_w_trunc32 ss_sub240_bound ss_sp0_aligned
  SsSavedRegs ssSavedRegs_upd ssSavedRegs_post_call SsSavedArea ss_ok_ret_at_760)
open LibsignalBinary.Proofs.Protocol.SessionMerge4c (forget_sret24_at_8_240)
open LibsignalBinary.Proofs.Protocol.SessionMerge4f (d8_after_call ppk_err_push_u_at_738
  ppk_err_word_u_at_728)
open LibsignalBinary.Proofs.Protocol.SessionMerge4g (ppk_key_validate_at_804)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
  ProtoMergeEnv SsMergeUnifiedPost)

attribute [local simp] mov_w_trunc8 mov_w_trunc32
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30

/-! ## 1. `PendingPreKey` Key Varint (`+0x798`) & Inner Loop (`+0x788`) -/

set_option maxHeartbeats 400000 in
private theorem ppk_key_varint_at_798 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth targetRem fuel : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (bs cur : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length)) (hgt_rem : targetRem < cur.length)
    (hpa_in : genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldP E.errP targetRem (fuel + 1) ppk cur ≤ paCur)
    (hsa_in : genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldS E.errS targetRem (fuel + 1) ppk cur ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergePendingPreKeyField (depth - 1)) targetRem (fuel + 1) ppk cur = none → res = none)
    (herr_pa : decodeSubmessageLoop (mergePendingPreKeyField (depth - 1)) targetRem (fuel + 1) ppk cur = none →
      physOut ≤ paCur - genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldP E.errP targetRem (fuel + 1) ppk cur)
    (herr_sa : decodeSubmessageLoop (mergePendingPreKeyField (depth - 1)) targetRem (fuel + 1) ppk cur = none →
      slotsOut ≤ saCur - genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldS E.errS targetRem (fuel + 1) ppk cur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = selfPtr) (hx2 : r.x2 = BitVec.ofNat 64 cur.length) (hx3 : r.x3 = bufPtrPtr)
    (hx19 : r.x19 = selfPtr + 0xf8#64) (hx20 : r.x20.truncate 32 = BitVec.ofNat 32 (depth - 1))
    (hx21 : r.x21 = BitVec.ofNat 64 targetRem) (hx22 : r.x22 = slicePtr) (hd8 : r.simd.v8.truncate 64 = 1#64)
    (hk_step : ∀ (rNext : MachineRegs) (ppk' : ProtoPendingPreKeyData) (bs1 bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) → mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = some (ppk', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → SsSavedRegs rb rNext →
      rNext.x0 = selfPtr → rNext.x3 = bufPtrPtr → rNext.x19 = selfPtr + 0xf8#64 →
      rNext.x20.truncate 32 = BitVec.ofNat 32 (depth - 1) → rNext.x21 = BitVec.ofNat 64 targetRem →
      rNext.simd.v8.truncate 64 = 1#64 →
      paCur - E.ppkFieldP ppk tag wt bs1 ≤ paNext → saCur - E.ppkFieldS ppk tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x788#64)
        (ctx ∗ regsOwn rNext ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
          SessionStructureOwn E.Block selfPtr .full { sd with pendingPreKey := some ppk' } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x798#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full { sd with pendingPreKey := some ppk } ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_bnds := E.ssSubStack_bounds depth hd2
  have hst_sl := hst_bnds.2.2.1; have hst_slow := hst_bnds.2.2.2.1
  have hv7d0 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x7d0
  have hv908 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x908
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
      x19 := selfPtr + 0xf8#64, x21 := BitVec.ofNat 64 targetRem, x22 := slicePtr,
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx2 hx3 hx19 hx21 hx22; subst hsp_r hx29_r hx0 hx2 hx3 hx19 hx21 hx22; rfl
  rw [hr_eq]; have hcons_bs := ptsTo_sub_cons_u8 (dq := dq) hbs_cap hbnd hcur_le hdrop
  dsimp only at hcons_bs; rw [hcons_bs]; dsimp only [SsSavedArea]; sym_steps; sym_branch htbnz63
  · sep_rw [Entails.of_eq hcons_bs.symm]; have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
    have hslice_path : ∀ (rS : MachineRegs), SsSavedRegs rb rS →
        rS.x1 = dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) →
        rS.x2 = BitVec.ofNat 64 (b0 :: rest).length → rS.x19 = selfPtr + 0xf8#64 →
        rS.x20.truncate 32 = BitVec.ofNat 32 (depth - 1) → rS.x21 = BitVec.ofNat 64 targetRem →
        rS.x22 = slicePtr → rS.x23 = selfPtr → rS.x24 = bufPtrPtr → rS.simd.v8.truncate 64 = 1#64 →
        (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
        Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x7cc#64)
          (ctx ∗ regsOwn rS ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
            SessionStructureOwn E.Block selfPtr .full { sd with pendingPreKey := some ppk } ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗
            ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
          (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
      intro rS hsS hx1S hx2S hx19S hx20S hx21S hx22S hx23S hx24S hd8S hcond
      have hspS := hsS.1; have hx29S := hsS.2.1
      have hrS_eq : rS = { rS with
          x1 := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length),
          x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := selfPtr + 0xf8#64,
          x21 := BitVec.ofNat 64 targetRem, x22 := slicePtr, x23 := selfPtr, x24 := bufPtrPtr,
          x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
        cases rS; dsimp at hspS hx29S hx1S hx2S hx19S hx21S hx22S hx23S hx24S
        subst hspS hx29S hx1S hx2S hx19S hx21S hx22S hx23S hx24S; rfl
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
        · sym_steps to 0x804; sym_bind_regs rVal
          have h24 : ptsToU64 (rb.sp - 240#64 + 24#64) .full (BitVec.ofNat 64 (rest.length + 1 - bs1.length)) =
              ptsTo (rb.sp - 240#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length))) := rfl
          refine forget_sret24_at_8_240 (rb.sp - 240#64) 0#64 key
            (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length)))
            hsp0_bd (by simp [leBytes64]) (by rw [h24]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hcur_adv]; sep_frame)
            (ppk_key_validate_at_804 (r := rVal) E depth targetRem fuel selfPtr bufPtrPtr slicePtr dataPtr key dq sd ppk
              bs (b0 :: rest) bs1 res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hd32 hbs_cap hbnd
              hbs1_le hbs1_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode
              (ssSavedRegs_post_call rVal hsS hcall_cs) rfl rfl rfl rfl hx20S rfl (d8_after_call rVal hd8S hcall_cs)
              (fun rNext ppk' bs2 tag wt paN saN hdk hm_ok => hk_step rNext ppk' bs1 bs2 tag wt paN saN hdk hm_ok))
      | none =>
        dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
        have hdk_n := decodeKey_none_of_varint_none hdv
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_steps to 0x738; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
        refine forget_sret24_at_8_240 (rb.sp - 240#64) 1#64 boxPtr pad8 hsp0_bd hpad8 (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
          (ppk_err_push_u_at_738 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr boxPtr dq
            { sd with pendingPreKey := some ppk } bs res (paCur - E.err72P) (saCur - E.err72S)
            physOut slotsOut rb hsp hsp512 hd2 herr_none (by omega) (by omega)
            hpl hcode (ssSavedRegs_post_call rErr hsS hcall_cs) rfl)
    sym_steps; sym_branch hbhi10
    · sym_bind_regs rS
      exact Reaches.mono_pre (by dsimp only [SsSavedArea]; simp only [List.length_cons]; sep_frame)
        (hslice_path rS (ssSavedRegs_upd rS hs)
          (by dsimp only [rS]; simp only [List.length_cons]) (by dsimp only [rS]; simp only [List.length_cons])
          rfl hx20 rfl rfl rfl rfl (by dsimp only [rS]; exact hd8) (Or.inl (len_ge11_of_hbhi10 hcur_lt64 (by simpa using hbhi10))))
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
          rw [hx0_0, hx1_k]; sym_steps to 0x804; sym_bind_regs rVal
          exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
            (ppk_key_validate_at_804 (r := rVal) E depth targetRem fuel selfPtr bufPtrPtr slicePtr dataPtr key dq sd ppk
              bs (b0 :: rest) bs1 res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hd32 hbs_cap hbnd
              hbs1_le hbs1_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode
              (ssSavedRegs_post_call rVal hs hcall_cs) rfl rfl rfl rfl hx20 rfl (d8_after_call rVal hd8 hcall_cs)
              (fun rNext ppk' bs2 tag wt paN saN hdk hm_ok => hk_step rNext ppk' bs1 bs2 tag wt paN saN hdk hm_ok))
        | none =>
          dsimp only; sym_open_inv as ⟨hx0_1, _⟩; have hdk_n := decodeKey_none_of_varint_none hdv
          simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
          rw [hx0_1]; sym_steps to 0x738; sym_bind_regs rErr
          refine reaches_forget_sliceRef slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
            (ppk_err_push_u_at_738 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x1 dq
              { sd with pendingPreKey := some ppk } bs res (paCur - E.err72P) (saCur - E.err72S)
              physOut slotsOut rb hsp hsp512 hd2 herr_none (by omega) (by omega)
              hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl)
      · sep_rw [Entails.of_eq hlast_bs.symm]
        have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false := by clear *- hlast31; simp at hlast31 ⊢; bv_omega
        sym_bind_regs rS
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; simp only [List.length_cons]; sep_frame)
          (hslice_path rS (ssSavedRegs_upd rS hs)
            (by dsimp only [rS]; simp only [List.length_cons]) (by dsimp only [rS]; simp only [List.length_cons])
            rfl hx20 rfl rfl rfl rfl (by dsimp only [rS]; exact hd8) (Or.inr hb7))
  · sep_rw [Entails.of_eq hcons_bs.symm]
    have htbnz63' : (b0.signExtend 64).getLsbD 63 = false := by rw [signExtend64_lsb63_eq]; simpa using htbnz63
    have hdv := decodeVarint_fast1 (rest := rest) htbnz63'
    obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
    sym_steps to 0x804; sym_bind_regs rVal
    exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hcur_adv]; sep_frame)
      (ppk_key_validate_at_804 (r := rVal) E depth targetRem fuel selfPtr bufPtrPtr slicePtr dataPtr (b0.signExtend 64)
        dq sd ppk bs (b0 :: rest) rest res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hd32 hbs_cap hbnd
        hr_le hr_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode
        (ssSavedRegs_upd rVal hs) rfl rfl rfl rfl hx20 rfl (by dsimp only [rVal]; exact hd8)
        (fun rNext ppk' bs2 tag wt paN saN hdk hm_ok => hk_step rNext ppk' rest bs2 tag wt paN saN hdk hm_ok))

set_option maxHeartbeats 400000 in
theorem ppk_loop_at_788 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    ∀ (fuel : Nat) {r : MachineRegs} (ppk : ProtoPendingPreKeyData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length - targetRem < fuel → cur.length ≤ bs.length → cur = bs.drop (bs.length - cur.length) →
      res = (decodeSubmessageLoop (mergePendingPreKeyField (depth - 1)) targetRem fuel ppk cur).map
        (fun (ppk', cur') => ({ sd with pendingPreKey := some ppk' }, cur')) →
      genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldP E.errP targetRem fuel ppk cur ≤ paCur →
      genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldS E.errS targetRem fuel ppk cur ≤ saCur →
      physOut ≤ paCur - genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldP E.errP targetRem fuel ppk cur →
      slotsOut ≤ saCur - genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldS E.errS targetRem fuel ppk cur →
      SsSavedRegs rb r → r.x0 = selfPtr → r.x3 = bufPtrPtr → r.x19 = selfPtr + 0xf8#64 →
      r.x20.truncate 32 = BitVec.ofNat 32 (depth - 1) → r.x21 = BitVec.ofNat 64 targetRem →
      r.simd.v8.truncate 64 = 1#64 →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x788#64)
        (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
          SessionStructureOwn E.Block selfPtr .full { sd with pendingPreKey := some ppk } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
          ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
        (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)
  | 0, _, _, _, _, _, hfuel, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, r, ppk, cur, paCur, saCur, hfuel, hcur_le, hdrop, hres,
      hpa_in, hsa_in, hpa_out, hsa_out, hs, hx0, hx3, hx19, hx20, hx21, hd8 => by
    have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
    have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
    have hbs_lt64 := proto_cap_lt64 hbs_cap
    have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
    have hrem_lt64 : targetRem < 2 ^ 64 := Nat.lt_of_le_of_lt hrem_le hbs_lt64
    sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hcur_bd⟩
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr_eq : r = { r with
        x0 := selfPtr, x3 := bufPtrPtr, x19 := selfPtr + 0xf8#64, x21 := BitVec.ofNat 64 targetRem,
        x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
      cases r; dsimp at hsp_r hx29_r hx0 hx3 hx19 hx21; subst hsp_r hx29_r hx0 hx3 hx19 hx21; rfl
    rw [hr_eq]; dsimp only [SsSavedArea]; sym_steps; sym_branch hls
    · have hle_rem : cur.length ≤ targetRem := (ule64_ofNat_iff hcur_lt64 hrem_lt64).mp (by simpa using hls)
      sym_branch hne_rem
      · have hne : cur.length ≠ targetRem := by intro heq; subst heq; simp at hne_rem
        simp only [decodeSubmessageLoop, genLoopCost, hle_rem, hne, ↓reduceIte, Option.map_none] at hres hpa_in hsa_in hpa_out hsa_out
        sym_steps to 0x728; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
          (ppk_err_word_u_at_728 (r := rErr) E depth 8 selfPtr bufPtrPtr slicePtr dataPtr
            (speTagBaseWord + BitVec.ofNat 64 8) dq { sd with pendingPreKey := some ppk } bs res
            paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres (by decide) rfl
            (by omega) (by omega) hpl hcode (ssSavedRegs_upd rErr hs) rfl)
      · have heq : cur.length = targetRem := by
          simp only [bne_eq_false_iff_eq] at hne_rem
          have ht := congrArg BitVec.toNat hne_rem
          rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hrem_lt64] at ht
        simp only [decodeSubmessageLoop, genLoopCost, heq, le_refl, ↓reduceIte, Option.map_some, Nat.sub_zero] at hres hpa_out hsa_out
        sym_steps to 0x760; sym_bind_regs rOk
        have hcur_pack := pack_cursor_u64 (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
          (dPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) (cur := cur) hbp8 hsl16 hcur_bd
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hcur_pack]; sep_frame)
          (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq
            { sd with pendingPreKey := some ppk } bs cur res paCur saCur physOut slotsOut rb
            hsp hsp512 hres hpa_out hsa_out hcode (ssSavedRegs_upd rOk hs) rfl)
    · have hgt_rem : targetRem < cur.length := by
        have hnot : ¬ (BitVec.ofNat 64 cur.length ≤ BitVec.ofNat 64 targetRem) := by simpa using hls
        rw [ule64_ofNat_iff hcur_lt64 hrem_lt64] at hnot; omega
      sym_bind_regs rKey
      exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
        (ppk_key_varint_at_798 (r := rKey) E depth targetRem fuel selfPtr bufPtrPtr slicePtr dataPtr dq sd ppk bs cur res
          paCur saCur physOut slotsOut rb hsp hsp512 hd2 hd32 hbs_cap hbnd hbp8 hsl16 hcur_le hdrop hgt_rem
          hpa_in hsa_in (fun hn => by rw [hres, hn]; rfl) (fun _ => hpa_out) (fun _ => hsa_out)
          hpl hcode (ssSavedRegs_upd rKey hs) rfl rfl rfl rfl hx20 rfl rfl (by dsimp only [rKey]; exact hd8)
          (fun rNext ppk' bs1 bs2 tag wt paN saN hdk hm_ok hbs2_le hbs2_drop hsN hx0N hx3N h19N h20N h21N hd8N hpaN hsaN => by
            have hnle : ¬ cur.length ≤ targetRem := by omega
            simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk, hm_ok] at hres hpa_in hsa_in hpa_out hsa_out
            obtain ⟨k1, hk1, _, hbs1_eq, _, _⟩ := decodeKey_some_drop hdk
            obtain ⟨_, _, hbs2_eq⟩ := mergePendingPreKeyField_some_drop hm_ok
            have hbs2_lt : bs2.length < cur.length := by rw [hbs2_eq, hbs1_eq, List.length_drop, List.length_drop]; omega
            exact ppk_loop_at_788 E depth targetRem selfPtr bufPtrPtr slicePtr dataPtr dq sd bs res physOut slotsOut rb
              hsp hsp512 hd2 hd32 hbs_cap hbnd hrem_le hpl hcode fuel ppk' bs2 paN saN
              (by omega) hbs2_le hbs2_drop hres (by omega) (by omega) (by omega) (by omega)
              hsN hx0N hx3N h19N h20N h21N hd8N))

end LibsignalBinary.Proofs.Protocol.SessionMerge4h
