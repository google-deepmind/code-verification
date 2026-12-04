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
import LibsignalBinary.Proofs.Protocol.SessionMerge3h
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge4c
import LibsignalBinary.Proofs.Protocol.SessionMerge4d
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import

/-!
# Unified `P029` (`SessionStructure::merge_field`) Tag 14 (`PendingKyberPreKey`) Entry (`SessionMerge4e`)

Proves `init_opt_pkb_at_174` and `ss_arm_tag14_at_174` (`tag = 14`, `pending_kyber_pre_key`)
parameterized by `ProtoMergeEnv`, for [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4e

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches ptsTo_append pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord vecNoneNicheWord RustVecU8Own
  OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptyPendingKyber
  decodeSubmessageLoop mergeLengthDelimited mergePendingKyberField mergeSessionStructureField
  varintErrPhys varintErrSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (decodeVarint_fast1)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  reaches_forget_any uninit_split ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq reaches_forget_cursor
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  pack_empty_vec_u8 ptsTo_pair64_split uninit160_8_24_128 sub_bv_of_ge len_ge11_of_hbhi10 pack_cursor_u64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3h (reaches_peek_vecU8_cap)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (sessionStructureMergeFieldAtom
  mov_w_trunc8 mov_w_trunc32 ss_sub240_bound ss_sp0_aligned
  SsSavedRegs ssSavedRegs_upd ssSavedRegs_post_call SsSavedArea reaches_ss_err_from_heap)
open LibsignalBinary.Proofs.Protocol.SessionMerge4c (forget_sret24_at_8_240 SsWithoutPkbOwn
  unpack_session_pkb pack_session_with_pkb pkb_wt_err_at_3d8
  pkb_err_push_u_at_580 pkb_err_word_u_at_570)
open LibsignalBinary.Proofs.Protocol.SessionMerge4d (pkb_loop_at_5d4)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genDelimitedCost uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
  ProtoMergeEnv SsMergeUnifiedPost)

attribute [local simp] mov_w_trunc8 mov_w_trunc32
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30

attribute [local irreducible] SsWithoutPkbOwn

theorem cap_add1_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 != 0#64) = true := by
  rw [bne_iff_ne]; intro heq; have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cap + 1 < 2 ^ 64)] at ht; omega

theorem sub_w32_one {v : BitVec 64} {d : Nat} (hd2 : 2 ≤ d) (hd32 : d < 2 ^ 32)
    (hv : v.truncate 32 = BitVec.ofNat 32 d) :
    (BitVec.zeroExtend 64 (v.truncate 32 - 1#32)).truncate 32 = BitVec.ofNat 32 (d - 1) := by
  rw [show ∀ x : BitVec 32, (BitVec.zeroExtend 64 x).truncate 32 = x from fun x => by ext i; simp, hv]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

private theorem trunc32_and64 (a b : BitVec 64) :
    (a &&& b).truncate 32 = a.truncate 32 &&& b.truncate 32 := by ext i; simp

theorem and255_cmp32_wt_eq {x2 : BitVec 64} {wt : WireType}
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x2) &&& 1095216660735#64) =
      BitVec.ofNat 32 wt.toNat := by
  rw [trunc32_and64]
  have hc : (1095216660735#64 : BitVec 64).truncate 32 = 255#32 := rfl
  have hz : (BitVec.zeroExtend 64 (BitVec.truncate 32 x2)).truncate 32 = x2.truncate 32 := by ext i; simp
  rw [hc, hz]
  have htr : x2.truncate 32 &&& 255#32 = BitVec.zeroExtend 32 (x2.truncate 8) := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_setWidth]
    by_cases h8 : i < 8
    · have hff : (255#32)[i] = true := by revert i; decide
      simp [h8, hff]
    · have hff : (255#32)[i] = false := by revert i hi h8; decide
      simp [h8, hff]
  rw [htr, hx2]; cases wt <;> rfl

theorem pack_vecU8_from_peek {block : BitVec 64 → Nat → SepProp} {p ptr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (h24 : p.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63) (hp_ne : ptr ≠ 0#64) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full ptr ∗
     ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     (if cap = 0 then Carbon.emp else ptsTo ptr .full bs ∗
       ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)) ⊢
    RustVecU8Own block p .full bs := by
  unfold RustVecU8Own; simp only [↓reduceIte]
  refine Entails.trans ?_ (Carbon.sepExists_intro _ cap)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ ptr)
  exact pure_sepConj_intro_left ⟨h24, hle, hc63, hp_ne, hbd⟩ Entails.rfl

theorem uninit28_16_8_4 (p : BitVec 64) (hbd : p.toNat + 28 ≤ 2 ^ 64) :
    ptsToUninit p 28 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 4) := by
  have h0 : ptsToUninit p 28 = ptsToUninit (p + 0#64) (28 - 0) := by rw [BitVec.add_zero]
  rw [h0, uninit_split p 0 16 28 (by omega) (by omega), uninit_split p 16 8 28 (by omega) (by omega), BitVec.add_zero]

/-! ## 1. `Option<PendingKyberPreKey>` Niche Init (`+0x174`) & Tag 14 Entry -/

private theorem init_opt_pkb_at_174 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (rb : MachineRegs)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r) (hx0 : r.x0 = selfPtr)
    (hk : ∀ r1 : MachineRegs, SsSavedRegs rb r1 →
      r1.x0 = selfPtr → r1.x2 = r.x2 → r1.x3 = r.x3 → r1.x4 = r.x4 →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x190#64)
        (ctx ∗ regsOwn r1 ∗ SsSavedArea rb (E.ssSubStack depth) ∗
          SessionStructureOwn E.Block selfPtr .full
            { sd with pendingKyberPreKey := some (sd.pendingKyberPreKey.getD emptyPendingKyber) } ∗ Frame) post) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x174#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        SessionStructureOwn E.Block selfPtr .full sd ∗ Frame) post := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have _hsp0_bd := ss_sub240_bound hsp240; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := selfPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0; subst hsp_r hx29_r hx0; rfl
  rw [hr_eq]; sep_rw [unpack_session_pkb E.Block selfPtr sd]; sym_open_inv as ⟨h344⟩; dsimp only [SsSavedArea]
  cases hpkb : sd.pendingKyberPreKey with
  | none =>
    simp only [hpkb, Option.getD_none] at hk ⊢
    dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨tail, hpkb32, htail24⟩
    have hl20 : (tail.take 20).length = 20 := List.length_take_of_le (by omega)
    have hl4 : (tail.drop 20).length = 4 := by simp [htail24]
    have hsplit_t : ptsTo (selfPtr + 0x130#64) .full tail =
        (ptsTo (selfPtr + 0x130#64) .full (tail.take 20) ∗ ptsTo (selfPtr + 0x144#64) .full (tail.drop 20)) := by
      conv_lhs => rw [(List.take_append_drop 20 tail).symm]
      have ha := ptsTo_append (addr := selfPtr + 0x130#64) (dq := .full) (bs1 := tail.take 20) (bs2 := tail.drop 20) (by simp [hl20, hl4])
      rwa [hl20, show (selfPtr + 0x130#64) + 20#64 = selfPtr + 0x144#64 by bv_omega] at ha
    simp only [show (selfPtr + 0x128#64) + 8#64 = selfPtr + 0x130#64 by bv_omega]
    rw [hsplit_t]; sym_steps to 0x180
    have hcomb28 : (ptsToU64 (selfPtr + 0x128#64) .full vecNoneNicheWord ∗ ptsTo (selfPtr + 0x130#64) .full (tail.take 20)) =
        ptsTo (selfPtr + 0x128#64) .full (leBytes64 vecNoneNicheWord ++ tail.take 20) := by
      have h := (ptsTo_append (addr := selfPtr + 0x128#64) (dq := .full)
        (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail.take 20) (by simp [leBytes64, hl20])).symm
      rwa [show (leBytes64 vecNoneNicheWord).length = 8 by simp, show (selfPtr + 0x128#64) + 8#64 = selfPtr + 0x130#64 by bv_omega] at h
    sep_rw [Entails.of_eq hcomb28]
    refine reaches_forget_any (selfPtr + 0x128#64) (leBytes64 vecNoneNicheWord ++ tail.take 20) 28
      (by simp [leBytes64, hl20]) (by sep_frame; exact Entails.rfl) ?_
    have hu28 := uninit28_16_8_4 (selfPtr + 0x128#64) (by omega)
    simp only [show (selfPtr + 0x128#64) + 16#64 = selfPtr + 0x138#64 by bv_omega,
               show (selfPtr + 0x128#64) + 24#64 = selfPtr + 0x140#64 by bv_omega] at hu28
    rw [hu28]; sym_steps to 0x190; sym_bind_regs r1
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
        ptsTo_pair64_split (selfPtr + 0x128#64) 0#64 1#64 (by omega)]
    simp only [show (selfPtr + 0x128#64) + 8#64 = selfPtr + 0x130#64 by bv_omega]
    have hv := pack_empty_vec_u8 E.Block (selfPtr + 0x128#64) (by omega)
    simp only [show (selfPtr + 0x128#64) + 8#64 = selfPtr + 0x130#64 by bv_omega,
               show (selfPtr + 0x128#64) + 16#64 = selfPtr + 0x138#64 by bv_omega] at hv
    have hpack := pack_session_with_pkb E.Block selfPtr sd emptyPendingKyber (tail.drop 20) h344 hl4
    exact Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64, ptsToU32]; sep_rw [hv]; sep_rw [hpack]; sep_frame)
      (hk r1 (ssSavedRegs_upd r1 hs) rfl rfl rfl rfl)
  | some pkb =>
    simp only [hpkb, Option.getD_some] at hk ⊢
    dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨pad, _, hpad4⟩
    refine reaches_peek_vecU8_cap (selfPtr + 0x128#64) pkb.ciphertext (by sep_frame; exact Entails.rfl)
      fun cap ptr h24_bd hle_c hc63 hp_ne hbd_c => ?_
    sym_steps; sym_branch hne_niche
    · sym_bind_regs r1
      have hv := pack_vecU8_from_peek (block := E.Block) h24_bd hle_c hc63 hp_ne hbd_c
      simp only [show (selfPtr + 0x128#64) + 24#64 = selfPtr + 0x140#64 by bv_omega,
                 show (selfPtr + 0x128#64) + 28#64 = selfPtr + 0x144#64 by bv_omega]
      have hpack := pack_session_with_pkb E.Block selfPtr sd pkb pad h344 hpad4
      exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hv]; sep_rw [hpack]; sep_frame)
        (hk r1 (ssSavedRegs_upd r1 hs) rfl rfl rfl rfl)
    · exfalso; have hne_t := cap_add1_ne_zero hc63; simp only [bne_eq_false_iff_eq] at hne_niche; rw [hne_niche] at hne_t; simp at hne_t

set_option maxHeartbeats 400000 in
private theorem tag14_after_sublen_at_55c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r2 : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr subLen : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (bs bs1 : List (BitVec 8))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hdv : decodeVarint bs = some (subLen, bs1))
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hpa_in : genDelimitedCost (mergePendingKyberField (depth - 1)) E.pkbFieldP E.errP .lengthDelimited (sd.pendingKyberPreKey.getD emptyPendingKyber) bs ≤ paCur)
    (hsa_in : genDelimitedCost (mergePendingKyberField (depth - 1)) E.pkbFieldS E.errS .lengthDelimited (sd.pendingKyberPreKey.getD emptyPendingKyber) bs ≤ saCur)
    (hpa_out : physOut ≤ paCur - genDelimitedCost (mergePendingKyberField (depth - 1)) E.pkbFieldP E.errP .lengthDelimited (sd.pendingKyberPreKey.getD emptyPendingKyber) bs)
    (hsa_out : slotsOut ≤ saCur - genDelimitedCost (mergePendingKyberField (depth - 1)) E.pkbFieldS E.errS .lengthDelimited (sd.pendingKyberPreKey.getD emptyPendingKyber) bs)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hs2 : SsSavedRegs rb r2) (hx0_2 : r2.x0 = selfPtr) (hx3_2 : r2.x3 = bufPtrPtr)
    (hx4_2 : r2.x4.truncate 32 = BitVec.ofNat 32 depth) (hx9_2 : r2.x9 = subLen) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x55c#64)
      (ctx ∗ regsOwn r2 ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full { sd with pendingKyberPreKey := some (sd.pendingKyberPreKey.getD emptyPendingKyber) } ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        ((if bs1.length < subLen.toNat then none
          else decodeSubmessageLoop (mergePendingKyberField (depth - 1))
            (bs1.length - subLen.toNat) (bs1.length + 1) (sd.pendingKyberPreKey.getD emptyPendingKyber) bs1).map
          fun (p', r) => ({ sd with pendingKyberPreKey := some p' }, r)) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have _hsp0_bd := ss_sub240_bound hsp240; have hbs_lt64 := proto_cap_lt64 hbs_cap
  let pkb0 := sd.pendingKyberPreKey.getD emptyPendingKyber
  simp only [genDelimitedCost, beq_self_eq_true, ↓reduceIte, hdv] at hpa_in hsa_in hpa_out hsa_out
  have hbs1_lt64 : bs1.length < 2 ^ 64 := Nat.lt_of_le_of_lt hbs1_le hbs_lt64
  sym_open_inv [ProstBufCursorOwn] as ⟨hbp8', hsl16', hbs1_bd⟩
  have hsp2 := hs2.1; have hx29_2 := hs2.2.1
  have hr2_eq : r2 = { r2 with
      x0 := selfPtr, x3 := bufPtrPtr, x9 := subLen, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r2; dsimp at hsp2 hx29_2 hx0_2 hx3_2 hx9_2; subst hsp2 hx29_2 hx0_2 hx3_2 hx9_2; rfl
  rw [hr2_eq]; dsimp only [SsSavedArea]; sym_steps; sym_branch hge_sub
  · have hge_nat : ¬ bs1.length < subLen.toNat := fun hlt_n =>
      (BitVec.not_lt.mpr (by simpa using hge_sub)) (by rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt64]; exact hlt_n)
    simp only [hge_nat, ↓reduceIte] at hpa_in hsa_in hpa_out hsa_out ⊢
    sym_steps to 0x5d4; sym_bind_regs rLoop
    have hcur_pack := pack_cursor_u64 (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
      (dPtr := dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) (cur := bs1) hbp8' hsl16' hbs1_bd
    exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hcur_pack]; sep_frame)
      (pkb_loop_at_5d4 E depth (bs1.length - subLen.toNat) selfPtr bufPtrPtr slicePtr dataPtr dq sd bs _ physOut slotsOut rb
        hsp hsp512 hd2 hd32 hbs_cap hbnd (by omega) hpl hcode (bs1.length + 1) (r := rLoop) pkb0 bs1 paCur saCur
        (by omega) hbs1_le hbs1_drop rfl (by dsimp only [pkb0] at *; omega) (by dsimp only [pkb0] at *; omega)
        (by dsimp only [pkb0] at *; omega) (by dsimp only [pkb0] at *; omega)
        (ssSavedRegs_upd rLoop hs2) rfl rfl (by dsimp only [rLoop]; exact sub_w32_one hd2 hd32 hx4_2)
        (by dsimp only [rLoop]; exact sub_bv_of_ge hbs1_lt64 hge_nat))
  · have hlt_nat : bs1.length < subLen.toNat := by
      have hlt_bv : BitVec.ofNat 64 bs1.length < subLen := BitVec.not_le.mp (by simpa using hge_sub)
      rwa [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt64] at hlt_bv
    simp only [hlt_nat, ↓reduceIte, Option.map_none, Nat.add_zero] at hpa_in hsa_in hpa_out hsa_out ⊢
    sym_steps to 0x570; sym_bind_regs rErr
    refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
      (pkb_err_word_u_at_570 (r := rErr) E depth 7 selfPtr bufPtrPtr slicePtr dataPtr
        (speTagBaseWord + BitVec.ofNat 64 7) dq { sd with pendingKyberPreKey := some pkb0 } bs none
        paCur saCur physOut slotsOut rb hsp hsp512 hd2 rfl (by decide) rfl
        (by omega) (by omega) hpl hcode (ssSavedRegs_upd rErr hs2) rfl)

set_option maxHeartbeats 400000 in
/-- `tag = 14` (`+0x174`, `pending_kyber_pre_key : Option<PendingKyberPreKey>` at `+0x128`). -/
theorem ss_arm_tag14_at_174 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (bs : List (BitVec 8))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpa_in : genDelimitedCost (mergePendingKyberField (depth - 1)) E.pkbFieldP E.errP wt (sd.pendingKyberPreKey.getD emptyPendingKyber) bs ≤ paCur)
    (hsa_in : genDelimitedCost (mergePendingKyberField (depth - 1)) E.pkbFieldS E.errS wt (sd.pendingKyberPreKey.getD emptyPendingKyber) bs ≤ saCur)
    (hpa_out : physOut ≤ paCur - genDelimitedCost (mergePendingKyberField (depth - 1)) E.pkbFieldP E.errP wt (sd.pendingKyberPreKey.getD emptyPendingKyber) bs)
    (hsa_out : slotsOut ≤ saCur - genDelimitedCost (mergePendingKyberField (depth - 1)) E.pkbFieldS E.errS wt (sd.pendingKyberPreKey.getD emptyPendingKyber) bs)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hs : SsSavedRegs rb r) (hx0 : r.x0 = selfPtr)
    (hx2 : r.x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx3 : r.x3 = bufPtrPtr) (hx4 : r.x4.truncate 32 = BitVec.ofNat 32 depth) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x174#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 14 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_bnds := E.ssSubStack_bounds depth hd2
  have hst_sl := hst_bnds.2.2.1; have hst_slow := hst_bnds.2.2.2.1
  have hv4e4 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x4e4
  have hvab0 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0xab0
  have hsum := E.err_sum_eq; have hbs_lt64 := proto_cap_lt64 hbs_cap
  refine Reaches.mono_pre (by sep_frame)
    (init_opt_pkb_at_174 E depth selfPtr sd rb
      (ptsToUninit (rb.sp - 240#64) 160 ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 14 wt bs) physOut slotsOut rb)
      hsp512 hcode hs hx0 (fun r1 hs1 hx0_1 hx2_1 hx3_1 hx4_1 => ?_))
  let pkb0 := sd.pendingKyberPreKey.getD emptyPendingKyber
  have hsp1 := hs1.1; have hx29_1 := hs1.2.1
  have hr1_eq : r1 = { r1 with
      x0 := selfPtr, x3 := bufPtrPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    rw [hx3] at hx3_1; cases r1; dsimp at hsp1 hx29_1 hx0_1 hx3_1; subst hsp1 hx29_1 hx0_1 hx3_1; rfl
  rw [hr1_eq]; dsimp only [SsSavedArea]; have hand8 := and255_cmp32_wt_eq (hx2_1 ▸ hx2)
  sym_steps; sym_branch hne_ld
  · have hwt_ne : (wt == .lengthDelimited) = false := by
      rw [hand8] at hne_ld; cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    simp only [mergeSessionStructureField, mergeLengthDelimited, genDelimitedCost,
      hwt_ne, Bool.false_eq_true, ↓reduceIte, Option.map_none, Nat.add_zero] at hpa_in hsa_in hpa_out hsa_out ⊢
    sym_bind_regs rErr
    refine reaches_forget_cursor bufPtrPtr slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_ss_err_from_heap E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs none
      paCur saCur physOut slotsOut rb rfl (by omega) (by omega) (by sep_frame; exact Entails.rfl)
      fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ _ _ => ?_
    refine Reaches.mono_pre ?_
      (pkb_wt_err_at_3d8 (r := rErr) mErr depth selfPtr bufPtrPtr slicePtr dataPtr dq
        { sd with pendingKyberPreKey := some pkb0 } bs none paE saE paFloorE saFloorE rb
        hsp (by rw [hCh]; exact hsp512) hd2 rfl
        (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
        (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega) hpl hcode hext (ssSavedRegs_upd rErr hs1))
    dsimp only [SsSavedArea]; rw [hSub, hBlk]; sep_frame
  · have hwt_eq : wt = .lengthDelimited := by
      rw [hand8] at hne_ld; cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    subst hwt_eq; have hpa_in0 := hpa_in; have hsa_in0 := hsa_in; have hpa_out0 := hpa_out; have hsa_out0 := hsa_out
    simp only [mergeSessionStructureField, mergeLengthDelimited, genDelimitedCost, beq_self_eq_true, ↓reduceIte] at hpa_in hsa_in hpa_out hsa_out ⊢
    let hafter_sublen := fun (r2 : MachineRegs) (subLen : BitVec 64) (bs1 : List (BitVec 8))
      (hdv : decodeVarint bs = some (subLen, bs1))
      (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
      (hs2 : SsSavedRegs rb r2) (hx0_2 : r2.x0 = selfPtr) (hx3_2 : r2.x3 = bufPtrPtr)
      (hx4_2 : r2.x4.truncate 32 = BitVec.ofNat 32 depth) (hx9_2 : r2.x9 = subLen) =>
      tag14_after_sublen_at_55c (r2 := r2) E depth selfPtr bufPtrPtr slicePtr dataPtr subLen dq sd bs bs1
        paCur saCur physOut slotsOut rb hsp hsp512 hd2 hd32 hbs_cap hbnd hdv hbs1_le hbs1_drop
        hpa_in0 hsa_in0 hpa_out0 hsa_out0 hpl hcode hs2 hx0_2 hx3_2 hx4_2 hx9_2
    sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hcur_bd⟩; sym_steps; sym_branch hcbz_cur
    · have hnil := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hbs_lt64).mp hcbz_cur); subst hnil
      simp only [decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux, Option.map_none, Nat.add_zero] at hpa_in hsa_in hpa_out hsa_out ⊢
      sym_steps to 0x570; sym_bind_regs rErr
      refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
        (pkb_err_word_u_at_570 (r := rErr) E depth 1 selfPtr bufPtrPtr slicePtr dataPtr
          (speTagBaseWord + BitVec.ofNat 64 1) dq { sd with pendingKyberPreKey := some pkb0 } [] none
          paCur saCur physOut slotsOut rb hsp hsp512 hd2 rfl (by decide) rfl (by omega) (by omega) hpl hcode (ssSavedRegs_upd rErr hs1) rfl)
    · rcases bs with _ | ⟨b0, rest⟩
      · simp at hcbz_cur
      have hpa_ve : E.errP ≤ paCur := by omega
      have hsa_ve : E.errS ≤ saCur := by omega
      have hcur_le : (b0 :: rest).length ≤ (b0 :: rest).length := Nat.le_refl _
      have hdrop : b0 :: rest = (b0 :: rest).drop ((b0 :: rest).length - (b0 :: rest).length) := by simp
      have hcons_bs := ptsTo_sub_cons_u8 (dq := dq) hbs_cap hbnd hcur_le hdrop
      dsimp only at hcons_bs; simp only [List.length_cons, Nat.sub_self, BitVec.add_zero] at hcons_bs
      rw [hcons_bs]; sym_steps; sym_branch htbnz63
      · sep_rw [Entails.of_eq hcons_bs.symm]; have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
        have hslice_sub : ∀ (rS : MachineRegs), SsSavedRegs rb rS →
            rS.x1 = dataPtr → rS.x2 = BitVec.ofNat 64 (b0 :: rest).length →
            rS.x19 = slicePtr → rS.x20.truncate 32 = BitVec.ofNat 32 depth → rS.x21 = selfPtr → rS.x22 = bufPtrPtr →
            (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
            Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x4e0#64)
              (ctx ∗ regsOwn rS ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
                SessionStructureOwn E.Block selfPtr .full { sd with pendingKyberPreKey := some pkb0 } ∗
                ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
                ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗
                ptsTo dataPtr dq (b0 :: rest) ∗ E.Heap paCur saCur)
              (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq (b0 :: rest)
                ((match decodeVarint (b0 :: rest) with
                  | none => none
                  | some (subLen, bs1) =>
                    if bs1.length < subLen.toNat then none
                    else decodeSubmessageLoop (mergePendingKyberField (depth - 1))
                      (bs1.length - subLen.toNat) (bs1.length + 1) pkb0 bs1).map
                  fun (p', r) => ({ sd with pendingKyberPreKey := some p' }, r)) physOut slotsOut rb) := by
          intro rS hsS hx1S hx2S hx19S hx20S hx21S hx22S hcond
          have hspS := hsS.1; have hx29S := hsS.2.1
          have hx1S' : rS.x1 = dataPtr + BitVec.ofNat 64 ((b0 :: rest).length - (b0 :: rest).length) := by simp [hx1S]
          have hrS_eq : rS = { rS with
              x1 := dataPtr + BitVec.ofNat 64 ((b0 :: rest).length - (b0 :: rest).length),
              x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := slicePtr, x21 := selfPtr, x22 := bufPtrPtr,
              x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
            cases rS; dsimp at hspS hx29S hx1S' hx2S hx19S hx21S hx22S; subst hspS hx29S hx1S' hx2S hx19S hx21S hx22S; rfl
          rw [hrS_eq]; dsimp only [SsSavedArea]; rw [uninit160_8_24_128 (rb.sp - 240#64) (by omega)]; sym_steps
          have hsret24 : (rb.sp - 240#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
          have hex : ∃ (hne' : b0 :: rest ≠ []), 10 ≤ rest.length ∨ ((b0 :: rest).getLast hne').getLsbD 7 = false :=
            ⟨hne, hcond.imp (fun h => by simp at h; omega) id⟩
          sym_call (E.sub_decode_varint_slice_ok (rb.sp - 240#64 + 8#64) dataPtr dq (b0 :: rest) (b0 :: rest) paCur saCur)
          have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
          cases hdv : decodeVarint (b0 :: rest) with
          | some p =>
            rcases p with ⟨subLen, bs1⟩; dsimp only
            obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
            simp only [List.length_cons, Nat.sub_self, Nat.zero_add] at hcur_adv
            sym_steps; sym_branch hblo
            · exact absurd (by simpa using hblo) hnlt
            · sym_steps to 0x55c; sym_bind_regs r2
              have h24 : ptsToU64 (rb.sp - 240#64 + 24#64) .full (BitVec.ofNat 64 (rest.length + 1 - bs1.length)) =
                  ptsTo (rb.sp - 240#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length))) := rfl
              refine forget_sret24_at_8_240 (rb.sp - 240#64) 0#64 subLen
                (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length)))
                hsp0_bd (by simp [leBytes64]) (by rw [h24]; sep_frame; exact Entails.rfl) ?_
              refine Reaches.mono_pre ?_
                (hafter_sublen r2 subLen bs1 hdv hbs1_le hbs1_drop (ssSavedRegs_post_call r2 hsS hcall_cs)
                  rfl rfl (by dsimp only [r2]; rw [mov_w_trunc32]; exact hx20S) rfl)
              dsimp only [SsSavedArea]; simp only [List.length_cons]; sep_rw [hcur_adv]; sep_frame
          | none =>
            dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
            simp only [hdv, Option.map_none, Nat.add_zero] at hpa_in hsa_in hpa_out hsa_out ⊢
            sym_steps to 0x580; sym_bind_regs rErr
            refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
            refine forget_sret24_at_8_240 (rb.sp - 240#64) 1#64 boxPtr pad8 hsp0_bd hpad8 (by sep_frame; exact Entails.rfl) ?_
            exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
              (pkb_err_push_u_at_580 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr boxPtr dq
                { sd with pendingKyberPreKey := some pkb0 } (b0 :: rest) none (paCur - E.err72P) (saCur - E.err72S)
                physOut slotsOut rb hsp hsp512 hd2 rfl (by omega) (by omega) hpl hcode (ssSavedRegs_post_call rErr hsS hcall_cs) rfl)
        sym_steps; sym_branch hbhi10
        · sym_bind_regs rS
          exact Reaches.mono_pre (by dsimp only [SsSavedArea]; simp only [List.length_cons]; sep_frame)
            (hslice_sub rS (ssSavedRegs_upd rS hs1) rfl (by dsimp only [rS]; simp only [List.length_cons])
              rfl (by dsimp only [rS]; rw [mov_w_trunc32, hx4_1]; exact hx4) rfl rfl
              (Or.inl (len_ge11_of_hbhi10 hbs_lt64 (by simpa using hbhi10))))
        · have hlast_bs := ptsTo_sub_last_u8 (dq := dq) hne hbs_cap hbnd hcur_le hdrop
          dsimp only at hlast_bs; simp only [List.length_cons, Nat.sub_self, Nat.zero_add] at hlast_bs
          rw [hlast_bs]; sym_steps; sym_branch hlast31
          · sep_rw [Entails.of_eq hlast_bs.symm]; sym_steps
            have hcur_pack : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
                ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1))) ⊢
                ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (rest.length - rest.length)) (b0 :: rest) := by
              simp only [Nat.sub_self, BitVec.add_zero]; exact pack_cursor_u64 hbp8 hsl16 hbnd
            sep_rw [hcur_pack]
            sym_call (E.sub_decode_varint_slow_ok bufPtrPtr slicePtr dataPtr dq (b0 :: rest) (b0 :: rest) paCur saCur)
            have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
            cases hdv : decodeVarint (b0 :: rest) with
            | some p =>
              rcases p with ⟨subLen, bs1⟩; dsimp only; sym_open_inv as ⟨hx0_0, hx1_k, hbs1_le, hbs1_drop⟩
              rw [hx0_0, hx1_k]; sym_steps to 0x55c; sym_bind_regs r2
              refine Reaches.mono_pre ?_
                (hafter_sublen r2 subLen bs1 hdv hbs1_le hbs1_drop (ssSavedRegs_post_call r2 hs1 hcall_cs)
                  rfl rfl (by dsimp only [r2]; ext i; simp [hx4_1, ← hx4]) rfl)
              dsimp only [SsSavedArea]; simp only [List.length_cons]; sep_frame
            | none =>
              dsimp only; sym_open_inv as ⟨hx0_1, herr_nz⟩
              simp only [hdv, Option.map_none, Nat.add_zero] at hpa_in hsa_in hpa_out hsa_out ⊢
              rw [hx0_1]; sym_steps; sym_branch hcbnz_err
              · sym_bind_regs rErr
                refine reaches_forget_sliceRef slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
                exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
                  (pkb_err_push_u_at_580 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x1 dq
                    { sd with pendingKyberPreKey := some pkb0 } (b0 :: rest) none (paCur - E.err72P) (saCur - E.err72S)
                    physOut slotsOut rb hsp hsp512 hd2 rfl (by omega) (by omega) hpl hcode (ssSavedRegs_post_call rErr hs1 hcall_cs) rfl)
              · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz_err; exact herr_nz hcbnz_err
          · sep_rw [Entails.of_eq hlast_bs.symm]
            have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false := by clear *- hlast31; simp at hlast31 ⊢; bv_omega
            sym_bind_regs rS
            exact Reaches.mono_pre (by dsimp only [SsSavedArea]; simp only [List.length_cons]; sep_frame)
              (hslice_sub rS (ssSavedRegs_upd rS hs1) rfl (by dsimp only [rS]; simp only [List.length_cons])
                rfl (by dsimp only [rS]; rw [mov_w_trunc32, hx4_1]; exact hx4) rfl rfl (Or.inr hb7))
      · sep_rw [Entails.of_eq hcons_bs.symm]
        have htbnz63' : (b0.signExtend 64).getLsbD 63 = false := by rw [signExtend64_lsb63_eq]; simpa using htbnz63
        have hdv := decodeVarint_fast1 (rest := rest) htbnz63'
        obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
        simp only [List.length_cons, Nat.sub_self, Nat.zero_add] at hcur_adv
        sym_steps to 0x55c; sym_bind_regs r2; simp only [hdv]
        refine Reaches.mono_pre ?_
          (hafter_sublen r2 (b0.signExtend 64) rest hdv hr_le hr_drop (ssSavedRegs_upd r2 hs1)
            rfl rfl (by dsimp only [r2]; rw [hx4_1]; exact hx4) rfl)
        dsimp only [SsSavedArea]; simp only [List.length_cons]; sep_rw [hcur_adv]; sep_frame

end LibsignalBinary.Proofs.Protocol.SessionMerge4e
