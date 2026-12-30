/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5StatesFromPbDecomp
import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `States::from_pb` V5 Group 3 Arms (`Arm 4`, `Arm 6`)

Proves Arm 4 (`EkSentCt1Received`, entry `B8`) and Arm 6 (`HeaderReceived`, entry `B63`)
on `GeneratedLean.VDec.SpqrV5StatesFromPbDecomp` using ProofLib V5 (`StatesFromPbV2Defs`).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group3
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails MachineRegs SimdRegs
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp sepConj_mono_right
  ptsTo_append
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 (V4Fn Val)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyDecoder PolynomialDecoder ProtoAuthenticator Authenticator
  V1State States StatesResult spqrPolyApi spqrAuthApi
  decoderFromPbStateDecode pbToProtoPolyDecoder HEADER_SIZE ENCAPSULATION_KEY_SIZE
  CIPHERTEXT2_SIZE AUTHENTICATOR_MACSIZE
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn ProtoAuthenticatorOwn AuthenticatorOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn V1StatePBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn
  polyDecoderFromPb_isOk
)
open GeneratedLean.VDec.SpqrV5StatesFromPbDecomp (
  spqrStatesFromPb_l1 spqrStatesFromPb_ccTable spqrStatesFromPb_hints
  spqrStatesFromPb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedEkSentCt1ReceivedOwn EkSentCt1ReceivedResultOwn PolyDecoderFromPbOutOwn StatesOwn
  StatesResultOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedHeaderReceivedOwn statesFromPbSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (PolyDecCoreHeap)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  SpqrStatesFromPbDeps SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx
  statesFromPbAtom ct1SentFromPbAtom ekSentCt1RecvFromPbAtom
  OptAuthMaxOk V1StateAuthMaxOk req_le_max_of_phys_avail
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  add_ofNat_bound leBytes64_length ptsTo_leBytes64_pair pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  SpqrErrWitness optCallAuthPhys optCallAuthSlots optDecPhys optDecSlots optInlineAuthPhys
  optInlineAuthSlots pack_spqrErr_3u64 statesFromPbPhysNeed statesFromPbSlotsNeed
  statesFromPbStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_tail_200 pack_tail_1e8 sretBytes090_190 sretBytes090_190_len merge_sret_090_190
  sretBytes060_190 sretBytes060_190_len merge_sret_060_190 pack_polyDecoder_u64Done
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (
  ekSentCt1RecvFromPbPhysNeed ekSentCt1RecvFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  EkSentUcParts IteBuf IteNestedBuf OptAuthFlatSpec OptDecHeap SWP StatesV5Ctx
  StatesV5EpBlocks V2OkStageGaps V2OkStageOwn V2SretWritten VecProps
  addPState_eq_false_of_lt63 bfi_lsr8_reassemble_v2 bfi_zero_trunc8_v2
  ekSentCt1RecvFromPbV5Spec fmov_roundtrip_trunc64 iteBuf_close_ne iteBuf_open_ne
  iteBuf_to_uninit ite_emp_eq_zero ite_emp_ne_zero leBytes128_simdIns64_hi v5_leBytes32_len
  leBytes64_word64_exact markDeadFn merge_pts_off mkOk429Regs ofNat64_beq_zero_false
  ofNat64_beq_zero_true ofNat64_bne_zero_true pack_err_3u64_md_p pack_err_3u64_sd_p
  polyDecFromPbV5Spec ptsToUninit_eq_list raiseFn_markDead_getElem? readSlice_append_left
  readSlice_append_right reassemble_u64_1_4_2_1_v2 repack_optPolyDec_some
  spqrStatesFromPbDeadIds spqrStatesFromPb_v5_ctx_sound sretInitOwn subPState32_eq_false
  subPState64_ne_true_of_ne unpack_ekSentUcOwn_v2 unpack_optDecHeap_some unpack_optPolyDecPB
  unpack_polyDecFromPb_ok unpack_spqrErr_3u64_v2 v2_copy23_take23 v2_dec400_readSlice_done
  v2_dec400_readSlice_mid v2_dec400_readSlice_pts v2_flatten_byteVec24 v2_flatten_optAuth48
  v2_leBytes32_getD0_readSlice1 v2_pack_optDecHeap_some v2_polyDec_merge_400
  v2_split_400_to_s770 v2_stage_merge_s250_L v2_stage_merge_s360 v2_x28_take7_of_readSlice
  word64_readSlice_0_leBytes64 word64_readSlice_append_left word64_readSlice_append_right
  word64_readSlice_leBytes64_exact wpOps_call_ipm wp_drop_byteVecSlice_loop wp_entry_b0_to_b2
  wp_entry_b2_arm wp_err_441 wp_ok_429 ws_s360_hi_take15 zext64_zext32_8
)

/-! ## 0. Shared V5 Runner & Group 3 Helpers -/

private abbrev U0 (base : BitVec 64) (off n : Nat) : SepProp :=
  ptsToUninit (base + BitVec.ofNat 64 off) n

private abbrev W0 (base : BitVec 64) (off : Nat) (w : BitVec 64) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 w)

private abbrev Q0 (base : BitVec 64) (off : Nat) (q : BitVec 128) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 q)

private abbrev P0 (base : BitVec 64) (off : Nat) (bs : List (BitVec 8)) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full bs

private abbrev spqrV5Fn : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased (markDeadFn spqrStatesFromPb_l1 spqrStatesFromPbDeadIds) {}

private theorem spqr_v5_epBlocks : StatesV5EpBlocks spqrV5Fn :=
  { h0 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 0 (by decide) rfl rfl
    h1 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 1 (by decide) rfl rfl
    h2 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 2 (by decide) rfl rfl
    h301 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 301 (by decide) rfl rfl
    h429 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 429 (by decide) rfl rfl
    h430 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 430 (by decide) rfl rfl
    h441 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 441 (by decide) rfl rfl
    h442 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 442 (by decide) rfl rfl }

private theorem spqr_v5_noTls : ProofLib.Arm64.V4.fnUsesTlsBase spqrStatesFromPb_l1 = false := by
  decide

private theorem spqr_v5_run {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hBody : ∀ (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrV5Fn)
        (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128),
      c.pb = pb →
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
        sretInitOwn (F := F) c.sretPtr c.pb ∗ V1StatePBOwn m.Block c.pbPtr .full c.pb ∗
        m.Heap c.physAvail c.slotsAvail) ⊢
      SWP c 0 [.int .w64 c.sretPtr, .int .w64 c.pbPtr,
        .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6,
        .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4]) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  have hcode_ct1 : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Spqr.StatesFromPbBase.ct1SentFromPbAtom pl := by
    refine hctx.trans ?_; dsimp only [SpqrStatesFromPbCodeCtx]
    ipm enter as [hct1, _]; ipm goal exact hct1
  have hcode_ek : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl := by
    refine hctx.trans ?_; dsimp only [SpqrStatesFromPbCodeCtx]
    ipm enter as [_, [hek, _]]; ipm goal exact hek
  have hcode_main : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl := by
    refine hctx.trans ?_; dsimp only [SpqrStatesFromPbCodeCtx]
    ipm enter as [_, [_, [hmain, _]]]; ipm goal exact hmain
  exact spqrStatesFromPb_v5_ctx_sound deps hpl hcode_main hcode_ct1 hcode_ek
    spqrStatesFromPb_ccTable spqrStatesFromPb_hints spqrStatesFromPb_l1
    spqrStatesFromPb_atom_ok spqr_v5_noTls
    (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl spqr_v5_epBlocks
    pbPtr sretPtr pb physAvail slotsAvail hmax_or hBody

private theorem arm46_split_248 (a0 : BitVec 64) :
    ptsToUninit (a0 + 248#64) 1648 =
      (ptsToUninit (a0 + 248#64) 328 ∗ ptsToUninit (a0 + 576#64) 8 ∗ ptsToUninit (a0 + 584#64) 32 ∗
       ptsToUninit (a0 + 616#64) 16 ∗ ptsToUninit (a0 + 632#64) 16 ∗ ptsToUninit (a0 + 648#64) 16 ∗
       ptsToUninit (a0 + 664#64) 16 ∗ ptsToUninit (a0 + 680#64) 16 ∗ ptsToUninit (a0 + 696#64) 16 ∗
       ptsToUninit (a0 + 712#64) 16 ∗ ptsToUninit (a0 + 728#64) 16 ∗ ptsToUninit (a0 + 744#64) 16 ∗
       ptsToUninit (a0 + 760#64) 16 ∗ ptsToUninit (a0 + 776#64) 16 ∗ ptsToUninit (a0 + 792#64) 16 ∗
       ptsToUninit (a0 + 808#64) 16 ∗ ptsToUninit (a0 + 824#64) 16 ∗ ptsToUninit (a0 + 840#64) 8 ∗
       ptsToUninit (a0 + 848#64) 8 ∗ ptsToUninit (a0 + 856#64) 24 ∗ ptsToUninit (a0 + 880#64) 8 ∗
       ptsToUninit (a0 + 888#64) 16 ∗ ptsToUninit (a0 + 904#64) 992) := by
  have h := ptsToUninit_eq_list a0 248
    [328, 8, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 24, 8, 16, 992]
    (by decide)
  v2_unfold_list h; exact h

private theorem arm46_merge_4u64 (base : BitVec 64) (dPtr dLen d8 d16 : BitVec 64)
    (src32 : List (BitVec 8))
    (hsrc32 : leBytes64 dPtr ++ leBytes64 dLen ++ leBytes64 d8 ++ leBytes64 d16 = src32) :
    (((ptsTo base .full (leBytes64 dPtr) ∗ ptsTo (base + 8#64) .full (leBytes64 dLen)) ∗
      ptsTo (base + 16#64) .full (leBytes64 d8)) ∗ ptsTo (base + 24#64) .full (leBytes64 d16)) ⊢
      ptsTo base .full src32 := by
  have hm : (ptsTo base .full (leBytes64 dPtr) ∗
      (ptsTo (base + 8#64) .full (leBytes64 dLen) ∗
       (ptsTo (base + 16#64) .full (leBytes64 d8) ∗
        ptsTo (base + 24#64) .full (leBytes64 d16)))) = ptsTo base .full src32 := by
    rw [merge_pts_off (base := base) (o1 := 16) (o2 := 24) (n1 := 8) (n2 := 8) _ _
          (leBytes64_length _) (leBytes64_length _),
        merge_pts_off (base := base) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 16) _ _
          (leBytes64_length _) (by simp)]
    have h0 := ptsTo_append (dq := .full) (addr := base) (bs1 := leBytes64 dPtr)
      (bs2 := leBytes64 dLen ++ (leBytes64 d8 ++ leBytes64 d16)) (by simp)
    rw [leBytes64_length] at h0; rw [← h0]; simp only [← List.append_assoc, hsrc32]
  ipm enter as [[[a, b], c], d]; rw [← hm]; ipm frame!

private theorem arm46_src32_eq (dSrc32 : List (BitVec 8)) (hd32 : dSrc32.length = 32) :
    leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0) ++
    leBytes64 (word64OfBytesLE (readSlice dSrc32 8 8) 0) ++
    leBytes64 (word64OfBytesLE (readSlice dSrc32 16 8) 0) ++
    leBytes64 (word64OfBytesLE (readSlice dSrc32 24 8) 0) = dSrc32 := by
  rw [leBytes64_word64_readSlice8 dSrc32 0 (by omega),
    leBytes64_word64_readSlice8 dSrc32 8 (by omega),
    leBytes64_word64_readSlice8 dSrc32 16 (by omega),
    leBytes64_word64_readSlice8 dSrc32 24 (by omega),
    readSlice_adj_append dSrc32 0 8 8 (by omega),
    readSlice_adj_append dSrc32 0 16 8 (by omega),
    readSlice_adj_append dSrc32 0 24 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hd32)]

private theorem arm46_repack_vec24 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst : BitVec 64) (bs u24 : List (BitVec 8))
    (c : Nat) (b : BitVec 64) (h24 : dst.toNat + 24 ≤ 2 ^ 64) (vp : VecProps b bs c)
    (hu : u24 = leBytes64 (BitVec.ofNat 64 c) ++ leBytes64 b ++
      leBytes64 (BitVec.ofNat 64 bs.length)) :
    (ptsTo dst .full u24 ∗ IteBuf m b bs c) ⊢ SpqrByteVecOwn m.Block dst .full bs := by
  rw [hu]
  have hsp : ptsTo dst .full (leBytes64 (BitVec.ofNat 64 c) ++ leBytes64 b ++
      leBytes64 (BitVec.ofNat 64 bs.length)) =
      (ptsToU64 dst .full (BitVec.ofNat 64 c) ∗ ptsToU64 (dst + 8#64) .full b ∗
       ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 bs.length)) := by
    rw [ptsTo_append (by simp), ptsTo_append (by simp), List.length_append,
      leBytes64_length, leBytes64_length, sepConj_assoc]; rfl
  rw [hsp]; ipm enter as [[h1, [h2, h3]], hb]
  ipm goal apply by (pack_byteVec_hdr m dst bs c b h24 vp.hle vp.hc63 vp.hne vp.hbnd); ipm frame!

private theorem arm46_repack_optAuth48 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst : BitVec 64) (oa : Option ProtoAuthenticator)
    (a48 : List (BitVec 8)) (H : SepProp) (h48 : a48.length = 48) (hbnd : dst.toNat + 48 ≤ 2 ^ 64)
    (hspec : OptAuthFlatSpec m oa a48 H) :
    (ptsTo dst .full a48 ∗ H) ⊢ OptProtoAuthenticatorOwn m.Block dst .full oa := by
  cases oa with
  | none =>
    rcases hspec with ⟨hw0, rfl⟩
    have hsp : a48 = leBytes64 vecNoneNicheWord ++ a48.drop 8 := by
      rw [← hw0, leBytes64_word64_readSlice8 a48 0 (by omega)]
      exact (List.take_append_drop 8 a48).symm
    dsimp only [OptProtoAuthenticatorOwn, ptsToU64]
    conv_lhs => rw [hsp, ptsTo_append (by simp [h48]), leBytes64_length]
    ipm enter as [[h0, ht], _]; ipm goal exists (a48.drop 8)
    ipm goal split left []; · ipm goal pure; exact ⟨hbnd, by simp [h48]⟩
    ipm frame!
  | some a =>
    rcases hspec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hrc, hrb, hrl, hmc, hmb, hml, rfl⟩
    have hsplit_w (o : Nat) (ho : o + 8 ≤ 48) :
        readSlice a48 o 8 = leBytes64 (word64OfBytesLE (readSlice a48 o 8) 0) :=
      (leBytes64_word64_readSlice8 a48 o (by omega)).symm
    have hsp48 : a48 =
        (leBytes64 (BitVec.ofNat 64 cRk) ++ leBytes64 bRk ++
          leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ++
        (leBytes64 (BitVec.ofNat 64 cMk) ++ leBytes64 bMk ++
          leBytes64 (BitVec.ofNat 64 a.macKey.length)) := by
      rw [← hrc, ← hrb, ← hrl, ← hmc, ← hmb, ← hml,
        ← hsplit_w 0 (by decide), ← hsplit_w 8 (by decide), ← hsplit_w 16 (by decide),
        ← hsplit_w 24 (by decide), ← hsplit_w 32 (by decide), ← hsplit_w 40 (by decide)]
      simp only [← List.append_assoc]
      rw [readSlice_adj_append a48 0 8 8 (by omega), readSlice_adj_append a48 0 16 8 (by omega),
        readSlice_adj_append a48 0 24 8 (by omega), readSlice_adj_append a48 0 32 8 (by omega),
        readSlice_adj_append a48 0 40 8 (by omega)]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h48)]
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    conv_lhs =>
      rw [hsp48, ptsTo_append (by simp),
        show (leBytes64 (BitVec.ofNat 64 cRk) ++ leBytes64 bRk ++
          leBytes64 (BitVec.ofNat 64 a.rootKey.length)).length = 24 by simp]
    ipm enter as [[hrkP, hmkP], [hrkB, hmkB]]
    ipm have hRkO consuming [hrkP, hrkB] by
      (arm46_repack_vec24 m dst a.rootKey _ cRk bRk (by omega) vrk rfl)
    ipm have hMkO consuming [hmkP, hmkB] by
      (arm46_repack_vec24 m (dst + 24#64) a.macKey _ cMk bMk (add_ofNat_bound hbnd (by decide)) vmk rfl)
    ipm goal split left []; · ipm goal pure; exact hbnd
    ipm frame!

private theorem arm4_merge_uc104 (base : BitVec 64) (uc104 : List (BitVec 8))
    (h104 : uc104.length = 104) :
    ((((((((ptsTo base .full (leBytes64 (word64OfBytesLE (readSlice uc104 0 8) 0)) ∗
      ptsTo (base + 8#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 8 8) 0))) ∗
      ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 16 16) 0))) ∗
      ptsTo (base + 32#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 32 8) 0))) ∗
      ptsTo (base + 40#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 40 16) 0))) ∗
      ptsTo (base + 56#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 56 8) 0))) ∗
      ptsTo (base + 64#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 64 16) 0))) ∗
      ptsTo (base + 80#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 80 8) 0))) ∗
      ptsTo (base + 88#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 88 16) 0))) ⊢
      ptsTo base .full uc104 := by
  rw [leBytes64_word64_readSlice8 uc104 0 (by omega), leBytes64_word64_readSlice8 uc104 8 (by omega),
    leBytes128_word128_readSlice16 uc104 16 (by omega), leBytes64_word64_readSlice8 uc104 32 (by omega),
    leBytes128_word128_readSlice16 uc104 40 (by omega), leBytes64_word64_readSlice8 uc104 56 (by omega),
    leBytes128_word128_readSlice16 uc104 64 (by omega), leBytes64_word64_readSlice8 uc104 80 (by omega),
    leBytes128_word128_readSlice16 uc104 88 (by omega)]
  have ms (o n1 n2 : Nat) (hb : o + n1 + n2 ≤ 104 := by decide) :
      (ptsTo (base + BitVec.ofNat 64 o) .full (readSlice uc104 o n1) ∗
       ptsTo (base + BitVec.ofNat 64 (o + n1)) .full (readSlice uc104 (o + n1) n2)) =
      ptsTo (base + BitVec.ofNat 64 o) .full (readSlice uc104 o (n1 + n2)) := by
    rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) rfl (by omega),
      readSlice_adj_append uc104 o n1 n2 (by omega)]
  simp only [sepConj_assoc]
  rw [show ptsTo base .full (readSlice uc104 0 8) = ptsTo (base + 0#64) .full (readSlice uc104 0 8) by simp,
    ms 80 8 16, ms 64 16 24, ms 56 8 40, ms 40 16 48, ms 32 8 64, ms 16 16 72, ms 8 8 88, ms 0 8 96,
    BitVec.add_zero, show readSlice uc104 0 104 = uc104 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h104)]]
  exact Entails.rfl

private theorem arm46_stage_dec400 (a0 : BitVec 64) (bs400 u250 u360lo u360m u360hi : List (BitVec 8))
    (off250 : Nat) (hbs : bs400.length = 400) (hu250 : u250.length = 32)
    (hlo : u360lo.length = 24) (hm : u360m.length = 8) (hhi : u360hi.length = 16)
    (hlo_eq : off250 = 56 ∨ off250 = 80) :
    (ptsTo (a0 + 584#64) .full u250 ∗
      ptsTo (a0 + 616#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 off250 16) 0)) ∗
      ptsTo (a0 + 632#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 16) 16) 0)) ∗
      ptsTo (a0 + 648#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 32) 16) 0)) ∗
      ptsTo (a0 + 664#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 48) 16) 0)) ∗
      ptsTo (a0 + 680#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 64) 16) 0)) ∗
      ptsTo (a0 + 696#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 80) 16) 0)) ∗
      ptsTo (a0 + 712#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 96) 16) 0)) ∗
      ptsTo (a0 + 728#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 112) 16) 0)) ∗
      ptsTo (a0 + 744#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 128) 16) 0)) ∗
      ptsTo (a0 + 760#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 144) 16) 0)) ∗
      ptsTo (a0 + 776#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 160) 16) 0)) ∗
      ptsTo (a0 + 792#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 176) 16) 0)) ∗
      ptsTo (a0 + 808#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 192) 16) 0)) ∗
      ptsTo (a0 + 824#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 208) 16) 0)) ∗
      ptsTo (a0 + 840#64) .full (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 + 224) 8) 0)) ∗
      ptsTo (a0 + 856#64) .full (writeSlice (writeSlice u360lo 0
        (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 - 23) 16) 0))) 15
        (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 8) 8) 0))) ∗
      ptsTo (a0 + 880#64) .full u360m ∗
      ptsTo (a0 + 888#64) .full (writeSlice (writeSlice u360hi 0
        (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 47) 8) 0))) 7
        (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 40) 8) 0)))) ⊢
      ∃ₛ s250 s360 : List (BitVec 8),
        ⌜s250.length = 264 ∧ s250.drop 32 = readSlice bs400 off250 232 ∧
          s360.length = 48 ∧ s360.take 23 = readSlice bs400 (off250 - 23) 23 ∧
          readSlice s360 32 15 = readSlice bs400 (off250 - 47) 15⌝ ∗
        ptsTo (a0 + 584#64) .full s250 ∗ ptsTo (a0 + 856#64) .full s360 := by
  have hbnd : off250 + 232 ≤ bs400.length ∧ 47 ≤ off250 := by rcases hlo_eq with rfl | rfl <;> omega
  have hloP := v2_copy23_take23 u360lo bs400 (off250 - 23) hlo (by omega)
  have h15_eq : off250 - 23 + 15 = off250 - 8 := by omega
  have h7_eq : off250 - 47 + 7 = off250 - 40 := by omega
  rw [h15_eq] at hloP
  have hhiP : (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 47) 8) 0)))
      7 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 40) 8) 0))).length = 16 ∧
      (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 47) 8) 0)))
      7 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 40) 8) 0))).take 15 =
        readSlice bs400 (off250 - 47) 15 := by
    rw [leBytes64_word64_readSlice8 bs400 (off250 - 47) (by omega),
      leBytes64_word64_readSlice8 bs400 (off250 - 40) (by omega), ← h7_eq]
    exact ws_s360_hi_take15 u360hi bs400 (off250 - 47) hhi (by omega)
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 - 23) 16) 0)))
    15 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 8) 8) 0))
  set b888 := writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 47) 8) 0)))
    7 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 40) 8) 0))
  ipm enter as [h584, [h616, [h632, [h648, [h664, [h680, [h696, [h712, [h728, [h744, [h760, [h776, [h792, [h808,
    [h824, [h840, [h856, [h880, h888]]]]]]]]]]]]]]]]]]
  have hs250_m := v2_stage_merge_s250_L a0 u250 bs400 off250 hu250 hbnd.1
  simp only [sepConj_assoc] at hs250_m
  ipm have hs250P consuming [h584, h616, h632, h648, h664, h680, h696, h712, h728, h744, h760, h776, h792, h808, h824, h840] by hs250_m
  ipm have hs360P consuming [h856, h880, h888] by
    (v2_stage_merge_s360 a0 b856 u360m b888 hloP.1 hm hhiP.1)
  ipm goal exists (u250 ++ readSlice bs400 off250 232); ipm goal exists (b856 ++ u360m ++ b888)
  ipm goal split left []
  · ipm goal pure
    refine ⟨by simp [hu250, readSlice_length hbnd.1],
      by rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append],
      by simp [hloP.1, hm, hhiP.1],
      by rw [List.append_assoc, List.take_append_of_le_length (by omega)]; exact hloP.2, ?_⟩
    unfold readSlice
    rw [List.drop_append_of_le_length (by simp [hloP.1, hm]),
      List.drop_of_length_le (by simp [hloP.1, hm]), List.nil_append]
    exact hhiP.2
  · ipm frame!

private theorem v5_bupd_sret_err {F : ShaCompress} (sretPtr : BitVec 64) (pb : V1State) (err : Error)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err)) :
    sretInitOwn (F := F) sretPtr pb ⊢
      ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
        ptsToUninit (sretPtr + 24#64) 8 ∗
        ∃ₛ tail : List (BitVec 8), ⌜tail.length = 0x380⌝ ∗ ptsTo (sretPtr + 0x20#64) .full tail := by
  dsimp only [sretInitOwn]; rw [herr]
  ipm enter as [h32, hrest]
  v5_split_u h32, sretPtr, [8, 8, 8, 8] => [h0, [h8, [h16, h24]]]
  ipm frame!

private theorem v5_sret_ok_eq {F : ShaCompress} (sretPtr : BitVec 64) (pb : V1State) (st : States spqrPolyApi (spqrAuthApi F))
    (hok : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st) :
    sretInitOwn (F := F) sretPtr pb = ptsToUninit sretPtr 0x3a0 := by
  dsimp only [sretInitOwn]; rw [hok]

private theorem v5_trunc8_zext64 (b : BitVec 8) : (BitVec.zeroExtend 64 b).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]

local instance instElimUninitSWP429 {F onExit pl ctx} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {fn : V4Fn}
    (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn) (args : List Val) :
    AtomSep.IPM.ElimUninit (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased
      (StatesFromPbV2Defs.statesFromPbV5EnvCtx c.deps) { tlsBase := 0#64 } fn c.allocaBase
      (StatesFromPbV2Defs.statesFromPbV5Post c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
      (StatesFromPbV2Defs.statesFromPbV5TailPost c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
      (fun out _ => onExit out) 429 args) where
  elim_uninit := by
    intro addr len P h
    refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
    dsimp only [ProofLib.V4.wpBlockStep]; rw [c.hEp.h429, ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
    change (ptsToUninit addr len ∗ P) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
    dsimp only [StatesFromPbV2Defs.ok429Blk]
    refine AtomSep.IPM.ElimUninit.elim_uninit addr len P fun bs hbs => ?_
    have h1 := (h bs hbs).trans (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
    dsimp only [ProofLib.V4.wpBlockStep] at h1; rw [c.hEp.h429, ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased] at h1
    change _ ⊢ (emp ∗ _) at h1; rw [AtomSep.emp_sepConj] at h1
    exact h1

local instance instElimBupdArm64BaseWpOpsStoreDivW
    (ext : ProofLib.Arm64.V4.Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect ProofLib.Arm64.V4.arm64V4Arch.DivW) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k) :=
  StatesFromPbV2Defs.instElimBupdArm64BaseWpOpsStore ext cfg ab onExit w addrVar valVar rest env k

local macro "v5_call_ekSentCt1Recv " m:term "," outPtr:term "," pbPtr:term "," u:term ","
    pa:term "," sa:term "," pn:term "," sn:term "," hauthMax:term ","
    hout:ident "," hpb:ident "," hheap:ident "," hpre:term ","
    pa1:ident "," sa1:ident "," hpa1:ident "," hres:ident "," hpbU:ident : tactic =>
  `(tactic| (
    ipm goal apply by (wpOps_call_ipm (sym := 7) (cc := 6)
      (spec := ekSentCt1RecvFromPbV5Spec $m $outPtr $pbPtr $u $pa $sa $pn $sn)
      ⟨$outPtr, $pbPtr, $u, $pa, $sa, $hauthMax, rfl⟩)
    ipm goal split left [$hout:ident, $hpb:ident, $hheap:ident]
    · dsimp only [ekSentCt1RecvFromPbV5Spec, StatesFromPbV2Defs.v5A64,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal split left []
      · ipm goal pure; exact $hpre
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [ekSentCt1RecvFromPbV5Spec]
    ipm have [pure _hrets, ⟨pure $pa1:ident, pure $sa1:ident, pure $hpa1:ident, $hres:ident, $hpbU:ident, $hheap:ident⟩] from hyp _hPost
    subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]))

local macro "v5_call_polyDec " m:term "," outPtr:term "," pbPtr:term "," dpb:term "," decRes:term ","
    pa:term "," sa:term "," pn:term "," sn:term ","
    hout:ident "," hpb:ident "," hheap:ident "," hpre:term ","
    pa1:ident "," sa1:ident "," hpa1:ident "," hres:ident "," hpbU:ident : tactic =>
  `(tactic| (
    ipm goal apply by (wpOps_call_ipm (sym := 10) (cc := 7)
      (spec := polyDecFromPbV5Spec $m $outPtr $pbPtr $dpb $decRes $pa $sa $pn $sn)
      ⟨$outPtr, $pbPtr, $dpb, $decRes, $pa, $sa, rfl⟩)
    ipm goal split left [$hout:ident, $hpb:ident, $hheap:ident]
    · dsimp only [polyDecFromPbV5Spec, StatesFromPbV2Defs.v5A64,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal split left []
      · ipm goal pure; exact $hpre
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [polyDecFromPbV5Spec]
    ipm have ⟨pure _v0, pure _v1, pure _v2, pure _v3, pure _v4, pure _hrets,
      pure $pa1:ident, pure $sa1:ident, pure $hpa1:ident, $hres:ident, $hpbU:ident, $hheap:ident⟩ from hyp _hPost
    subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]))

private theorem v5_bupd_solo {Δp Δs : AtomSep.IPM.Env SepProp} {P : SepProp}
    (h : Δs.interp = P) : AtomSep.IPM.EnvsEntails Δp Δs (|==> P) :=
  (AtomSep.sepConj_elim_right _ _).trans (h ▸ AtomSep.bupd_intro P)

/-! ## 1. Arm 4: `EkSentCt1Received` (`B8`, 45 blocks) -/

section Arm4

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrV5Fn)

private abbrev Arm4UcSpec (a0 : BitVec 64) (m : MallocngIface onExit pl)
    (v : V1State.Chunked.EkSentCt1Received) (uc104 : List (BitVec 8)) (ucHeap : SepProp) : Prop :=
  match v.uc with
  | none => word64OfBytesLE (readSlice uc104 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
  | some u => ∃ (cDk cCt1 : Nat) (bDk bCt1 : BitVec 64),
      VecProps bDk u.dk cDk ∧ VecProps bCt1 u.ct1 cCt1 ∧
      word64OfBytesLE (readSlice uc104 0 8) 0 = BitVec.ofNat 64 cDk ∧
      word64OfBytesLE (readSlice uc104 8 8) 0 = bDk ∧
      word64OfBytesLE (readSlice uc104 24 8) 0 = BitVec.ofNat 64 cCt1 ∧
      word64OfBytesLE (readSlice uc104 32 8) 0 = bCt1 ∧
      ((ptsTo (a0 + 1400#64) .full uc104 ∗ ucHeap) ⊢
        UnchunkedEkSentCt1ReceivedPBOwn m.Block (a0 + 1400#64) .full u) ∧
      (match u.auth with
       | none => word64OfBytesLE (readSlice uc104 48 8) 0 = vecNoneNicheWord ∧
           ucHeap = (IteBuf m bDk u.dk cDk ∗ IteBuf m bCt1 u.ct1 cCt1)
       | some a => ∃ (cRk cMk : Nat) (bRk bMk : BitVec 64),
           VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
           word64OfBytesLE (readSlice uc104 48 8) 0 = BitVec.ofNat 64 cRk ∧
           word64OfBytesLE (readSlice uc104 56 8) 0 = bRk ∧
           word64OfBytesLE (readSlice uc104 72 8) 0 = BitVec.ofNat 64 cMk ∧
           word64OfBytesLE (readSlice uc104 80 8) 0 = bMk ∧
           ucHeap = ((IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk) ∗
             IteBuf m bDk u.dk cDk ∗ IteBuf m bCt1 u.ct1 cCt1))

private theorem arm4_flatten_uc (v : V1State.Chunked.EkSentCt1Received) :
    OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ uc104 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜uc104.length = 104 ∧ Arm4UcSpec c.a0 m v uc104 ucHeap⌝ ∗
        ptsTo (c.pbPtr + 8#64) .full uc104 ∗ ucHeap := by
  cases huc : v.uc with
  | none =>
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
    ipm enter as ⟨pure t96, pure ht, hn, htP⟩
    ipm goal exists (leBytes64 vecNoneNicheWord ++ t96); ipm goal exists emp
    ipm goal split left []
    · ipm goal pure; dsimp only [Arm4UcSpec]; simp only [huc]
      exact ⟨by simp [ht.2], word64_readSlice_0_leBytes64 _ _, trivial⟩
    · have hm := merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 96)
        (leBytes64 vecNoneNicheWord) t96 (leBytes64_length _) ht.2
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hm ⊢
      ipm have hall consuming [hn, htP] by (Entails.of_eq hm); ipm frame!
  | some u =>
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]
    ipm enter as [pure _huB, [hdk, [hct, [hauth, hepoch]]]]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at *
    ipm have ⟨pure dk24, pure cDk, pure bDk, pure hdkP, hdkP, hdkB⟩ consuming [hdk] by
      (v2_flatten_byteVec24 m (c.pbPtr + 8#64) u.dk)
    ipm have ⟨pure ct24, pure cCt, pure bCt, pure hctP, hctP, hctB⟩ consuming [hct] by
      (v2_flatten_byteVec24 m (c.pbPtr + 32#64) u.ct1)
    ipm have ⟨pure a48, pure aH, pure haP, haP, haB⟩ consuming [hauth] by
      (v2_flatten_optAuth48 m (c.pbPtr + 56#64) u.auth)
    rcases hdkP with ⟨hdk24, vdk, hdkEq, hdk0, hdk8, _⟩
    rcases hctP with ⟨hct24, vct, hctEq, hct0, hct8, _⟩
    rcases haP with ⟨ha48, haSpec⟩
    set uc104 := dk24 ++ ct24 ++ a48 ++ leBytes64 u.epoch
    have h104 : uc104.length = 104 := by simp [uc104, hdk24, hct24, ha48]
    have hmerg : (ptsTo (c.pbPtr + 8#64) .full dk24 ∗ ptsTo (c.pbPtr + 32#64) .full ct24 ∗
        ptsTo (c.pbPtr + 56#64) .full a48 ∗ ptsTo (c.pbPtr + 104#64) .full (leBytes64 u.epoch)) =
        ptsTo (c.pbPtr + 8#64) .full uc104 := by
      rw [merge_pts_off (base := c.pbPtr) (o1 := 56) (o2 := 104) (n1 := 48) (n2 := 8)
            a48 _ ha48 (leBytes64_length _),
          merge_pts_off (base := c.pbPtr) (o1 := 32) (o2 := 56) (n1 := 24) (n2 := 56)
            ct24 _ hct24 (by simp [ha48]),
          merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 80)
            dk24 _ hdk24 (by simp [hct24, ha48])]
      simp only [uc104, List.append_assoc]
    have hrepack : (ptsTo (c.a0 + 1400#64) .full uc104 ∗
        (aH ∗ IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt)) ⊢
        UnchunkedEkSentCt1ReceivedPBOwn m.Block (c.a0 + 1400#64) .full u := by
      have hsp : ptsTo (c.a0 + 1400#64) .full uc104 =
          (ptsTo (c.a0 + 1400#64) .full dk24 ∗ ptsTo (c.a0 + 1424#64) .full ct24 ∗
           ptsTo (c.a0 + 1448#64) .full a48 ∗ ptsToU64 (c.a0 + 1496#64) .full u.epoch) := by
        dsimp only [uc104]
        rw [ptsTo_append (by simp [hdk24, hct24, ha48]),
          ptsTo_append (by simp [hdk24, hct24, ha48]), ptsTo_append (by simp [hdk24, hct24])]
        simp only [List.length_append, hdk24, hct24, ha48, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.reduceAdd, ptsToU64, sepConj_assoc]
      rw [hsp]; dsimp only [UnchunkedEkSentCt1ReceivedPBOwn]
      ipm enter as [[hd, [hc, [ha, he]]], [haB, [hdkB, hctB]]]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      ipm have hDkO consuming [hd, hdkB] by
        (arm46_repack_vec24 m (c.a0 + 1400#64) u.dk dk24 cDk bDk (add_ofNat_bound c.hab (by decide)) vdk hdkEq)
      ipm have hCtO consuming [hc, hctB] by
        (arm46_repack_vec24 m (c.a0 + 1424#64) u.ct1 ct24 cCt bCt (add_ofNat_bound c.hab (by decide)) vct hctEq)
      ipm have hAO consuming [ha, haB] by
        (arm46_repack_optAuth48 m (c.a0 + 1448#64) u.auth a48 aH ha48 (add_ofNat_bound c.hab (by decide)) haSpec)
      ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hab (by decide)
      ipm frame!
    have hdk_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice uc104 o 8 = readSlice dk24 o 8 := by
      dsimp only [uc104]; simp only [List.append_assoc]; rw [readSlice_append_left (by omega)]
    have hct_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice uc104 (24 + o) 8 = readSlice ct24 o 8 := by
      dsimp only [uc104]
      rw [List.append_assoc, List.append_assoc, readSlice_append_right (by omega), hdk24,
        show 24 + o - 24 = o by omega, readSlice_append_left (by omega)]
    have ha_r (o : Nat) (ho : o + 8 ≤ 48) : readSlice uc104 (48 + o) 8 = readSlice a48 o 8 := by
      dsimp only [uc104]
      rw [readSlice_append_left (by simp [hdk24, hct24, ha48]; omega),
        readSlice_append_right (by simp [hdk24, hct24]),
        show (dk24 ++ ct24).length = 48 by simp [hdk24, hct24], show 48 + o - 48 = o by omega]
    ipm have hall consuming [hdkP, hctP, haP, hepoch] by (Entails.of_eq hmerg)
    cases hau : u.auth with
    | none =>
      simp only [OptAuthFlatSpec, hau] at haSpec; rcases haSpec with ⟨hw48, rfl⟩
      ipm goal exists uc104; ipm goal exists (IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt)
      ipm goal split left []
      · ipm goal pure; dsimp only [Arm4UcSpec]; simp only [huc, hau]
        refine ⟨h104, cDk, cCt, bDk, bCt, vdk, vct,
          by rw [hdk_r 0 (by decide)]; exact hdk0, by rw [hdk_r 8 (by decide)]; exact hdk8,
          by rw [hct_r 0 (by decide)]; exact hct0, by rw [hct_r 8 (by decide)]; exact hct8,
          ?_, by rw [ha_r 0 (by decide)]; exact hw48, rfl⟩
        ipm enter as [hp, hb]; ipm goal apply by hrepack; ipm frame!
      · ipm frame!
    | some a =>
      simp only [OptAuthFlatSpec, hau] at haSpec
      rcases haSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hrc, hrb, _, hmc, hmb, _, rfl⟩
      ipm goal exists uc104
      ipm goal exists ((IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk) ∗
        IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt)
      ipm goal split left []
      · ipm goal pure; dsimp only [Arm4UcSpec]; simp only [huc, hau]
        exact ⟨h104, cDk, cCt, bDk, bCt, vdk, vct,
          by rw [hdk_r 0 (by decide)]; exact hdk0, by rw [hdk_r 8 (by decide)]; exact hdk8,
          by rw [hct_r 0 (by decide)]; exact hct0, by rw [hct_r 8 (by decide)]; exact hct8,
          hrepack, cRk, cMk, bRk, bMk, vrk, vmk,
          by rw [ha_r 0 (by decide)]; exact hrc, by rw [ha_r 8 (by decide)]; exact hrb,
          by rw [ha_r 24 (by decide)]; exact hmc, by rw [ha_r 32 (by decide)]; exact hmb, rfl⟩
      · ipm frame!

private theorem v5_add1_ne_zero {n : Nat} (hn : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n + 1#64) == 0#64) = false := by
  simp only [beq_eq_false_iff_ne]; bv_omega

private abbrev Arm4ErrPack (sretPtr x22 x24 x26 : BitVec 64) (err : Error) (R_wit : SepProp) :
    Prop :=
  (ptsTo (sretPtr + 8#64) .full (leBytes64 x26) ∗
    ptsTo (sretPtr + 16#64) .full (leBytes64 x22) ∗
    ptsTo (sretPtr + 24#64) .full (leBytes64 x24) ∗ R_wit) ⊢
    SpqrErrorOwn (sretPtr + 8#64) .full err

private theorem arm4_err_181 (x22 x24 x26 : BitVec 64) (err : Error) (R_wit : SepProp)
    (pa sa : Nat) (he : c.errOk err pa sa) (hpackErr : Arm4ErrPack c.sretPtr x22 x24 x26 err R_wit) :
    (|==> (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ R_wit)) ⊢
      SWP c 181 [.int .w64 c.sretPtr, .int .w64 x22, .int .w64 x24, .int .w64 x26] := by
  ipm enter as h
  v5_enter
  ipm update h from hyp h
  ipm have [[pers hctx, [h8, [hsretU, [hpb, hheap]]]], [ha0, [ha1, hwit]]] from hyp h
  ipm have [hs0, [hs8, [hs16, [hs24, ⟨pure tail, pure htail, hsTail⟩]]]] consuming [hsretU] by
    (v5_bupd_sret_err c.sretPtr c.pb err he.1)
  v5_auto_steps; v5_jump_fast
  v5_step_jmp
  ipm have herrO consuming [hs8, hs16, hs24, hwit] by hpackErr
  ipm goal apply by (wp_err_441 c err tail pa sa he.1 htail he.2.1 he.2.2)
  ipm frame!

private theorem arm4_err_181_sd (x22 x24 x26 : BitVec 64) (pa sa : Nat)
    (he : c.errOk .stateDecode pa sa) (hx26 : x26.truncate 8 = 0#8) :
    (|==> (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8)) ⊢
      SWP c 181 [.int .w64 c.sretPtr, .int .w64 x22, .int .w64 x24, .int .w64 x26] := by
  ipm enter as h
  ipm goal apply by (arm4_err_181 c x22 x24 x26 .stateDecode emp pa sa he
    (by ipm enter as [a, [b, [d, _]]]; ipm goal apply by (pack_err_3u64_sd_p c.sretPtr x26 x22 x24 c.hsret hx26); ipm frame!))
  ipm update h from hyp h
  ipm update intro
  ipm have [hbase, [ha0, ha1]] from hyp h
  ipm frame!

private theorem arm4_err_310 (capCt1 : Nat) (bufCt1 x22 x24 : BitVec 64) (pa sa : Nat)
    (he : c.errOk .stateDecode pa sa) (hct63 : capCt1 < 2 ^ 63) (hctNe : bufCt1 ≠ 0#64) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      (|==> (ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8)) ∗
      (if capCt1 = 0 then emp else ptsToUninit bufCt1 capCt1 ∗ m.Block bufCt1 capCt1)) ⊢
      SWP c 310 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 capCt1),
        .int .w64 bufCt1, .int .w64 x22, .int .w64 x24] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpb, [hheap, [hdead, hct]]]]]]
  v5_auto_ops
  by_cases hc : capCt1 = 0
  · ipm have pure _hTriv consuming [hct] by
      ((ite_emp_eq_zero hc).trans (Entails.of_eq (AtomSep.pure_true).symm))
    v5_br_true (ofNat64_beq_zero_true hc)
    v5_step_jmp
    ipm goal apply by (arm4_err_181_sd c x22 x24 0#64 pa sa he rfl)
    ipm update [ha0, ha1] from hyp hdead
    ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
  · ipm have [hu, hblk] consuming [hct] by (ite_emp_ne_zero hc)
    v5_br_false (ofNat64_beq_zero_false hct63 hc)
    v5_auto_ops
    v5_call_dealloc m, bufCt1, capCt1, pa, sa, hu, hblk, hheap, hctNe
    v5_auto_steps; v5_jump_fast
    ipm goal apply by (arm4_err_181_sd c x22 x24 0#64 pa sa he rfl)
    ipm update [ha0, ha1] from hyp hdead
    ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!

private theorem arm4_err_304 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (x22 : BitVec 64) (pa sa : Nat) (he : c.errOk .stateDecode pa sa) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      (|==> (ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8)) ∗ up.liveHeaps) ⊢
      SWP c 304 [.int .w64 up.bufMk, .int .w64 up.bufDk, .int .w64 (BitVec.ofNat 64 up.capDk),
        .int .w64 (BitVec.ofNat 64 up.capRk), .int .w64 c.sretPtr,
        .int .w64 (BitVec.ofNat 64 up.capCt1), .int .w64 up.bufCt1, .int .w64 x22,
        .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 up.bufRk] := by
  dsimp only [EkSentUcParts.liveHeaps]
  ipm enter as [pers hctx, [h8, [hsretU, [hpb, [hheap, [hdead, [hrk, [hmk, [hdk, hct]]]]]]]]]
  have vrk : VecProps up.bufRk uc.auth.rootKey up.capRk := ⟨up.rk_le, up.rk63, up.rk_ne, up.rk_bnd⟩
  have vmk : VecProps up.bufMk uc.auth.macKey up.capMk := ⟨up.mk_le, up.mk63, up.mk_ne, up.mk_bnd⟩
  have vdk : VecProps up.bufDk uc.dk up.capDk := ⟨up.dk_le, up.dk63, up.dk_ne, up.dk_bnd⟩
  have vct : VecProps up.bufCt1 uc.ct1 up.capCt1 := ⟨up.ct_le, up.ct63, up.ct_ne, up.ct_bnd⟩
  have h308 : ∀ (x22' x24' : BitVec 64),
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
        (|==> (ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8)) ∗
        IteBuf m up.bufDk uc.dk up.capDk ∗ IteBuf m up.bufCt1 uc.ct1 up.capCt1) ⊢
      SWP c 308 [.int .w64 up.bufDk, .int .w64 (BitVec.ofNat 64 up.capDk), .int .w64 c.sretPtr,
        .int .w64 (BitVec.ofNat 64 up.capCt1), .int .w64 up.bufCt1, .int .w64 x22', .int .w64 x24'] := by
    intro x22' x24'
    ipm enter as [pers hctx, [h8, [hsretU, [hpb, [hheap, [hdead, [hdk, hct]]]]]]]
    v5_auto_ops
    v5_opt_dealloc_ite m, up.bufDk, uc.dk, up.capDk, vdk, pa, sa, hdk, hheap => (
      v5_auto_ops
      by_cases hc : up.capCt1 = 0
      · ipm have pure _hTriv consuming [hct] by
          ((show IteBuf m up.bufCt1 uc.ct1 up.capCt1 ⊢ emp by
              dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
            (Entails.of_eq (AtomSep.pure_true).symm))
        v5_br_true (ofNat64_beq_zero_true hc)
        v5_step_jmp
        ipm goal apply by (arm4_err_181_sd c _ _ 0#64 pa sa he rfl)
        ipm update [ha0, ha1] from hyp hdead
        ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
      · v5_br_false (ofNat64_beq_zero_false up.ct63 hc)
        v5_auto_ops
        ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
          (spec := StatesFromPbV2Defs.deallocV5Spec m up.bufCt1 up.capCt1 pa sa) ⟨up.bufCt1, up.capCt1, pa, sa, rfl⟩)
        ipm goal split left [hct, hheap]
        · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64,
            ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
          ipm update _hU consuming [hct] by (iteBuf_to_uninit m up.bufCt1 uc.ct1 up.capCt1 vct)
          ipm have [_hu, _hblk] consuming [_hU] by (ite_emp_ne_zero hc)
          ipm goal apply by (AtomSep.bupd_intro _)
          ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, up.ct_ne⟩
          · ipm frame!
        ipm intro pure _rets, _hPost
        dsimp only [StatesFromPbV2Defs.deallocV5Spec]
        ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
        dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
        v5_auto_steps; v5_jump_fast
        ipm goal apply by (arm4_err_181_sd c _ _ 0#64 pa sa he rfl)
        ipm update [ha0, ha1] from hyp hdead
        ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!)
  have h306 : ∀ (x22' : BitVec 64),
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
        (|==> (ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8)) ∗
        IteBuf m up.bufMk uc.auth.macKey up.capMk ∗ IteBuf m up.bufDk uc.dk up.capDk ∗
        IteBuf m up.bufCt1 uc.ct1 up.capCt1) ⊢
      SWP c 306 [.int .w64 up.bufMk, .int .w64 up.bufDk, .int .w64 (BitVec.ofNat 64 up.capDk),
        .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 up.capCt1), .int .w64 up.bufCt1,
        .int .w64 x22', .int .w64 (BitVec.ofNat 64 up.capMk)] := by
    intro x22'
    ipm enter as [pers hctx, [h8, [hsretU, [hpb, [hheap, [hdead, [hmk, [hdk, hct]]]]]]]]
    v5_auto_ops
    v5_opt_dealloc_ite m, up.bufMk, uc.auth.macKey, up.capMk, vmk, pa, sa, hmk, hheap => (
      ipm goal apply by (h308 _ _); ipm frame!)
  v5_auto_ops
  v5_opt_dealloc_ite m, up.bufRk, uc.auth.rootKey, up.capRk, vrk, pa, sa, hrk, hheap => (
    ipm goal apply by (h306 _); ipm frame!)

private theorem arm4_err_354 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (x22 w72 w128 : BitVec 64) (pa sa : Nat) (he : c.errOk .stateDecode pa sa) :
    (|==> (c.base pa sa ∗ ptsToUninit c.a0 72 ∗ W0 c.a0 72 w72 ∗ W0 c.a0 80 up.bufCt1 ∗ U0 c.a0 88 8 ∗
      W0 c.a0 96 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 104 16 ∗
      W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 128 w128 ∗ U0 c.a0 136 8 ∗
      W0 c.a0 144 up.bufDk ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 up.capDk) ∗ U0 c.a0 224 2088 ∗ ptsToUninit c.a1 8 ∗
      up.dropHeaps)) ⊢
      SWP c 354 [.int .w64 c.sretPtr, .int .w64 x22, .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 up.bufRk] := by
  ipm enter as h
  v5_enter
  ipm update h from hyp h
  dsimp only [EkSentUcParts.dropHeaps]
  ipm have [[pers hctx, [h8, [hsretU, [hpb, hheap]]]], [hg0a, [h72, [h80, [hg88, [h96, [hg104,
    [h120, [h128, [hg136, [h144, [hg152, [h168, [hg176, [h216, [hg224, [ha1, [hrk, [hmk, [hdk, hct]]]]]]]]]]]]]]]]]]]] from hyp h
  v5_reclaim [hg0a h72] => hg0
  v5_reclaim [h128 hg136] => hg128
  dsimp only [W0, U0]
  v5_auto_steps
  v5_opt_dealloc m, up.bufRk, up.capRk, pa, sa, hrk, hheap, up.rk63, up.rk_ne => (
    v5_auto_ops
    v5_opt_dealloc m, up.bufMk, up.capMk, pa, sa, hmk, hheap, up.mk63, up.mk_ne => (
      v5_auto_ops
      v5_opt_dealloc m, up.bufDk, up.capDk, pa, sa, hdk, hheap, up.dk63, up.dk_ne => (
        v5_auto_ops
        by_cases hc : up.capCt1 = 0
        · ipm have pure _hTriv consuming [hct] by
            ((ite_emp_eq_zero hc).trans (Entails.of_eq (AtomSep.pure_true).symm))
          rw [hc]; v5_br_f
          v5_step_jmp
          ipm goal apply by (arm4_err_181_sd c x22 _ 0#64 pa sa he rfl)
          v5_reclaim [hg0 h80 hg88 h96 hg104 h120 hg128 h144 hg152 h168 hg176 h216 hg224] => ha0
          ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
        · ipm have [hu, hblk] consuming [hct] by (ite_emp_ne_zero hc)
          v5_br_true (ofNat64_bne_zero_true up.ct63 hc)
          v5_auto_ops
          v5_call_dealloc m, up.bufCt1, up.capCt1, pa, sa, hu, hblk, hheap, up.ct_ne
          v5_auto_steps; v5_jump_fast
          ipm goal apply by (arm4_err_181_sd c x22 _ 0#64 pa sa he rfl)
          v5_reclaim [hg0 h80 hg88 h96 hg104 h120 hg128 h144 hg152 h168 hg176 h216 hg224] => ha0
          ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!)))

private theorem arm4_drop_pts_176 (cap : Nat) (bufPtr x22 x24 x26 : BitVec 64)
    (pa sa : Nat) (v : List (BitVec 8)) (vs' : List (List (BitVec 8))) (base : BitVec 64) (R : SepProp)
    (hlen : (v :: vs').length * 24 < 2 ^ 64)
    (hExit : ((|==> ptsToUninit base ((v :: vs').length * 24)) ∗ m.Heap pa sa ∗ R) ⊢
      SWP c 179 [.int .w64 c.sretPtr, .int .w64 bufPtr, .int .w64 x22, .int .w64 x24,
        .int .w64 (BitVec.ofNat 64 cap), .int .w64 x26])
    (hNext : vs' ≠ [] →
      (SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗ m.Heap pa sa ∗ ((|==> ptsToUninit base 24) ∗ R)) ⊢
      SWP c 177 [.int .w64 c.sretPtr, .int .w64 bufPtr, .int .w64 ((base + 24#64) + 8#64), .int .w64 x22,
        .int .w64 (BitVec.ofNat 64 vs'.length), .int .w64 x24,
        .int .w64 (BitVec.ofNat 64 cap), .int .w64 x26]) :
    ((|==> ptsToUninit base 24) ∗ m.Heap pa sa ∗
      SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗ R) ⊢
      SWP c 176 [.int .w64 c.sretPtr, .int .w64 bufPtr, .int .w64 (base + 8#64), .int .w64 x22,
        .int .w64 (BitVec.ofNat 64 (vs'.length + 1)), .int .w64 x24,
        .int .w64 (BitVec.ofNat 64 cap), .int .w64 x26] := by
  ipm enter as [h24B, [hheap, [hrest, hR]]]
  v5_auto_ops
  cases vs' with
  | nil =>
    dsimp only [SpqrByteVecSliceOwn]
    rw [show ([v] : List (List (BitVec 8))).length * 24 = 24 from rfl] at hExit
    ipm have pure _hEmp consuming [hrest] by (Entails.of_eq (AtomSep.pure_true).symm)
    v5_br_t
    ipm goal apply by hExit
    ipm frame!
  | cons v2 vs'' =>
    have hne1 : (BitVec.ofNat 64 ((v2 :: vs'').length + 1) == 1#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, List.length_cons] at this
      simp only [List.length_cons] at hlen; omega
    v5_br_false hne1
    have hsub : BitVec.ofNat 64 ((v2 :: vs'').length + 1) - { toFin := ⟨1, by decide⟩ } =
        BitVec.ofNat 64 (v2 :: vs'').length := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofFin, List.length_cons] at hlen ⊢
      omega
    have hstepAddr : (base + 8#64) + { toFin := ⟨24, by decide⟩ } = (base + 24#64) + 8#64 := by
      change (base + 8#64) + 24#64 = (base + 24#64) + 8#64
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm 8#64 24#64]
    rw [hsub, hstepAddr]
    ipm goal apply by (hNext (by simp))
    ipm frame!

private theorem arm4_drop_pts_177 (cap : Nat) (bufPtr x22 x24 x26 : BitVec 64)
    (pa sa : Nat) (vs : List (List (BitVec 8))) (base : BitVec 64) (R : SepProp)
    (hvs : vs ≠ []) (hlen : vs.length * 24 < 2 ^ 64)
    (hExit : ((|==> ptsToUninit base (vs.length * 24)) ∗ m.Heap pa sa ∗ R) ⊢
      SWP c 179 [.int .w64 c.sretPtr, .int .w64 bufPtr, .int .w64 x22, .int .w64 x24,
        .int .w64 (BitVec.ofNat 64 cap), .int .w64 x26]) :
    (SpqrByteVecSliceOwn m.Block base .full vs ∗ m.Heap pa sa ∗ R) ⊢
      SWP c 177 [.int .w64 c.sretPtr, .int .w64 bufPtr, .int .w64 (base + 8#64), .int .w64 x22,
        .int .w64 (BitVec.ofNat 64 vs.length), .int .w64 x24,
        .int .w64 (BitVec.ofNat 64 cap), .int .w64 x26] := by
  induction vs generalizing base R with
  | nil => exact absurd rfl hvs
  | cons v vs' ih =>
    dsimp only [SpqrByteVecSliceOwn, List.length_cons]
    ipm enter as [[hv, hrest], [hheap, hR]]
    ipm have ⟨pure u24, pure cV, pure bV, pure hvP, hvPts, hvBuf⟩ consuming [hv] by
      (v2_flatten_byteVec24 m base v)
    rcases hvP with ⟨hu24_len, vp, hu24Eq, hc0, hb8, _⟩
    have hsp24 : ptsTo base .full u24 =
        (ptsTo base .full (leBytes64 (BitVec.ofNat 64 cV)) ∗
          ptsTo (base + 8#64) .full (leBytes64 bV) ∗
          ptsTo (base + 16#64) .full (leBytes64 (BitVec.ofNat 64 v.length))) := by
      rw [hu24Eq, ptsTo_append (by simp), ptsTo_append (by simp), List.length_append,
        leBytes64_length, leBytes64_length, sepConj_assoc]
    ipm have [hcapP, [hptrP, hlenP]] consuming [hvPts] by (Entails.of_eq hsp24)
    have hNext : vs' ≠ [] →
        (SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗ m.Heap pa sa ∗ ((|==> ptsToUninit base 24) ∗ R)) ⊢
        SWP c 177 [.int .w64 c.sretPtr, .int .w64 bufPtr, .int .w64 ((base + 24#64) + 8#64), .int .w64 x22,
          .int .w64 (BitVec.ofNat 64 vs'.length), .int .w64 x24,
          .int .w64 (BitVec.ofNat 64 cap), .int .w64 x26] := by
      intro hne'
      apply ih (base + 24#64) ((|==> ptsToUninit base 24) ∗ R) hne' (by simp only [List.length_cons] at hlen; omega)
      ipm enter as [htailB, [hheap, [hheadB, hR]]]
      ipm goal apply by hExit
      ipm frame [hheap, hR]
      ipm update hhead from hyp hheadB
      ipm update htail from hyp htailB
      have hm : (ptsToUninit base 24 ∗ ptsToUninit (base + 24#64) (vs'.length * 24)) ⊢
          ptsToUninit base ((v :: vs').length * 24) := by
        apply Entails.of_eq
        rw [show (v :: vs').length * 24 = 24 + vs'.length * 24 by simp [List.length_cons]; omega,
          AtomSep.ptsToUninit_add (by simp only [List.length_cons] at hlen ⊢; omega)]
      ipm have hall consuming [hhead, htail] by hm
      ipm update intro; ipm goal exact hall
    v5_auto_ops
    v5_opt_dealloc_ite m, bV, v, cV, vp, pa, sa, hvBuf, hheap => (
      ipm goal apply by (arm4_drop_pts_176 c cap bufPtr x22 x24 x26 pa sa v vs' base R hlen hExit hNext)
      ipm frame [hheap, hrest, hR]
      v5_reclaim [hcapP hptrP hlenP] => h24
      exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp]))

private theorem arm4_drop_pts_174 (d : PolynomialDecoder) (cap : Nat) (bufPtr x22 x24 x26 : BitVec 64)
    (err : Error) (R_wit : SepProp) (pa sa : Nat) (he : c.errOk err pa sa)
    (hle : d.pts.length ≤ cap) (hcap : cap < 2 ^ 59) (hne : bufPtr ≠ 0#64)
    (hpackErr : Arm4ErrPack c.sretPtr x22 x24 x26 err R_wit) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗ m.Heap pa sa ∗
      IteNestedBuf m bufPtr d.pts cap ∗ R_wit ∗
      (|==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8))) ⊢
      SWP c 174 [.int .w64 c.sretPtr, .int .w64 bufPtr, .int .w64 x22,
        .int .w64 (BitVec.ofNat 64 d.pts.length), .int .w64 x24,
        .int .w64 (BitVec.ofNat 64 cap), .int .w64 x26] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hheap, [hbuf, [hwit, hdead]]]]]]
  have h179 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      m.Heap pa sa ∗ R_wit ∗ (|==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8)) ∗
      (if cap = 0 then emp else (|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24))) ⊢
      SWP c 179 [.int .w64 c.sretPtr, .int .w64 bufPtr, .int .w64 x22, .int .w64 x24,
        .int .w64 (BitVec.ofNat 64 cap), .int .w64 x26] := by
    ipm enter as [pers hctx, [h8, [hsretU, [hheap, [hwit, [hdead, hbuf]]]]]]
    v5_auto_ops
    by_cases hc0 : cap = 0
    · ipm have pure _hTriv consuming [hbuf] by
        ((ite_emp_eq_zero hc0).trans (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true hc0)
      ipm goal apply by (arm4_err_181 c x22 x24 x26 err R_wit pa sa he hpackErr)
      ipm update [hpb, [ha0, ha1]] from hyp hdead
      ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
    · ipm have [huB, hblk] consuming [hbuf] by (ite_emp_ne_zero hc0)
      v5_br_false (ofNat64_beq_zero_false (by omega) hc0)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := StatesFromPbV2Defs.deallocV5Spec m bufPtr (cap * 24) pa sa) ⟨bufPtr, cap * 24, pa, sa, rfl⟩)
      ipm goal split left [huB, hblk, hheap]
      · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64,
          ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
        ipm update hu from hyp huB
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, hne⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [StatesFromPbV2Defs.deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      ipm goal apply by (arm4_err_181 c x22 x24 x26 err R_wit pa sa he hpackErr)
      ipm update [hpb, [ha0, ha1]] from hyp hdead
      ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
  v5_auto_ops
  by_cases hlen0 : d.pts.length = 0
  · v5_br_true (ofNat64_beq_zero_true hlen0)
    have hflat : IteNestedBuf m bufPtr d.pts cap ⊢
        (if cap = 0 then emp else (|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24)) := by
      dsimp only [IteNestedBuf, StatesFromPbReloc.NestedVecHeap]
      by_cases hc0 : cap = 0
      · simp only [hc0, ↓reduceIte]; ipm enter as [pure _, hbody]; ipm goal exact hbody
      · simp only [hc0, ↓reduceIte]
        have hnil : d.pts = [] := List.eq_nil_of_length_eq_zero hlen0
        rw [hnil]; dsimp only [SpqrByteVecSliceOwn]
        simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
        ipm enter as [pure _, [_, [hu, hblk]]]
        ipm goal split left [hu]
        · ipm update intro; ipm goal exact hu
        · ipm goal exact hblk
    ipm have hbufU consuming [hbuf] by hflat
    ipm goal apply by h179; ipm frame!
  · v5_br_false (ofNat64_beq_zero_false (by omega) hlen0)
    have hcNe : cap ≠ 0 := by omega
    have hopen : IteNestedBuf m bufPtr d.pts cap ⊢
        (SpqrByteVecSliceOwn m.Block bufPtr .full d.pts ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (d.pts.length * 24)) ((cap - d.pts.length) * 24) ∗
          m.Block bufPtr (cap * 24)) := by
      dsimp only [IteNestedBuf, StatesFromPbReloc.NestedVecHeap]
      simp only [hcNe, ↓reduceIte]; ipm enter as [pure _, hbody]; ipm goal exact hbody
    ipm have [hslice, [hremU, hblk]] consuming [hbuf] by hopen
    v5_step_jmp
    ipm goal apply by (arm4_drop_pts_177 c cap bufPtr x22 x24 x26 pa sa d.pts bufPtr
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗ R_wit ∗
        (|==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8)) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (d.pts.length * 24)) ((cap - d.pts.length) * 24) ∗
        m.Block bufPtr (cap * 24))
      (fun h => hlen0 (by simp [h])) (by omega) ?_)
    · ipm frame!
    · ipm enter as [husedB, [hheap, [pers hctx, [h8, [hsretU, [hwit, [hdead, [hremU, hblk]]]]]]]]
      ipm goal apply by h179
      ipm frame [hctx, h8, hsretU, hheap, hwit, hdead]
      simp only [hcNe, ↓reduceIte]
      ipm goal split left [husedB, hremU]
      · ipm update hused from hyp husedB
        have hmerge : (ptsToUninit bufPtr (d.pts.length * 24) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (d.pts.length * 24)) ((cap - d.pts.length) * 24)) ⊢
            ptsToUninit bufPtr (cap * 24) := by
          apply Entails.of_eq
          rw [show cap * 24 = d.pts.length * 24 + (cap - d.pts.length) * 24 by omega,
            AtomSep.ptsToUninit_add (by omega)]
        ipm have hall consuming [hused, hremU] by hmerge
        ipm update intro; ipm goal exact hall
      · ipm goal exact hblk

private theorem arm4_ok_108 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (wCt4 : BitVec 32) (wCt2 : BitVec 16) (wCt1 : BitVec 8) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec }))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hct_reasm : [((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8)] ++
      (leBytes64 (BitVec.zeroExtend 64 wCt4 |||
        (BitVec.zeroExtend 64 (wCt2.zeroExtend 32 ||| (wCt1.zeroExtend 32 <<< 16)) <<< 32))).take 7 =
      leBytes64 (BitVec.ofNat 64 uc.ct1.length))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (|==> (c.base pa sa ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 40 ∗ Q0 c.a0 40 (BitVec.zeroExtend 128 uc.epoch) ∗ U0 c.a0 56 8 ∗
      W0 c.a0 64 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      W0 c.a0 72 (BitVec.zeroExtend 64 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8)) ∗
      W0 c.a0 80 up.bufCt1 ∗ U0 c.a0 88 8 ∗ W0 c.a0 96 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 104 16 ∗
      W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 128 (BitVec.ofNat 64 uc.dk.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 up.bufDk ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 up.capDk) ∗ U0 c.a0 224 16 ∗
      W0 c.a0 240 (BitVec.ofNat 64 uc.auth.rootKey.length) ∗ U0 c.a0 248 1648 ∗
      P0 c.a0 1896 (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
        leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) ∗
      U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8)) ⊢
      SWP c 108 [.int .w64 (BitVec.ofNat 64 cap0), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 (c.allocaBase 0 + 1904#64),
        .int .w64 (BitVec.zeroExtend 64 wCt1), .int .w64 (BitVec.zeroExtend 64 wCt2),
        .int .w64 (BitVec.zeroExtend 64 wCt4), .int .w64 (BitVec.ofNat 64 up.capMk),
        .int .w64 (c.allocaBase 0 + 1808#64), .int .w64 up.bufRk] := by
  ipm enter as h
  v5_enter
  ipm update h from hyp h
  ipm have [[pers hctx, [h8, [hsretU, [hpb, hheap]]]], [hucH, [hcore, [hg0, [h40, [hg56, [h64, [h72,
    [h80, [hg88, [h96, [hg104, [h120, [h128, [hg136, [h144, [hg152, [h168, [hg176, [h216, [hg224,
    [h240, [hg248, [hdec400, [hg2296, ha1]]]]]]]]]]]]]]]]]]]]]]]]] from hyp h
  dsimp only [W0, Q0, U0, P0]
  rw [v5_sret_ok_eq c.sretPtr c.pb _ hres]
  v5_split_uo hg176, c.a0, 176, [4, 4, 8, 16, 8] => [hg176a, [h180u, [h184u, [hg192, h208u]]]]
  v5_split_uo hg224, c.a0, 224, [8, 8] => [hg224a, h232u]
  ipm have [hs100u, [hg576, [hu250u, [h616u, [h632u, [h648u, [h664u, [h680u, [h696u, [h712u,
    [h728u, [h744u, [h760u, [h776u, [h792u, [h808u, [h824u, [h840u, [hg848, [h856u, [hu360mu,
    [h888u, hg904]]]]]]]]]]]]]]]]]]]]]] consuming [hg248] by (Entails.of_eq (arm46_split_248 c.a0))
  ipm update ⟨pure u360lo, pure hu360lo, h856⟩ from hyp h856u
  ipm update ⟨pure u360hi, pure hu360hi, h888⟩ from hyp h888u
  ipm update ⟨pure u360m, pure hu360m, hu360mP⟩ from hyp hu360mu
  ipm update ⟨pure u250, pure hu250, hu250P⟩ from hyp hu250u
  ipm update ⟨pure s100, pure hs100, hs100P⟩ from hyp hs100u
  generalize hbs400_def : (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
    leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) = bs400
  have hbs400 : bs400.length = 400 := by rw [← hbs400_def]; simp [hmid]
  v5_auto_steps; v5_jump_fast
  v5_step_jmp
  v5_reclaim [hg0 h40 hg56 h64 h72 h80 hg88 h96 hg104 h120 h128 hg136 h144 hg152 h168 hg176a] => h0_180
  v5_split_u h0_180, c.a0, [140, 4, 16, 8, 12] => [hg0_140, [hb94u, [hg144, [hwa8u, hg168]]]]
  ipm update ⟨pure b94, pure hb94, hb94P⟩ from hyp hb94u
  ipm update ⟨pure wa8_bs, pure hwa8_len, hwa8P⟩ from hyp hwa8u
  v5_reclaim [h216 hg224a] => hg216
  v5_reclaim [h240] => hg240
  ipm update [hs770P, hg1936_all] consuming [hdec400, hg2296] by (v2_split_400_to_s770 c.a0 bs400 hbs400)
  have hrm : ∀ o n, o + n ≤ 376 → readSlice bs400 (8 + o) n = readSlice mid376 o n := fun o n h => by
    rw [← hbs400_def]; exact v2_dec400_readSlice_mid cap0 dec.ptsNeeded mid376 wDone hmid o n h
  have hrm_pts : readSlice bs400 384 8 = leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_pts cap0 dec.ptsNeeded mid376 wDone hmid
  have hrm_done : readSlice bs400 392 8 = leBytes64 wDone := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_done cap0 dec.ptsNeeded mid376 wDone hmid
  have hstg := arm46_stage_dec400 c.a0 bs400 u250 u360lo u360m u360hi 56
    hbs400 hu250 hu360lo hu360m hu360hi (Or.inl rfl)
  simp only [Nat.reduceAdd, Nat.reduceSub] at hstg
  ipm have ⟨pure s250, pure s360, pure hsP, hs250P, hs360P⟩ consuming
    [hu250P, h616u, h632u, h648u, h664u, h680u, h696u, h712u, h728u, h744u, h760u, h776u,
     h792u, h808u, h824u, h840u, h856, hu360mP, h888] by hstg
  rcases hsP with ⟨hs250_len, hd250, hs360_len, hr23, hr15⟩
  have hwa8_eq : leBytes64 (word64OfBytesLE wa8_bs 0) = wa8_bs :=
    (leBytes64_word64_exact wa8_bs hwa8_len).symm
  rw [← hwa8_eq]
  have htrunc32_64 (x : BitVec 32) : (BitVec.zeroExtend 64 x).truncate 32 = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have hzext16 (x : BitVec 16) : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 x) = BitVec.zeroExtend 64 x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.zeroExtend, hi]
  have hzext8 (x : BitVec 8) : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 x) = BitVec.zeroExtend 64 x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.zeroExtend, hi]
  have hshift_eq : BitVec.zeroExtend 64 wCt4 |||
      BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 wCt2) |||
          BitVec.truncate 32 (BitVec.zeroExtend 64 wCt1) <<< 16) <<< 32 =
      BitVec.zeroExtend 64 wCt4 |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 wCt2 ||| BitVec.zeroExtend 32 wCt1 <<< 16) <<< 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · simp only [h32, decide_false, Bool.not_false, Bool.true_and,
        show i - 32 < 64 by omega, show i - 32 < 32 by omega, decide_true]
      by_cases h16 : i - 32 < 16
      · simp [h16]
      · simp [h16, show i - 32 - 16 < 64 by omega, show i - 32 - 16 < 32 by omega]
  dsimp only [BitVec.toNat]
  rw [show 16 % 32 = 16 from rfl, show 32 % 64 = 32 from rfl,
    show c.allocaBase 0 + 864#64 = c.a0 + 856#64 by dsimp [StatesV5Ctx.a0]; bv_omega,
    show c.allocaBase 0 + 592#64 = c.a0 + 584#64 by dsimp [StatesV5Ctx.a0]; bv_omega, hshift_eq]
  ipm goal apply by (wp_ok_429 c
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE wa8_bs 0)
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 32 1).headD 0#8)))
    (word64OfBytesLE (readSlice bs400 336 8) 0) (word64OfBytesLE (readSlice bs400 384 8) 0)
    (word64OfBytesLE (readSlice bs400 304 8) 0) s100 s250 s360 (bs400.take 40)
    (word64OfBytesLE (readSlice bs400 320 8) 0)
    (up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376) pa sa
    hb94 (v5_leBytes32_len _) hs100 hs250_len hs360_len (by simp [hbs400]) hpa hsa ?_)
  · dsimp only [V2OkStageOwn, V2OkStageGaps]
    ipm frame!
  · rw [hres]
    set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 32 1).headD 0#8))
    have hr15_len : (readSlice s360 0x20 15).length = 15 := readSlice_length (by omega)
    have h90_len := sretBytes090_190_len bbc s250 s360 hs250_len hs360_len
    have hmid_eq : (([(BitVec.zeroExtend 64 ((readSlice bs400 8 1).headD 0#8)).truncate 8] ++
        readSlice s360 0x20 15) ++ leBytes64 (word64OfBytesLE (readSlice bs400 24 8) 0) ++
        sretBytes090_190 bbc s250 s360) ++
        (leBytes64 (word64OfBytesLE (readSlice bs400 288 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 296 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 304 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 312 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 320 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 328 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 336 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 344 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 352 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 360 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 368 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 376 8) 0)) = mid376 := by
      dsimp only [sretBytes090_190, bbc]
      rw [v5_trunc8_zext64, hr23, hr15, hd250,
        hrm 25 23 (by decide), hrm 1 15 (by decide), hrm 48 232 (by decide),
        v2_leBytes32_getD0_readSlice1 bs400 32 (by omega), hrm 24 1 (by decide)]
      have h0_1 : [(readSlice bs400 8 1).headD 0#8] = readSlice mid376 0 1 := by
        rw [hrm 0 1 (by decide)]; cases mid376 with | nil => simp at hmid | cons b _ => rfl
      have hw8 : ∀ o, o + 8 ≤ 376 →
          leBytes64 (word64OfBytesLE (readSlice bs400 (8 + o) 8) 0) = readSlice mid376 o 8 :=
        fun o ho => by rw [hrm o 8 ho, leBytes64_word64_readSlice8 mid376 o (by omega)]
      rw [h0_1, hw8 16 (by decide), hw8 280 (by decide), hw8 288 (by decide), hw8 296 (by decide),
        hw8 304 (by decide), hw8 312 (by decide), hw8 320 (by decide), hw8 328 (by decide),
        hw8 336 (by decide), hw8 344 (by decide), hw8 352 (by decide), hw8 360 (by decide),
        hw8 368 (by decide)]
      simp only [List.append_assoc]
      have cat (o k n : Nat) (ho : o + k + n ≤ 376 := by decide) :
          readSlice mid376 o k ++ readSlice mid376 (o + k) n = readSlice mid376 o (k + n) :=
        readSlice_adj_append mid376 o k n (by omega)
      rw [cat 360 8 8, cat 352 8 16, cat 344 8 24, cat 336 8 32, cat 328 8 40, cat 320 8 48,
        cat 312 8 56, cat 304 8 64, cat 296 8 72, cat 288 8 80, cat 280 8 88, cat 48 232 96,
        cat 25 23 328, cat 24 1 351, cat 16 8 352, cat 1 15 360, cat 0 1 375]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]
    have hm_mid : (ptsTo (c.sretPtr + 0x78#64) .full
          ([(BitVec.zeroExtend 64 ((readSlice bs400 8 1).headD 0#8)).truncate 8] ++
            readSlice s360 0x20 15) ∗
        ptsToU64 (c.sretPtr + 0x88#64) .full (word64OfBytesLE (readSlice bs400 24 8) 0) ∗
        ptsTo (c.sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
        ptsTo (c.sretPtr + 0xa8#64) .full (s250.drop 0x20) ∗
        ptsToU64 (c.sretPtr + 0x190#64) .full (word64OfBytesLE (readSlice bs400 288 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x198#64) .full (word64OfBytesLE (readSlice bs400 296 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a0#64) .full (word64OfBytesLE (readSlice bs400 304 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a8#64) .full (word64OfBytesLE (readSlice bs400 312 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b0#64) .full (word64OfBytesLE (readSlice bs400 320 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b8#64) .full (word64OfBytesLE (readSlice bs400 328 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1c0#64) .full (word64OfBytesLE (readSlice bs400 336 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1c8#64) .full (word64OfBytesLE (readSlice bs400 344 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1d0#64) .full (word64OfBytesLE (readSlice bs400 352 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1d8#64) .full (word64OfBytesLE (readSlice bs400 360 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1e0#64) .full (word64OfBytesLE (readSlice bs400 368 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1e8#64) .full (word64OfBytesLE (readSlice bs400 376 8) 0)) =
        ptsTo ((c.sretPtr + 0x70#64) + 8#64) .full mid376 := by
      let tail96 := leBytes64 (word64OfBytesLE (readSlice bs400 288 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 296 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 304 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 312 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 320 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 328 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 336 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 344 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 352 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 360 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 368 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 376 8) 0)
      have hm190 : ptsTo (c.sretPtr + 0x190#64) .full tail96 =
          (ptsToU64 (c.sretPtr + 0x190#64) .full (word64OfBytesLE (readSlice bs400 288 8) 0) ∗
            ptsToU64 (c.sretPtr + 0x198#64) .full (word64OfBytesLE (readSlice bs400 296 8) 0) ∗
            ptsToU64 (c.sretPtr + 0x1a0#64) .full (word64OfBytesLE (readSlice bs400 304 8) 0) ∗
            ptsToU64 (c.sretPtr + 0x1a8#64) .full (word64OfBytesLE (readSlice bs400 312 8) 0) ∗
            ptsToU64 (c.sretPtr + 0x1b0#64) .full (word64OfBytesLE (readSlice bs400 320 8) 0) ∗
            ptsToU64 (c.sretPtr + 0x1b8#64) .full (word64OfBytesLE (readSlice bs400 328 8) 0) ∗
            ptsToU64 (c.sretPtr + 0x1c0#64) .full (word64OfBytesLE (readSlice bs400 336 8) 0) ∗
            ptsToU64 (c.sretPtr + 0x1c8#64) .full (word64OfBytesLE (readSlice bs400 344 8) 0) ∗
            ptsToU64 (c.sretPtr + 0x1d0#64) .full (word64OfBytesLE (readSlice bs400 352 8) 0) ∗
            ptsToU64 (c.sretPtr + 0x1d8#64) .full (word64OfBytesLE (readSlice bs400 360 8) 0) ∗
            ptsToU64 (c.sretPtr + 0x1e0#64) .full (word64OfBytesLE (readSlice bs400 368 8) 0) ∗
            ptsToU64 (c.sretPtr + 0x1e8#64) .full (word64OfBytesLE (readSlice bs400 376 8) 0)) := by
        dsimp only [tail96]; simp only [List.append_assoc]; iterate 11 rw [ptsTo_append (by simp), leBytes64_length]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
      rw [← hmid_eq, BitVec.add_assoc, v5_trunc8_zext64, ← hm190]
      dsimp only [ptsToU64]
      have h90 := merge_sret_090_190 c.sretPtr bbc s250 s360 hs250_len hs360_len
      have m1 := merge_pts_off (base := c.sretPtr) (o1 := 0x78) (o2 := 0x88) (n1 := 16) (n2 := 8)
        ([((readSlice bs400 8 1).headD 0#8)] ++ readSlice s360 0x20 15)
        (leBytes64 (word64OfBytesLE (readSlice bs400 24 8) 0)) (by simp [hr15_len]) (leBytes64_length _)
      have m2 := merge_pts_off (base := c.sretPtr) (o1 := 0x78) (o2 := 0x90) (n1 := 24) (n2 := 256)
        (([((readSlice bs400 8 1).headD 0#8)] ++ readSlice s360 0x20 15) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 24 8) 0))
        (sretBytes090_190 bbc s250 s360) (by simp [hr15_len]) h90_len
      have m3 := merge_pts_off (base := c.sretPtr) (o1 := 0x78) (o2 := 0x190) (n1 := 280) (n2 := 96)
        ((([((readSlice bs400 8 1).headD 0#8)] ++ readSlice s360 0x20 15) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 24 8) 0)) ++ sretBytes090_190 bbc s250 s360)
        tail96 (by simp [hr15_len, h90_len]) (by simp [tail96])
      simp only [← BitVec.ofNat_add, Nat.reduceAdd] at h90 m1 m2 m3 ⊢
      rw [← sepConj_assoc (ptsTo (c.sretPtr + 144#64) _ _), h90,
        ← sepConj_assoc (ptsTo (c.sretPtr + 120#64) _ _), m1,
        ← sepConj_assoc (ptsTo (c.sretPtr + 120#64) _ _), m2, m3]
    have h_rk := pack_byteVec_hdr m (c.sretPtr + 8#64) uc.auth.rootKey up.capRk up.bufRk
      (add_ofNat_bound c.hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
    have h_mk := pack_byteVec_hdr m (c.sretPtr + 0x20#64) uc.auth.macKey up.capMk up.bufMk
      (add_ofNat_bound c.hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
    have h_dk := pack_byteVec_hdr m (c.sretPtr + 0x38#64) uc.dk up.capDk up.bufDk
      (add_ofNat_bound c.hsret (by decide)) up.dk_le up.dk63 up.dk_ne up.dk_bnd
    have h_ct := pack_byteVec_hdr m (c.sretPtr + 0x50#64) uc.ct1 up.capCt1 up.bufCt1
      (add_ofNat_bound c.hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
    have h_dec := pack_polyDecoder_u64Done m.Block (c.sretPtr + 0x70#64) dec cap0 mid376
      (BitVec.ofNat 64 cap0) (word64OfBytesLE (readSlice bs400 384 8) 0)
      (word64OfBytesLE (readSlice bs400 392 8) 0) (add_ofNat_bound c.hsret (by decide)) hmid rfl
      (by rw [hrm_pts, AtomSep.Pure.word64OfBytesLE_leBytes64])
      (by rw [hrm_done, AtomSep.Pure.word64OfBytesLE_leBytes64]; exact hwDone)
    let h_tail {v4} := pack_tail_200 c.sretPtr v4 (word64OfBytesLE wa8_bs 0) b94 s100 s250 (bs400.take 40)
      hs100 (by omega) (by simp [hbs400])
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm_mid h_rk h_mk h_dk h_ct h_dec
    dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, ChunkedEkSentCt1ReceivedOwn,
      UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn, EkSentUcParts.liveHeaps, mkOk429Regs]
    rw [v5_trunc8_zext64, hct_reasm, leBytes128_simdIns64_hi, ptsTo_leBytes64_pair]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    ipm enter as [[hw0, [hw8, [hw10, [hw18, [hw20, [hw28, [hw30, [hw38, [hw40, [hw48, [hw50, [hw58, [hw60,
      [[hepoch, hcap0], [hw78, [hw88, [hw90, [hwa8, [hw190, [hw198, [hw1a0, [hw1a8, [hw1b0, [hw1b8,
      [hw1c0, [hw1c8, [hw1d0, [hw1d8, [hw1e0, [hw1e8, [hw1f0, [hw1f8, [hw200, [hw210, [hw218,
      [hw230, hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]], [[hrk, [hmk, [hdk, hct]]], hcore]]
    ipm have ⟨pure tail, pure htl, htlP⟩ consuming [hw200, hw210, hw218, hw230, hw378] by h_tail
    ipm have hmid_raw consuming [hw78, hw88, hw90, hwa8, hw190, hw198, hw1a0, hw1a8, hw1b0, hw1b8,
      hw1c0, hw1c8, hw1d0, hw1d8, hw1e0, hw1e8] by (Entails.of_eq hm_mid)
    ipm have hRkO consuming [hw8, hw10, hw18, hrk] by h_rk
    ipm have hMkO consuming [hw20, hw28, hw30, hmk] by h_mk
    ipm have hDkO consuming [hw38, hw40, hw48, hdk] by h_dk
    ipm have hCtO consuming [hw50, hw58, hw60, hct] by h_ct
    ipm have hDecO consuming [hcap0, hmid_raw, hw1f0, hw1f8, hcore] by h_dec
    ipm goal exists tail; ipm goal split left []; · ipm goal pure; exact ⟨c.hsret, htl⟩
    ipm goal split left [hw0]; · ipm goal exact hw0
    simp only [sepConj_assoc]
    ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
    ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
    ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
    ipm frame!

private theorem arm4_b104_check (v : V1State.Chunked.EkSentCt1Received)
    (uc104 dSrc32 : List (BitVec 8)) (dCap : BitVec 64) (ucHeap : SepProp)
    (hpb : c.pb.innerState = some (.ekSentCt1Received v))
    (h104 : uc104.length = 104) (hd32 : dSrc32.length = 32)
    (hucSpec : Arm4UcSpec c.a0 m v uc104 ucHeap)
    (hdecOk : match v.receivingCt2 with | none => True | some d => d.ptsNeeded = 0x50#32) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full uc104 ∗
      (|==> ptsToUninit (c.pbPtr + 0x70#64) 0x70) ∗ m.Heap c.physAvail c.slotsAvail ∗ ucHeap ∗
      OptDecHeap m.Block v.receivingCt2 dCap dSrc32 ∗ ptsToUninit c.a0 2312 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0))) ⊢
    SWP c 104
      [.int .w64 (word64OfBytesLE (readSlice uc104 56 8) 0),
       .v128 (word128OfBytesLE (readSlice uc104 16 16) 0),
       .v128 (word128OfBytesLE (readSlice uc104 64 16) 0),
       .v128 (word128OfBytesLE (readSlice uc104 40 16) 0),
       .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
       .int .w64 (word64OfBytesLE (readSlice uc104 8 8) 0),
       .int .w64 (word64OfBytesLE (readSlice dSrc32 24 8) 0),
       .int .w64 c.pbPtr, .int .w64 (word64OfBytesLE (readSlice uc104 0 8) 0),
       .int .w64 (c.allocaBase 0 + 1280#64),
       .int .w64 (word64OfBytesLE (readSlice uc104 32 8) 0),
       .int .w64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
       .int .w64 (word64OfBytesLE (readSlice uc104 80 8) 0),
       .int .w64 dCap,
       .v128 (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0))] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpb0, [huc104P, [hpb70B, [hheap, [hucH, [hdecH, [ha0, ha1]]]]]]]]]]
  v5_auto_ops
  dsimp only [Arm4UcSpec] at hucSpec
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, hucEq⟩; rw [hucEq, hw0]; v5_br_t
    v5_step_jmp
    v5_auto_ops
    cases hdec_c : v.receivingCt2 with
    | none =>
      dsimp only [OptDecHeap, hdec_c]; ipm have pure hdNone from hyp hdecH; rw [hdNone]; v5_br_t
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
          hdec_c, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
      ipm goal apply by (arm4_err_181_sd c _ _ 0#64 c.physAvail c.slotsAvail
        ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ rfl)
      ipm update hpb70 from hyp hpb70B
      v5_reclaim [hpb0 huc104P hpb70] => hpbAll
      v5_reclaim [ha1] => ha1u
      ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
    | some d =>
      simp only [hdec_c] at hdecOk
      ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
        (unpack_optDecHeap_some m d dCap dSrc32)
      rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
      v5_br_false (v5_add1_ne_zero (by omega))
      rw [hd0, hd8]
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
          hdec_c, hdecOk, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc_c,
          Bind.bind, Except.bind, Functor.map, Except.map]
      have hpackSD : Arm4ErrPack c.sretPtr (word64OfBytesLE (readSlice uc104 32 8) 0)
          (word64OfBytesLE (readSlice uc104 80 8) 0) 0#64 .stateDecode emp := by
        dsimp only [Arm4ErrPack]
        ipm enter as [a, [b, [e, hEmp]]]
        ipm have pure _ consuming [hEmp] by (Entails.of_eq AtomSep.pure_true.symm)
        ipm goal apply by (pack_err_3u64_sd_p c.sretPtr 0#64
          (word64OfBytesLE (readSlice uc104 32 8) 0) (word64OfBytesLE (readSlice uc104 80 8) 0) c.hsret rfl)
        ipm frame!
      ipm goal apply by (arm4_drop_pts_174 c d capD bufD _ _ 0#64 .stateDecode emp
        c.physAvail c.slotsAvail ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ hleD hc59 hneD hpackSD)
      ipm frame [hctx, h8, hsretU, hheap, hnest]
      ipm update hpb70 from hyp hpb70B
      v5_reclaim [hpb0 huc104P hpb70] => hpbAll
      v5_reclaim [ha1] => ha1u
      ipm update intro; ipm frame!
  | some u =>
    simp only [huc_c] at hucSpec
    rcases hucSpec with ⟨cDk, cCt, bDk, bCt, vdk, vct, hw0, hw8, hw24, hw32, hrepUc, _⟩
    rw [hw0]; v5_br_false (v5_add1_ne_zero vdk.hc63); rw [← hw0]
    set uc88 := uc104.take 88
    have hsp104 : ptsTo (c.pbPtr + 8#64) .full uc104 =
        (ptsTo (c.pbPtr + 8#64) .full uc88 ∗
         ptsTo (c.pbPtr + 0x60#64) .full (readSlice uc104 88 16)) := by
      have h := List.take_append_drop 88 uc104
      rw [show uc104.drop 88 = readSlice uc104 88 16 by
        unfold readSlice; rw [List.take_of_length_le (by simp [List.length_drop, h104])]] at h
      conv_lhs => rw [← h]
      rw [ptsTo_append (by simp [List.length_take, readSlice_length (by omega : 88 + 16 ≤ uc104.length), h104]),
        show uc88.length = 88 by simp [uc88, h104], BitVec.add_assoc]; rfl
    ipm have [huc88, huc16] consuming [huc104P] by (Entails.of_eq hsp104)
    have h88_len : uc88.length = 88 := by simp [uc88, h104]
    have hauthMax : OptAuthMaxOk u.auth := by
      have := c.hmax; simpa [V1StateAuthMaxOk, hpb, huc_c] using this
    v5_split_u ha0, c.a0, [1400, 8, 8, 16, 8, 16, 8, 16, 8, 16, 392, 104, 312] =>
      [hg0, [h1400, [h1408, [h1416, [h1432, [h1440, [h1456, [h1464, [h1480, [h1488,
        [hg1504, [h1896, hg2000]]]]]]]]]]]]
    v5_enter
    v5_reclaim [hpb0 huc88] => hpb0_96
    v5_auto_steps
    have h1400_m := arm4_merge_uc104 (c.a0 + 1400#64) uc104 h104
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc] at h1400_m
    ipm have h1400P consuming [h1400, h1408, h1416, h1432, h1440, h1456, h1464, h1480, h1488] by h1400_m
    ipm have hucPB consuming [h1400P, hucH] by hrepUc
    have hneedP : statesFromPbPhysNeed c.deps c.pb =
        optCallAuthPhys c.deps u.auth + optDecPhys c.deps v.receivingCt2 := by
      simp [statesFromPbPhysNeed, hpb, huc_c]
    have hneedS : statesFromPbSlotsNeed c.deps c.pb =
        optCallAuthSlots c.deps u.auth + optDecSlots c.deps v.receivingCt2 := by
      simp [statesFromPbSlotsNeed, hpb, huc_c]
    have hpn_uc : ekSentCt1RecvFromPbPhysNeed c.deps u ≤ c.physAvail := by
      have := c.hphys
      cases hau : u.auth <;> simp [ekSentCt1RecvFromPbPhysNeed, optCallAuthPhys, hau] at hneedP this ⊢; omega
    have hsn_uc : ekSentCt1RecvFromPbSlotsNeed c.deps u ≤ c.slotsAvail := by
      have := c.hslots
      cases hau : u.auth <;> simp [ekSentCt1RecvFromPbSlotsNeed, optCallAuthSlots, hau] at hneedS this ⊢; omega
    v5_call_ekSentCt1Recv m, (c.a0 + 1896#64), (c.a0 + 1400#64), u, c.physAvail, c.slotsAvail,
      (ekSentCt1RecvFromPbPhysNeed c.deps u), (ekSentCt1RecvFromPbSlotsNeed c.deps u),
      (Or.inl hauthMax), h1896, hucPB, hheap,
      ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
       add_ofNat_bound c.hab (by decide), add_ofNat_bound c.hab (by decide), hpn_uc, hsn_uc⟩,
      pa1, sa1, hpa1, hucRes, h1400u
    v5_step_one
    ipm update hpb70 from hyp hpb70B
    v5_reclaim [hpb0_96 huc16 hpb70] => hpbAll
    v5_reclaim [hg0 h1400u hg1504] => hg0_1896
    cases huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u with
    | error e =>
      cases e with
      | panic p =>
        dsimp only [StatesDefs.EkSentCt1ReceivedResultOwn, huc_res]
        ipm have pure hfalse from hyp hucRes; exact False.elim hfalse
      | err err =>
        dsimp only [StatesDefs.EkSentCt1ReceivedResultOwn, huc_res]
        ipm have ⟨pure tail72, pure ht72, hneg1, herrOwn, htailP⟩ from hyp hucRes
        have ht72_len : tail72.length = 72 := ht72.2
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        ipm have ⟨pure w0e, pure w1e, pure w2e, he0, he1, he2, hwit⟩ consuming [herrOwn] by
          (unpack_spqrErr_3u64_v2 (c.a0 + 1904#64) err)
        dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        v5_auto_steps; v5_br_t
        v5_auto_ops
        have hpa_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbPhysNeed, optDecPhys, optCallAuthPhys, hau] at hneedP hpa1 ⊢ <;> omega
        have hsa_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbSlotsNeed, optDecSlots, optCallAuthSlots, hau] at hneedS hpa1 ⊢ <;> omega
        have hpackE : Arm4ErrPack c.sretPtr w1e w2e w0e err (SpqrErrWitness w0e w1e w2e err) := by
          ipm enter as [a, [b, [d, hw]]]
          have hp := pack_spqrErr_3u64 (c.sretPtr + 8#64) w0e w1e w2e err
            (add_ofNat_bound c.hsret (by decide))
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hp
          ipm goal apply by hp; ipm frame!
        cases hdec : v.receivingCt2 with
        | none =>
          dsimp only [OptDecHeap, hdec]; ipm have pure hdNone from hyp hdecH; rw [hdNone]; v5_br_t
          have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) := by
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
              hdec, huc_c, huc_res, Bind.bind, Except.bind, Functor.map, Except.map]
          ipm goal apply by (arm4_err_181 c w1e w2e w0e err _ pa1 sa1 ⟨herr_pb, hpa_ok, hsa_ok⟩ hpackE)
          v5_reclaim [hg0_1896 hneg1 he0 he1 he2 htailP hg2000] => ha0
          v5_reclaim [ha1] => ha1u
          ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
        | some d =>
          simp only [hdec] at hdecOk
          ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
            (unpack_optDecHeap_some m d dCap dSrc32)
          rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
          have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) := by
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
              hdec, hdecOk, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc_c, huc_res,
              Bind.bind, Except.bind, Functor.map, Except.map]
          v5_br_false (v5_add1_ne_zero (by omega)); rw [hd0, hd8]
          ipm goal apply by (arm4_drop_pts_174 c d capD bufD w1e w2e w0e err _ pa1 sa1
            ⟨herr_pb, hpa_ok, hsa_ok⟩ hleD hc59 hneD hpackE)
          ipm frame [hctx, h8, hsretU, hheap, hnest, hwit]
          v5_reclaim [hg0_1896 hneg1 he0 he1 he2 htailP hg2000] => ha0
          v5_reclaim [ha1] => ha1u
          ipm update intro; ipm frame!
    | ok uc =>
      dsimp only [StatesDefs.EkSentCt1ReceivedResultOwn, huc_res]
      ipm have ⟨pure up, h1896, h1904, h1912, h1920, h1928, h1936, h1944, h1952, h1960, h1968,
        h1976, h1984, h1992, hucLive⟩ consuming [hucRes] by (unpack_ekSentUcOwn_v2 m (c.a0 + 1896#64) uc)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      v5_auto_steps
      v5_br_false (v5_add1_ne_zero up.rk63)
      v5_auto_ops
      cases hdec : v.receivingCt2 with
      | none =>
        dsimp only [OptDecHeap, hdec]; ipm have pure hdNone from hyp hdecH; rw [hdNone]; v5_br_t
        simp only [hdec] at hneedP hneedS
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
            hdec, huc_c, huc_res, decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
        have hpa_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbPhysNeed, optDecPhys, optCallAuthPhys, hau] at hneedP hpa1 ⊢ <;> omega
        have hsa_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbSlotsNeed, optDecSlots, optCallAuthSlots, hau] at hneedS hpa1 ⊢ <;> omega
        ipm goal apply by (arm4_err_304 c uc up _ pa1 sa1 ⟨herr_pb, hpa_ok, hsa_ok⟩)
        ipm frame [hctx, h8, hsretU, hpbAll, hheap, hucLive]
        v5_reclaim [ha1] => ha1u
        v5_reclaim [hg0_1896 h1896 h1904 h1912 h1920 h1928 h1936 h1944 h1952 h1960 h1968 h1976 h1984 h1992 hg2000] => ha0
        ipm update intro; ipm frame!
      | some d =>
        simp only [hdec] at hdecOk hneedP hneedS
        ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
          (unpack_optDecHeap_some m d dCap dSrc32)
        rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, ht25⟩
        v5_br_false (v5_add1_ne_zero (by omega))
        ipm have hdecOptP consuming [hnest] by (v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25)
        have hpn_dec : c.deps.decPhysNeed (pbToProtoPolyDecoder d) ≤ pa1 := by
          have := c.hphys
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbPhysNeed, optDecPhys, optCallAuthPhys, hau] at hneedP hpa1 this ⊢ <;> omega
        have hsn_dec : c.deps.decSlotsNeed (pbToProtoPolyDecoder d) ≤ sa1 := by
          have := c.hslots
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbSlotsNeed, optDecSlots, optCallAuthSlots, hau] at hneedS hpa1 this ⊢ <;> omega
        v5_split_u hg0_1896, c.a0,
          [40, 16, 8, 8, 16, 8, 8, 16, 16, 8, 8, 16, 8, 40, 8, 16, 8, 656, 8, 8, 8, 8, 8, 952] =>
          [hg0, [h40u, [hg56, [h64u, [h72_16, [hg88, [h96u, [hg104, [h120_16, [hg136, [h144u, [hg152,
            [h168u, [hg176, [h216u, [hg224, [h240u, [hg248, [h904u, [h912u, [h920u, [h928u,
            [h936u, hg944]]]]]]]]]]]]]]]]]]]]]]]
        v5_auto_ops
        v5_split_uo hg2000, c.a0, 2000, [296, 16] => [hg2000a, hg2296]
        have hv_eq : BitVec.truncate 64 v_pres = word64OfBytesLE (readSlice dSrc32 16 8) 0 := by
          rw [hv_pres]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
        rw [hv_eq]
        have h912_m := arm46_merge_4u64 (c.a0 + 912#64) _ _ _ _ dSrc32 (arm46_src32_eq dSrc32 hd32)
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc] at h912_m
        ipm have h912P consuming [h912u, h920u, h928u, h936u] by h912_m
        have hrepDec := repack_optPolyDec_some m.Block (c.a0 + 904#64) d (BitVec.ofNat 64 capD) dSrc32
          (add_ofNat_bound c.hab (by decide)) hd32
        dsimp only [ptsToU64] at hrepDec
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrepDec
        ipm have hdec904 consuming [h904u, h912P, hdecOptP] by hrepDec
        obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder d)
        ipm goal apply by (wpOps_call_ipm (sym := 10) (cc := 7)
          (spec := polyDecFromPbV5Spec m (c.a0 + 1896#64) (c.a0 + 904#64) (pbToProtoPolyDecoder d) decRes
            pa1 sa1 (c.deps.decPhysNeed (pbToProtoPolyDecoder d)) (c.deps.decSlotsNeed (pbToProtoPolyDecoder d)))
          ⟨c.a0 + 1896#64, c.a0 + 904#64, pbToProtoPolyDecoder d, decRes, pa1, sa1, rfl⟩)
        ipm goal split left [h1896, h1904, h1912, h1920, h1928, h1936, h1944, h1952, h1960, h1968, h1976, h1984, h1992, hg2000a, hdec904, hheap]
        · dsimp only [polyDecFromPbV5Spec, StatesFromPbV2Defs.v5A64,
            ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
          v5_reclaim [h1896 h1904 h1912 h1920 h1928 h1936 h1944 h1952 h1960 h1968 h1976 h1984 h1992 hg2000a] => h1896_400
          ipm goal apply by (AtomSep.bupd_intro _)
          ipm goal split left []
          · ipm goal pure
            exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
              hdecRes, add_ofNat_bound c.hab (by decide), add_ofNat_bound c.hab (by decide), hpn_dec, hsn_dec⟩
          · ipm frame!
        ipm intro pure _rets, _hPost
        dsimp only [polyDecFromPbV5Spec]
        ipm have ⟨pure _v0, pure _v1, pure _v2, pure _v3, pure _v4, pure _hrets,
          pure pa2, pure sa2, pure hpa2, hdecOut, h904_40, hheap⟩ from hyp _hPost
        subst _hrets
        dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
        v5_step_one
        v5_reclaim [ha1] => ha1u
        have hpa2_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbPhysNeed, optDecPhys, optCallAuthPhys, hau] at hneedP hpa1 hpa2 ⊢ <;> omega
        have hsa2_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbSlotsNeed, optDecSlots, optCallAuthSlots, hau] at hneedS hpa1 hpa2 ⊢ <;> omega
        cases decRes with
        | error errP =>
          dsimp only [PolyDecoderFromPbOutOwn]
          ipm have [pure _hb400, [hneg1, [herrB, herrRest]]] from hyp hdecOut
          dsimp only [ptsToU64, AtomSep.ptsToU8]
          v5_auto_steps; v5_br_t
          have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
              hdec, hdecOk, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc_c, huc_res,
              decoderFromPbStateDecode, spqrPolyApi, hdecRes, StatesResult.ofPanic, Except.mapError,
              Bind.bind, Except.bind, Functor.map, Except.map]
          ipm goal apply by (arm4_err_354 c uc up _
            (BitVec.zeroExtend 64 ((readSlice (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) 0 1).headD 0#8))
            (BitVec.ofNat 64 uc.dk.length) pa2 sa2 ⟨herr_pb, hpa2_ok, hsa2_ok⟩)
          ipm have hucDropB consuming [hucLive] by up.reclaimHeaps
          ipm update hucDrop from hyp hucDropB
          v5_reclaim [hg0 h40u hg56 h64u] => hg0_72
          v5_reclaim [hg224 h240u hg248 h904_40 hg944 hneg1 herrB herrRest hg2296] => hg224_all
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          ipm update intro; dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!
        | ok dec =>
          ipm have ⟨pure cap0, pure mid376, pure wDone, pure hdecP, hcap0P, hmidP, hptsP, hdoneP, hcore⟩
            consuming [hdecOut] by (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec)
          rcases hdecP with ⟨hcap0_63, hmid_len, hwDone⟩; dsimp only [ptsToU64]
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          v5_auto_steps
          v5_br_false (v5_add1_ne_zero hcap0_63)
          have hm := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid_len
          dsimp only [ptsToU64] at hm
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm
          ipm have hdec400 consuming [hcap0P, hmidP, hptsP, hdoneP] by hm
          have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
              .ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec }) := by
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
              hdec, hdecOk, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc_c, huc_res,
              decoderFromPbStateDecode, spqrPolyApi, hdecRes, StatesResult.ofPanic, Except.mapError,
              Bind.bind, Except.bind, Functor.map, Except.map]
          rw [show (readSlice (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) 0 1).headD 0#8 =
            (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8 by unfold readSlice leBytes64; rfl]
          ipm goal apply by (arm4_ok_108 c uc up dec cap0 mid376 wDone _ _ _ pa2 sa2 hres_pb hmid_len hwDone
            (reassemble_u64_1_4_2_1_v2 _) hpa2_ok hsa2_ok)
          v5_reclaim [hg248 h904_40 hg944] => hg248_all
          ipm update intro; dsimp only [StatesV5Ctx.base, W0, Q0, U0, P0]; ipm frame!

end Arm4

private theorem wp_arm4_ekSentCt1Received {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrV5Fn)
    (v : V1State.Chunked.EkSentCt1Received) (tail72 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.ekSentCt1Received v))
    (htl72 : tail72.length = 72) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToU64 c.pbPtr .full 0x8000000000000004#64 ∗
      ChunkedEkSentCt1ReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0x98#64) .full tail72 ∗
      m.Heap c.physAvail c.slotsAvail ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 8 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1280#64)] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpb0P, [hchunk, [hpbHiP, [hheap, [ha0, ha1]]]]]]]]
  dsimp only [ChunkedEkSentCt1ReceivedPBOwn, ptsToU64]
  ipm have [pure _hchunkB, [hucOwn, hdecOwn]] from hyp hchunk
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have ⟨pure dCap, pure dSrc32, pure hd32P, hdCapP, hdSrcP, hdecH⟩ consuming [hdecOwn] by
    (unpack_optPolyDecPB m.Block (c.pbPtr + 0x70#64) v.receivingCt2)
  have hd32 : dSrc32.length = 32 := hd32P.2
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have ⟨pure uc104, pure ucHeap, pure hucP, huc104P, hucH⟩ consuming [hucOwn] by
    (arm4_flatten_uc c v)
  rcases hucP with ⟨h104, hucSpec⟩
  set d40 := leBytes64 dCap ++ dSrc32
  have hd40_len : d40.length = 40 := by simp [d40, hd32]
  have hd40_m : (ptsTo (c.pbPtr + 0x70#64) .full (leBytes64 dCap) ∗
      ptsTo (c.pbPtr + 0x78#64) .full dSrc32) = ptsTo (c.pbPtr + 0x70#64) .full d40 :=
    merge_pts_off (base := c.pbPtr) (o1 := 0x70) (o2 := 0x78) (n1 := 8) (n2 := 32)
      (leBytes64 dCap) dSrc32 (leBytes64_length _) hd32
  dsimp only [ptsToU64]
  ipm have hd40P consuming [hdCapP, hdSrcP] by (Entails.of_eq hd40_m)
  v5_enter
  v5_reclaim [hpb0P] => hpb0
  v5_reclaim [hpbHiP] => hpbHi
  v5_auto_steps
  have hrd0 : word64OfBytesLE (readSlice d40 0 8) 0 = dCap := word64_readSlice_0_leBytes64 dCap dSrc32
  have hrd (o n : Nat) (ho : o + n ≤ 32) : readSlice d40 (8 + o) n = readSlice dSrc32 o n := by
    dsimp only [d40]; rw [readSlice_append_right (by simp), leBytes64_length, show 8 + o - 8 = o by omega]
  rw [hrd0, hrd 0 8 (by decide), hrd 8 8 (by decide), hrd 16 8 (by decide), hrd 24 8 (by decide)]
  cases hdec_c : v.receivingCt2 with
  | none =>
    dsimp only [OptDecHeap, hdec_c]; ipm have pure hdNone from hyp hdecH; rw [hdNone]; v5_br_t
    ipm goal apply by (arm4_b104_check c v uc104 dSrc32 vecNoneNicheWord ucHeap hpb h104 hd32 hucSpec (by simp [hdec_c]))
    ipm frame [hctx, h8, hsretU, hpb0, huc104P, hheap, hucH, ha0, ha1]
    ipm goal split left [hd40P, hpbHi]
    · v5_reclaim [hd40P hpbHi] => hpb70
      exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
    · rw [hdec_c]; dsimp only [OptDecHeap]; ipm goal pure; rfl
  | some d =>
    ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
      (unpack_optDecHeap_some m d dCap dSrc32)
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8_base, hd16, ht25⟩
    v5_br_false (v5_add1_ne_zero (by omega))
    v5_auto_ops
    have hpts_ld : word32OfBytesLE (readSlice d40 24 4) 0 = d.ptsNeeded := by
      rw [hrd 16 4 (by decide), hd16]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 d.ptsNeeded
    by_cases h50 : d.ptsNeeded = 0x50#32
    · rw [hpts_ld, h50]; v5_br_t
      ipm have hdecO consuming [hnest] by (v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25)
      ipm goal apply by (arm4_b104_check c v uc104 dSrc32 (BitVec.ofNat 64 capD) ucHeap hpb h104 hd32 hucSpec
        (by simp [hdec_c, h50]))
      rw [hdec_c]; ipm frame [hctx, h8, hsretU, hpb0, huc104P, hheap, hucH, hdecO, ha0, ha1]
      v5_reclaim [hd40P hpbHi] => hpb70
      exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
    · rw [hpts_ld]
      have hne50 : (d.ptsNeeded == 0x50#32) = false := by simp [beq_eq_false_iff_ne, h50]
      v5_br_false hne50
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .msgDecode) := by
        have h50_nat : d.ptsNeeded.toNat ≠ 80 := fun h => h50 (BitVec.eq_of_toNat_eq h)
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
          hdec_c, h50_nat, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE,
          Bind.bind, Except.bind, Functor.map, Except.map]
      have hB20 : ∀ (x22' x24' : BitVec 64),
          (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
            m.Heap c.physAvail c.slotsAvail ∗
            (|==> ptsToUninit c.pbPtr 0xe0) ∗ ptsToUninit c.a0 2312 ∗
            ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0)) ∗
            IteNestedBuf m bufD d.pts capD) ⊢
          SWP c 20 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
            .int .w64 x22', .int .w64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
            .int .w64 x24', .int .w64 (BitVec.ofNat 64 capD)] := by
        intro x22' x24'
        ipm enter as [pers hctx, [h8, [hsretU, [hheap, [hpbAllB, [ha0, [ha1, hnest]]]]]]]
        v5_step_jmp
        rw [hd0, hd8_base]
        have hpackMD : Arm4ErrPack c.sretPtr x22' x24' 2#64 .msgDecode emp := by
          dsimp only [Arm4ErrPack]
          ipm enter as [a, [b, [e, hEmp]]]
          ipm have pure _ consuming [hEmp] by (Entails.of_eq AtomSep.pure_true.symm)
          ipm goal apply by (pack_err_3u64_md_p c.sretPtr 2#64 x22' x24' c.hsret rfl); ipm frame!
        ipm goal apply by (arm4_drop_pts_174 c d capD bufD x22' x24' 2#64 .msgDecode emp
          c.physAvail c.slotsAvail ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ hleD hc59 hneD hpackMD)
        ipm frame [hctx, h8, hsretU, hheap, hnest]
        ipm update hpbAll from hyp hpbAllB
        v5_reclaim [ha1] => ha1u
        ipm update intro; ipm frame!
      v5_auto_ops
      dsimp only [Arm4UcSpec] at hucSpec
      cases huc_c : v.uc with
      | none =>
        simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; v5_br_t
        ipm goal apply by (hB20 _ _)
        ipm frame [hctx, h8, hsretU, hheap, ha0, ha1, hnest]
        v5_reclaim [hpb0 huc104P hd40P hpbHi] => hpbAll
        exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
      | some u =>
        simp only [huc_c] at hucSpec
        rcases hucSpec with ⟨cDk, cCt, bDk, bCt, vdk, vct, hw0, hw8, hw24, hw32, _, hauSpec⟩
        rw [hw0]; v5_br_false (v5_add1_ne_zero vdk.hc63); rw [← hw0]
        v5_auto_ops
        have hB16 : ∀ (x24' : BitVec 64),
            (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
              m.Heap c.physAvail c.slotsAvail ∗
              (|==> ptsToUninit c.pbPtr 0xe0) ∗ ptsToUninit c.a0 2312 ∗
              ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0)) ∗
              IteNestedBuf m bufD d.pts capD ∗ IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt) ⊢
            SWP c 16 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
              .int .w64 bDk, .int .w64 (BitVec.ofNat 64 cCt), .int .w64 (BitVec.ofNat 64 cDk),
              .int .w64 bCt, .int .w64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
              .int .w64 x24', .int .w64 (BitVec.ofNat 64 capD)] := by
          intro x24'
          ipm enter as [pers hctx, [h8, [hsretU, [hheap, [hpbAllB, [ha0, [ha1, [hnest, [hdk, hct]]]]]]]]]
          have hB18 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
              m.Heap c.physAvail c.slotsAvail ∗
              (|==> ptsToUninit c.pbPtr 0xe0) ∗ ptsToUninit c.a0 2312 ∗
              ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0)) ∗
              IteNestedBuf m bufD d.pts capD ∗ IteBuf m bCt u.ct1 cCt) ⊢
              SWP c 18 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
                .int .w64 (BitVec.ofNat 64 cCt), .int .w64 bCt,
                .int .w64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
                .int .w64 x24', .int .w64 (BitVec.ofNat 64 capD)] := by
            ipm enter as [pers hctx, [h8, [hsretU, [hheap, [hpbAllB, [ha0, [ha1, [hnest, hct]]]]]]]]
            v5_auto_ops
            v5_opt_dealloc_ite m, bCt, u.ct1, cCt, vct, c.physAvail, c.slotsAvail, hct, hheap => (
              ipm goal apply by (hB20 _ _); ipm frame!)
          v5_auto_ops
          v5_opt_dealloc_ite m, bDk, u.dk, cDk, vdk, c.physAvail, c.slotsAvail, hdk, hheap => (
            ipm goal apply by hB18; ipm frame!)
        cases hau : u.auth with
        | none =>
          simp only [hau] at hauSpec; rcases hauSpec with ⟨hw48, rfl⟩; rw [hw48]; v5_br_t
          rw [hw0, hw8, hw24, hw32]
          ipm have [hdk, hct] from hyp hucH
          ipm goal apply by (hB16 _)
          ipm frame [hctx, h8, hsretU, hheap, ha0, ha1, hnest, hdk, hct]
          v5_reclaim [hpb0 huc104P hd40P hpbHi] => hpbAll
          exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
        | some a =>
          simp only [hau] at hauSpec
          rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw48, hw56, hw72, hw80, rfl⟩
          rw [hw48]; v5_br_false (v5_add1_ne_zero vrk.hc63); rw [← hw48]
          v5_auto_ops
          rw [hw0, hw8, hw24, hw32, hw48, hw56, hw72, hw80]
          ipm have [[hrk, hmk], [hdk, hct]] from hyp hucH
          have hB14 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
              m.Heap c.physAvail c.slotsAvail ∗
              (|==> ptsToUninit c.pbPtr 0xe0) ∗ ptsToUninit c.a0 2312 ∗
              ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0)) ∗
              IteNestedBuf m bufD d.pts capD ∗ IteBuf m bMk a.macKey cMk ∗
              IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt) ⊢
              SWP c 14 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
                .int .w64 bDk, .int .w64 (BitVec.ofNat 64 cCt),
                .int .w64 (BitVec.ofNat 64 cDk), .int .w64 bCt,
                .int .w64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
                .int .w64 bMk, .int .w64 (BitVec.ofNat 64 capD), .int .w64 (BitVec.ofNat 64 cMk)] := by
            ipm enter as [pers hctx, [h8, [hsretU, [hheap, [hpbAllB, [ha0, [ha1, [hnest, [hmk, [hdk, hct]]]]]]]]]]
            v5_auto_ops
            v5_opt_dealloc_ite m, bMk, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail, hmk, hheap => (
              ipm goal apply by (hB16 _); ipm frame!)
          v5_opt_dealloc_ite m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hrk, hheap => (
            ipm goal apply by hB14
            ipm frame [hctx, h8, hsretU, hheap, ha0, ha1, hnest, hmk, hdk, hct]
            v5_reclaim [hpb0 huc104P hd40P hpbHi] => hpbAll
            exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp]))

/-- Top-level ProofLib V5 theorem for Arm 4 (`EkSentCt1Received`). -/
public theorem states_from_pb_arm4_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.EkSentCt1Received)
    (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hpb : pb.innerState = some (.ekSentCt1Received v)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  have hro : ctx ⊢ AtomSep.ObjLink.RODataAtomLoaded StatesFromPbBase.statesFromPbJtAtom pl :=
    hctx.trans ((AtomSep.sepConj_elim_right _ _).trans
      ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_right _ _)))
  refine spqr_v5_run m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx
    fun c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hpbEq => ?_
  have hpb' : c.pb.innerState = some (.ekSentCt1Received v) := hpbEq ▸ hpb
  dsimp only [V1StatePBOwn]; rw [hpb']
  ipm enter as [pers hc, h8, ha0, ha1, hsret, ⟨pure tail72, pure htp, htag, hchunk, htail⟩, hheap]
  have htl72 : tail72.length = 72 := htp.2
  ipm goal apply by (wp_entry_b0_to_b2 c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 0x8000000000000004#64
    (ctx ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ChunkedEkSentCt1ReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0x98#64) .full tail72 ∗ m.Heap c.physAvail c.slotsAvail)
    (by decide) ?_)
  · ipm goal split left [h8]; · ipm goal exact h8
    ipm goal split left [htag]; · ipm goal exact htag
    ipm goal split left []; · ipm goal exact hc
    ipm frame!
  · ipm enter as [h8, htag, [pers hc2, [ha0, [ha1, [hsret, [hchunk, [htail, hheap]]]]]]]
    ipm goal apply by (wp_entry_b2_arm c hro x1 x2 x3 x4 x5 x6 v3 v4 4 (by decide) 8 _
      (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToU64 c.pbPtr .full 0x8000000000000004#64 ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ChunkedEkSentCt1ReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
        ptsTo (c.pbPtr + 0x98#64) .full tail72 ∗ m.Heap c.physAvail c.slotsAvail)
      ⟨rfl, rfl⟩ ?_)
    · ipm goal split left []; · ipm goal exact hc2
      ipm frame!
    · ipm enter as [pers hc3, [h8, [hpb0, [ha0, [ha1, [hsret, [hchunk, [htail, hheap]]]]]]]]
      ipm goal apply by (wp_arm4_ekSentCt1Received c v tail72 hpb' htl72)
      ipm frame!

/-! ## 2. Arm 6: `HeaderReceived` (`B63`, 58 blocks) -/

section Arm6

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrV5Fn)

private abbrev Arm6ErrPack (sretPtr x25 x28 : BitVec 64) (err : Error) : Prop :=
  ∀ wf8, (ptsTo (sretPtr + 8#64) .full (leBytes64 x25) ∗
    ptsTo (sretPtr + 16#64) .full (leBytes64 wf8) ∗
    ptsTo (sretPtr + 24#64) .full (leBytes64 x28)) ⊢ SpqrErrorOwn (sretPtr + 8#64) .full err

private abbrev Arm6UcSpec (m : MallocngIface onExit pl) (v : V1State.Chunked.HeaderReceived)
    (u80 : List (BitVec 8)) (ucHeap : SepProp) : Prop :=
  match v.uc with
  | none => word64OfBytesLE (readSlice u80 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
  | some u => ∃ (cHdr : Nat) (bHdr : BitVec 64),
      VecProps bHdr u.hdr cHdr ∧
      word64OfBytesLE (readSlice u80 0 8) 0 = BitVec.ofNat 64 cHdr ∧
      word64OfBytesLE (readSlice u80 8 8) 0 = bHdr ∧
      word64OfBytesLE (readSlice u80 16 8) 0 = BitVec.ofNat 64 u.hdr.length ∧
      word64OfBytesLE (readSlice u80 72 8) 0 = u.epoch ∧
      (match u.auth with
       | none => word64OfBytesLE (readSlice u80 24 8) 0 = vecNoneNicheWord ∧
           ucHeap = IteBuf m bHdr u.hdr cHdr
       | some a => ∃ (cRk cMk : Nat) (bRk bMk : BitVec 64),
           VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
           word64OfBytesLE (readSlice u80 24 8) 0 = BitVec.ofNat 64 cRk ∧
           word64OfBytesLE (readSlice u80 32 8) 0 = bRk ∧
           word64OfBytesLE (readSlice u80 40 8) 0 = BitVec.ofNat 64 a.rootKey.length ∧
           word64OfBytesLE (readSlice u80 48 8) 0 = BitVec.ofNat 64 cMk ∧
           word64OfBytesLE (readSlice u80 56 8) 0 = bMk ∧
           word64OfBytesLE (readSlice u80 64 8) 0 = BitVec.ofNat 64 a.macKey.length ∧
           ucHeap = (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
             IteBuf m bHdr u.hdr cHdr))

private theorem arm6_flatten_uc (v : V1State.Chunked.HeaderReceived) :
    OptUnchunkedHeaderReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ u80 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜u80.length = 80 ∧ Arm6UcSpec m v u80 ucHeap⌝ ∗ ptsTo (c.pbPtr + 8#64) .full u80 ∗ ucHeap := by
  cases huc : v.uc with
  | none =>
    dsimp only [OptUnchunkedHeaderReceivedPBOwn]
    ipm enter as ⟨pure t72, pure ht, hn, htP⟩
    ipm goal exists (leBytes64 vecNoneNicheWord ++ t72)
    ipm goal exists emp
    ipm goal split left []
    · ipm goal pure; dsimp only [Arm6UcSpec]; simp only [huc]
      exact ⟨by simp [ht.2], word64_readSlice_0_leBytes64 _ _, trivial⟩
    · have hm := merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 72)
        (leBytes64 vecNoneNicheWord) t72 (leBytes64_length _) ht.2
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hm ⊢
      ipm have hall consuming [hn, htP] by (Entails.of_eq hm)
      ipm frame!
  | some u =>
    dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]
    ipm enter as [pure _huB, [hhdr, [hauth, hepoch]]]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at *
    ipm have ⟨pure hdr24, pure cHdr, pure bHdr, pure hhP, hhdrP, hhdrB⟩ consuming [hhdr] by
      (v2_flatten_byteVec24 m (c.pbPtr + 8#64) u.hdr)
    ipm have ⟨pure a48, pure aH, pure haP, haP, haB⟩ consuming [hauth] by
      (v2_flatten_optAuth48 m (c.pbPtr + 32#64) u.auth)
    rcases hhP with ⟨hhdr24, vhdr, _, hh0, hh8, hh16⟩; rcases haP with ⟨ha48, haSpec⟩
    set u80 := hdr24 ++ a48 ++ leBytes64 u.epoch
    have hu80 : u80.length = 80 := by simp [u80, hhdr24, ha48]
    have hmerg : (ptsTo (c.pbPtr + 8#64) .full hdr24 ∗ ptsTo (c.pbPtr + 32#64) .full a48 ∗
        ptsTo (c.pbPtr + 80#64) .full (leBytes64 u.epoch)) = ptsTo (c.pbPtr + 8#64) .full u80 := by
      rw [merge_pts_off (base := c.pbPtr) (o1 := 32) (o2 := 80) (n1 := 48) (n2 := 8)
            a48 _ ha48 (leBytes64_length _),
          merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 56)
            hdr24 _ hhdr24 (by simp [ha48])]
      simp only [u80, List.append_assoc]
    have hh_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice u80 o 8 = readSlice hdr24 o 8 := by
      dsimp only [u80]; rw [List.append_assoc, readSlice_append_left (by omega)]
    have ha_r (o : Nat) (ho : o + 8 ≤ 48) : readSlice u80 (24 + o) 8 = readSlice a48 o 8 := by
      dsimp only [u80]
      rw [readSlice_append_left (by simp [hhdr24, ha48]; omega), readSlice_append_right (by omega),
        hhdr24, show 24 + o - 24 = o by omega]
    have hep : word64OfBytesLE (readSlice u80 72 8) 0 = u.epoch := by
      dsimp only [u80]
      rw [word64_readSlice_append_right (by simp [hhdr24, ha48]),
        show (hdr24 ++ a48).length = 72 by simp [hhdr24, ha48], Nat.sub_self]
      exact word64_readSlice_leBytes64_exact _
    ipm have hall consuming [hhdrP, haP, hepoch] by (Entails.of_eq hmerg)
    cases hau : u.auth with
    | none =>
      simp only [OptAuthFlatSpec, hau] at haSpec; rcases haSpec with ⟨hw24, rfl⟩
      ipm goal exists u80; ipm goal exists (IteBuf m bHdr u.hdr cHdr); ipm goal split left []
      · ipm goal pure; dsimp only [Arm6UcSpec]; simp only [huc, hau]
        exact ⟨hu80, cHdr, bHdr, vhdr, by rw [hh_r 0 (by decide)]; exact hh0,
          by rw [hh_r 8 (by decide)]; exact hh8, by rw [hh_r 16 (by decide)]; exact hh16, hep,
          by rw [ha_r 0 (by decide)]; exact hw24, rfl⟩
      · ipm frame!
    | some a =>
      simp only [OptAuthFlatSpec, hau] at haSpec
      rcases haSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hr0, hr8, hr16, hm24, hm32, hm40, rfl⟩
      ipm goal exists u80
      ipm goal exists (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bHdr u.hdr cHdr)
      ipm goal split left []
      · ipm goal pure; dsimp only [Arm6UcSpec]; simp only [huc, hau]
        refine ⟨hu80, cHdr, bHdr, vhdr, by rw [hh_r 0 (by decide)]; exact hh0,
          by rw [hh_r 8 (by decide)]; exact hh8, by rw [hh_r 16 (by decide)]; exact hh16, hep,
          cRk, cMk, bRk, bMk, vrk, vmk,
          by rw [ha_r 0 (by decide)]; exact hr0, by rw [ha_r 8 (by decide)]; exact hr8,
          by rw [ha_r 16 (by decide)]; exact hr16, by rw [ha_r 24 (by decide)]; exact hm24,
          by rw [ha_r 32 (by decide)]; exact hm32, by rw [ha_r 40 (by decide)]; exact hm40, rfl⟩
      · ipm frame!

private theorem arm6_err_440_uninit (x25 x28 : BitVec 64) (err : Error) (pa sa : Nat)
    (he : c.errOk err pa sa) (hpack : Arm6ErrPack c.sretPtr x25 x28 err) :
    (|==> (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8)) ⊢
      SWP c 440 [.int .w64 c.sretPtr, .int .w64 x25, .int .w64 x28] := by
  ipm enter as hB
  v5_enter
  ipm update [[pers hctx, [h8, [hsretU, [hpb, hheap]]]], [ha0, ha1]] from hyp hB
  ipm have [hs0, [hs8, [hs16, [hs24, ⟨pure tail, pure htail, hsTail⟩]]]] consuming [hsretU] by
    (v5_bupd_sret_err c.sretPtr c.pb err he.1)
  v5_split_u ha0, c.a0, [240, 8, 2064] => [hg0, [h240u, hg248]]
  ipm update ⟨pure bs8, pure hbs8, h240⟩ from hyp h240u
  v5_auto_steps
  v5_reclaim [hg0 h240 hg248] => ha0
  v5_jump_fast
  ipm have herrO consuming [hs8, hs16, hs24] by (hpack (word64OfBytesLE bs8 0))
  ipm goal apply by (wp_err_441 c err tail pa sa he.1 htail he.2.1 he.2.2)
  ipm frame!

private theorem arm6_drop_pts_435 (cap : Nat) (bufPtr x25 x28 : BitVec 64)
    (pa sa : Nat) (v : List (BitVec 8)) (vs' : List (List (BitVec 8))) (base : BitVec 64) (R : SepProp)
    (hlen : (v :: vs').length * 24 < 2 ^ 64)
    (hExit : ((|==> ptsToUninit base ((v :: vs').length * 24)) ∗ m.Heap pa sa ∗ R) ⊢
      SWP c 438 [.int .w64 c.sretPtr, .int .w64 x25, .int .w64 x28,
        .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 cap)])
    (hNext : vs' ≠ [] →
      (SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗ m.Heap pa sa ∗ ((|==> ptsToUninit base 24) ∗ R)) ⊢
      SWP c 436 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 vs'.length), .int .w64 x25,
        .int .w64 x28, .int .w64 ((base + 24#64) + 8#64), .int .w64 bufPtr,
        .int .w64 (BitVec.ofNat 64 cap)]) :
    ((|==> ptsToUninit base 24) ∗ m.Heap pa sa ∗
      SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗ R) ⊢
      SWP c 435 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 (vs'.length + 1)), .int .w64 x25,
        .int .w64 x28, .int .w64 (base + 8#64), .int .w64 bufPtr,
        .int .w64 (BitVec.ofNat 64 cap)] := by
  ipm enter as [h24B, [hheap, [hrest, hR]]]
  v5_auto_ops
  cases vs' with
  | nil =>
    dsimp only [SpqrByteVecSliceOwn]
    rw [show ([v] : List (List (BitVec 8))).length * 24 = 24 from rfl] at hExit
    ipm have pure _hEmp consuming [hrest] by (Entails.of_eq (AtomSep.pure_true).symm)
    v5_br_t
    ipm goal apply by hExit
    ipm frame!
  | cons v2 vs'' =>
    have hne1 : (BitVec.ofNat 64 ((v2 :: vs'').length + 1) == 1#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, List.length_cons] at this
      simp only [List.length_cons] at hlen; omega
    v5_br_false hne1
    have hsub : BitVec.ofNat 64 ((v2 :: vs'').length + 1) - { toFin := ⟨1, by decide⟩ } =
        BitVec.ofNat 64 (v2 :: vs'').length := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofFin, List.length_cons] at hlen ⊢
      omega
    have hstepAddr : (base + 8#64) + { toFin := ⟨24, by decide⟩ } = (base + 24#64) + 8#64 := by
      change (base + 8#64) + 24#64 = (base + 24#64) + 8#64
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm 8#64 24#64]
    rw [hsub, hstepAddr]
    ipm goal apply by (hNext (by simp))
    ipm frame!

private theorem arm6_drop_pts_436 (cap : Nat) (bufPtr x25 x28 : BitVec 64)
    (pa sa : Nat) (vs : List (List (BitVec 8))) (base : BitVec 64) (R : SepProp)
    (hvs : vs ≠ []) (hlen : vs.length * 24 < 2 ^ 64)
    (hExit : ((|==> ptsToUninit base (vs.length * 24)) ∗ m.Heap pa sa ∗ R) ⊢
      SWP c 438 [.int .w64 c.sretPtr, .int .w64 x25, .int .w64 x28,
        .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 cap)]) :
    (SpqrByteVecSliceOwn m.Block base .full vs ∗ m.Heap pa sa ∗ R) ⊢
      SWP c 436 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 vs.length), .int .w64 x25,
        .int .w64 x28, .int .w64 (base + 8#64), .int .w64 bufPtr,
        .int .w64 (BitVec.ofNat 64 cap)] := by
  induction vs generalizing base R with
  | nil => exact absurd rfl hvs
  | cons v vs' ih =>
    dsimp only [SpqrByteVecSliceOwn, List.length_cons]
    ipm enter as [[hv, hrest], [hheap, hR]]
    ipm have ⟨pure u24, pure cV, pure bV, pure hvP, hvPts, hvBuf⟩ consuming [hv] by
      (v2_flatten_byteVec24 m base v)
    rcases hvP with ⟨hu24_len, vp, hu24Eq, hc0, hb8, _⟩
    have hsp24 : ptsTo base .full u24 =
        (ptsTo base .full (leBytes64 (BitVec.ofNat 64 cV)) ∗
          ptsTo (base + 8#64) .full (leBytes64 bV) ∗
          ptsTo (base + 16#64) .full (leBytes64 (BitVec.ofNat 64 v.length))) := by
      rw [hu24Eq, ptsTo_append (by simp), ptsTo_append (by simp), List.length_append,
        leBytes64_length, leBytes64_length, sepConj_assoc]
    ipm have [hcapP, [hptrP, hlenP]] consuming [hvPts] by (Entails.of_eq hsp24)
    have hNext : vs' ≠ [] →
        (SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗ m.Heap pa sa ∗ ((|==> ptsToUninit base 24) ∗ R)) ⊢
        SWP c 436 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 vs'.length), .int .w64 x25,
          .int .w64 x28, .int .w64 ((base + 24#64) + 8#64), .int .w64 bufPtr,
          .int .w64 (BitVec.ofNat 64 cap)] := by
      intro hne'
      apply ih (base + 24#64) ((|==> ptsToUninit base 24) ∗ R) hne' (by simp only [List.length_cons] at hlen; omega)
      ipm enter as [htailB, [hheap, [hheadB, hR]]]
      ipm goal apply by hExit
      ipm frame [hheap, hR]
      ipm update hhead from hyp hheadB
      ipm update htail from hyp htailB
      have hm : (ptsToUninit base 24 ∗ ptsToUninit (base + 24#64) (vs'.length * 24)) ⊢
          ptsToUninit base ((v :: vs').length * 24) := by
        apply Entails.of_eq
        rw [show (v :: vs').length * 24 = 24 + vs'.length * 24 by simp [List.length_cons]; omega,
          AtomSep.ptsToUninit_add (by simp only [List.length_cons] at hlen ⊢; omega)]
      ipm have hall consuming [hhead, htail] by hm
      ipm update intro; ipm goal exact hall
    v5_auto_ops
    v5_opt_dealloc_ite m, bV, v, cV, vp, pa, sa, hvBuf, hheap => (
      ipm goal apply by (arm6_drop_pts_435 c cap bufPtr x25 x28 pa sa v vs' base R hlen hExit hNext)
      ipm frame [hheap, hrest, hR]
      v5_reclaim [hcapP hptrP hlenP] => h24
      exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp]))

private theorem arm6_drop_pts_433 (d : PolynomialDecoder) (cap : Nat) (bufPtr x25 x28 : BitVec 64)
    (err : Error) (pa sa : Nat) (he : c.errOk err pa sa)
    (hle : d.pts.length ≤ cap) (hcap : cap < 2 ^ 59) (hne : bufPtr ≠ 0#64)
    (hpack : Arm6ErrPack c.sretPtr x25 x28 err) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗ m.Heap pa sa ∗
      IteNestedBuf m bufPtr d.pts cap ∗
      (|==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8))) ⊢
      SWP c 433 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 d.pts.length),
        .int .w64 x25, .int .w64 x28, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 cap)] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hheap, [hbuf, hdead]]]]]
  have h438 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      m.Heap pa sa ∗ (|==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8)) ∗
      (if cap = 0 then emp else (|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24))) ⊢
      SWP c 438 [.int .w64 c.sretPtr, .int .w64 x25, .int .w64 x28,
        .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 cap)] := by
    ipm enter as [pers hctx, [h8, [hsretU, [hheap, [hdead, hbuf]]]]]
    v5_auto_ops
    by_cases hc0 : cap = 0
    · simp only [hc0, ↓reduceIte]
      ipm have pure _hEmp consuming [hbuf] by (Entails.of_eq (AtomSep.pure_true).symm)
      v5_br_t
      ipm goal apply by (arm6_err_440_uninit c x25 x28 err pa sa he hpack)
      ipm update [hpb, [ha0, ha1]] from hyp hdead
      ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
    · simp only [hc0, ↓reduceIte]
      ipm have [huB, hblk] from hyp hbuf
      v5_br_false (ofNat64_beq_zero_false (by omega) hc0)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := StatesFromPbV2Defs.deallocV5Spec m bufPtr (cap * 24) pa sa) ⟨bufPtr, cap * 24, pa, sa, rfl⟩)
      ipm goal split left [huB, hblk, hheap]
      · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64,
          ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
        ipm update hu from hyp huB
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, hne⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [StatesFromPbV2Defs.deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      ipm goal apply by (arm6_err_440_uninit c x25 x28 err pa sa he hpack)
      ipm update [hpb, [ha0, ha1]] from hyp hdead
      ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
  v5_auto_ops
  by_cases hlen0 : d.pts.length = 0
  · v5_br_true (ofNat64_beq_zero_true hlen0)
    have hflat : IteNestedBuf m bufPtr d.pts cap ⊢
        (if cap = 0 then emp else (|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24)) := by
      dsimp only [IteNestedBuf, StatesFromPbReloc.NestedVecHeap]
      by_cases hc0 : cap = 0
      · simp only [hc0, ↓reduceIte]; ipm enter as [pure _, hbody]; ipm goal exact hbody
      · simp only [hc0, ↓reduceIte]
        have hnil : d.pts = [] := List.eq_nil_of_length_eq_zero hlen0
        rw [hnil]; dsimp only [SpqrByteVecSliceOwn]
        simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
        ipm enter as [pure _, [_, [hu, hblk]]]
        ipm goal split left [hu]
        · ipm update intro; ipm goal exact hu
        · ipm goal exact hblk
    ipm have hbufU consuming [hbuf] by hflat
    ipm goal apply by h438; ipm frame!
  · v5_br_false (ofNat64_beq_zero_false (by omega) hlen0)
    have hcNe : cap ≠ 0 := by omega
    have hopen : IteNestedBuf m bufPtr d.pts cap ⊢
        (SpqrByteVecSliceOwn m.Block bufPtr .full d.pts ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (d.pts.length * 24)) ((cap - d.pts.length) * 24) ∗
          m.Block bufPtr (cap * 24)) := by
      dsimp only [IteNestedBuf, StatesFromPbReloc.NestedVecHeap]
      simp only [hcNe, ↓reduceIte]; ipm enter as [pure _, hbody]; ipm goal exact hbody
    ipm have [hslice, [hremU, hblk]] consuming [hbuf] by hopen
    v5_step_jmp
    ipm goal apply by (arm6_drop_pts_436 c cap bufPtr x25 x28 pa sa d.pts bufPtr
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        (|==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8)) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (d.pts.length * 24)) ((cap - d.pts.length) * 24) ∗
        m.Block bufPtr (cap * 24))
      (fun h => hlen0 (by simp [h])) (by omega) ?_)
    · ipm frame!
    · ipm enter as [husedB, [hheap, [pers hctx, [h8, [hsretU, [hdead, [hremU, hblk]]]]]]]
      ipm goal apply by h438
      ipm frame [hctx, h8, hsretU, hheap, hdead]
      simp only [hcNe, ↓reduceIte]
      ipm goal split left [husedB, hremU]
      · ipm update hused from hyp husedB
        have hm : (ptsToUninit bufPtr (d.pts.length * 24) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (d.pts.length * 24)) ((cap - d.pts.length) * 24)) ⊢
            ptsToUninit bufPtr (cap * 24) := by
          apply Entails.of_eq
          rw [show cap * 24 = d.pts.length * 24 + (cap - d.pts.length) * 24 by
            rw [Nat.sub_mul, Nat.add_sub_of_le (Nat.mul_le_mul_right 24 hle)],
            AtomSep.ptsToUninit_add (by omega)]
        ipm have hall consuming [hused, hremU] by hm
        ipm update intro; ipm goal exact hall
      · ipm goal exact hblk

private theorem arm6_err_432 (dCap dPtr dLen x25 x28 : BitVec 64)
    (optDec : Option PolynomialDecoder) (dSrc32 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (he : c.errOk err pa sa)
    (hdecSrc : match optDec with
      | none => True
      | some _ => dPtr = word64OfBytesLE (readSlice dSrc32 0 8) 0 ∧
          dLen = word64OfBytesLE (readSlice dSrc32 8 8) 0 ∧ dSrc32.length = 32)
    (hpack : Arm6ErrPack c.sretPtr x25 x28 err) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗ m.Heap pa sa ∗
      OptDecHeap m.Block optDec dCap dSrc32 ∗
      (|==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8))) ⊢
      SWP c 432 [.int .w64 c.sretPtr, .int .w64 dLen, .int .w64 x25, .int .w64 x28,
        .int .w64 dPtr, .int .w64 dCap] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hheap, [hdecH, hdead]]]]]
  v5_auto_ops
  cases optDec with
  | none =>
    dsimp only [OptDecHeap]; ipm have pure hdNone from hyp hdecH; rw [hdNone]; v5_br_t
    ipm goal apply by (arm6_err_440_uninit c x25 x28 err pa sa he hpack)
    ipm update [hpb, [ha0, ha1]] from hyp hdead
    ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
  | some d =>
    rcases hdecSrc with ⟨rfl, rfl, hd32⟩
    ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
      (unpack_optDecHeap_some m d dCap dSrc32)
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
    v5_br_false (v5_add1_ne_zero (by omega)); rw [hd0, hd8]
    ipm goal apply by (arm6_drop_pts_433 c d capD bufD x25 x28 err pa sa he hleD hc59 hneD hpack)
    ipm frame!

private theorem v5_bvInsertBits_8_56_trunc8 (x : BitVec 64) :
    (ProofLib.V4.bvInsertBits 8 56 0#64 x).truncate 8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    ProofLib.V4.bvInsertBits_getLsbD 8 56 _ _ (by omega : i < 64),
    show ¬(8 ≤ i ∧ i < 8 + 56) by omega, ↓reduceIte, BitVec.getLsbD_zero]

private theorem v5_bvInsertBits_8_56_reasm (x : BitVec 64) :
    ProofLib.V4.bvInsertBits 8 56 (BitVec.zeroExtend 64 (BitVec.truncate 32 x)) (x >>> 8) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ProofLib.V4.bvInsertBits_getLsbD 8 56 _ _ hi]
  by_cases h8 : i < 8
  · simp only [show ¬(8 ≤ i ∧ i < 8 + 56) by omega, ↓reduceIte]
    simp [BitVec.zeroExtend, BitVec.truncate, hi, show i < 32 by omega]
  · simp only [show 8 ≤ i ∧ i < 8 + 56 by omega]
    simp [show 8 + (i - 8) = i by omega]

private theorem arm6_err_445 (dstMk ptrHdr : BitVec 64) (mkBs hdrBs : List (BitVec 8))
    (capHdr : Nat) (pa sa : Nat) (he : c.errOk .stateDecode pa sa)
    (vhdr : VecProps ptrHdr hdrBs capHdr) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      (|==> ptsToUninit c.pbPtr 0xe0) ∗ m.Heap pa sa ∗
      (|==> ptsToUninit c.a0 144) ∗ W0 c.a0 144 ptrHdr ∗ U0 c.a0 152 16 ∗
      W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗ W0 c.a0 216 (BitVec.ofNat 64 capHdr) ∗
      (|==> ptsToUninit (c.a0 + 224#64) 2088) ∗ (|==> ptsToUninit c.a1 8) ∗
      ClonedVecBuf m dstMk mkBs ∗ IteBuf m ptrHdr hdrBs capHdr) ⊢
      SWP c 445 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 mkBs.length)] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpbB, [hheap, [hg0B, [h144, [hg152, [h168, [hg176,
    [h216, [hg224B, [ha1B, [hmkC, hhdrB]]]]]]]]]]]]]]
  dsimp only [W0, U0]
  have h447 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      (|==> ptsToUninit c.pbPtr 0xe0) ∗ m.Heap pa sa ∗
      (|==> ptsToUninit c.a0 144) ∗ ptsTo (c.a0 + 144#64) .full (leBytes64 ptrHdr) ∗
      (|==> ptsToUninit (c.a0 + 152#64) 64) ∗
      ptsTo (c.a0 + 216#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
      (|==> ptsToUninit (c.a0 + 224#64) 2088) ∗ (|==> ptsToUninit c.a1 8) ∗
      IteBuf m ptrHdr hdrBs capHdr) ⊢
      SWP c 447 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 mkBs.length)] := by
    ipm enter as [pers hctx, [h8, [hsretU, [hpbB, [hheap, [hg0B, [h144, [hg152B, [h216, [hg224B, [ha1B, hhdrB]]]]]]]]]]]
    v5_auto_ops
    have hpackS : Arm6ErrPack c.sretPtr 0#64 (BitVec.ofNat 64 mkBs.length) .stateDecode :=
      fun wf8 => pack_err_3u64_sd_p c.sretPtr 0#64 wf8 _ c.hsret rfl
    by_cases hc : capHdr = 0
    · ipm have pure _hTriv consuming [hhdrB] by
        ((show IteBuf m ptrHdr hdrBs capHdr ⊢ emp by
            dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true hc)
      v5_step_jmp
      ipm goal apply by (arm6_err_440_uninit c 0#64 _ .stateDecode pa sa he hpackS)
      ipm update hpb from hyp hpbB
      ipm update hg0 from hyp hg0B
      ipm update hg152 from hyp hg152B
      ipm update hg224 from hyp hg224B
      ipm update ha1 from hyp ha1B
      v5_reclaim [hg0 h144 hg152 h216 hg224] => ha0
      ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
    · v5_br_false (ofNat64_beq_zero_false vhdr.hc63 hc)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := StatesFromPbV2Defs.deallocV5Spec m ptrHdr capHdr pa sa) ⟨ptrHdr, capHdr, pa, sa, rfl⟩)
      ipm goal split left [hhdrB, hheap]
      · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64,
          ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
        have hite := iteBuf_to_uninit m ptrHdr hdrBs capHdr vhdr
        simp only [hc, ↓reduceIte] at hite
        ipm have hhdrD consuming [hhdrB] by hite
        ipm update [hu, hblk] from hyp hhdrD
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, vhdr.hne⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [StatesFromPbV2Defs.deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      ipm goal apply by (arm6_err_440_uninit c 0#64 _ .stateDecode pa sa he hpackS)
      ipm update hpb from hyp hpbB
      ipm update hg0 from hyp hg0B
      ipm update hg152 from hyp hg152B
      ipm update hg224 from hyp hg224B
      ipm update ha1 from hyp ha1B
      v5_reclaim [hg0 h144 hg152 h216 hg224] => ha0
      ipm update intro; dsimp only [StatesV5Ctx.base]; ipm frame!
  v5_auto_ops
  v5_opt_dealloc_cloned m, dstMk, mkBs, pa, sa, hmkC, hheap => (
    ipm goal apply by h447
    ipm frame [hctx, h8, hsretU, hpbB, hheap, hg0B, h144, h216, hg224B, ha1B, hhdrB]
    v5_reclaim [hg152 h168 hg176] => hg152_all
    exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp]))

private theorem arm6_ok_427 (ptrHdr dstRk dstMk : BitVec 64) (v4_in : BitVec 128)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.HeaderReceived) (capHdr : Nat)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.headerReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.mk
        { epoch := u.epoch, auth := Authenticator.fromPb a, hdr := u.hdr } dec)))
    (vhdr : VecProps ptrHdr u.hdr capHdr) (hmid : mid376.length = 376)
    (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (|==> (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m ptrHdr u.hdr capHdr ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 120 ∗ W0 c.a0 120 u.epoch ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 ptrHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 capHdr) ∗ U0 c.a0 224 16 ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 1648 ∗
      P0 c.a0 1896 (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
        leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) ∗
      U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8)) ⊢
      SWP c 427 [.int .w64 (BitVec.ofNat 64 cap0), .v128 v4_in, .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 (BitVec.ofNat 64 a.macKey.length),
        .int .w64 dstRk] := by
  ipm enter as hB
  v5_enter
  ipm update [[pers hctx, [h8, [hsretU, [hpb, hheap]]]], [hrkC, [hmkC, [hhdrB, [hcore,
    [hg0, [h120, [h128, [hg136, [h144, [hg152, [h168, [hg176, [h216, [hg224, [h240, [hg248,
    [hdec400, [hg2296, ha1]]]]]]]]]]]]]]]]]]] from hyp hB
  dsimp only [W0, U0, P0]
  rw [v5_sret_ok_eq c.sretPtr c.pb _ hres]
  v5_split_uo hg176, c.a0, 176, [4, 4, 8, 24] => [hg176a, [h180u, [h184u, hg192]]]
  v5_split_uo hg224, c.a0, 224, [8, 8] => [hg224a, h232u]
  ipm have [hs100u, [hg576, [hu250u, [h616u, [h632u, [h648u, [h664u, [h680u, [h696u, [h712u, [h728u,
    [h744u, [h760u, [h776u, [h792u, [h808u, [h824u, [h840u, [hg848, [h856u, [hu360mu, [h888u, hg904]]]]]]]]]]]]]]]]]]]]]]
    consuming [hg248] by (Entails.of_eq (arm46_split_248 c.a0))
  ipm update ⟨pure u360lo, pure hu360lo, h856⟩ from hyp h856u
  ipm update ⟨pure u360hi, pure hu360hi, h888⟩ from hyp h888u
  ipm update ⟨pure u360m, pure hu360m, hu360mP⟩ from hyp hu360mu
  ipm update ⟨pure u250, pure hu250, hu250P⟩ from hyp hu250u
  ipm update ⟨pure s100, pure hs100, hs100P⟩ from hyp hs100u
  generalize hbs400_def : (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
    leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) = bs400
  have hbs400 : bs400.length = 400 := by rw [← hbs400_def]; simp [hmid]
  v5_auto_steps; v5_jump_fast
  v5_step_jmp
  v5_reclaim [hg0 h120 h128 hg136 h144 hg152 h168 hg176a] => h0_180
  v5_split_u h0_180, c.a0, [140, 4, 16, 8, 12] => [hg0_140, [hb94u, [hg144, [hwa8u, hg168]]]]
  v5_split_uo hg192, c.a0, 192, [16, 8] => [hg192a, hwd8u]
  v5_reclaim [h216 hg224a] => hg216
  v5_reclaim [h240] => u240
  ipm update ⟨pure b94, pure hb94, hb94P⟩ from hyp hb94u
  ipm update ⟨pure wa8_bs, pure hwa8_len, hwa8P⟩ from hyp hwa8u
  ipm update ⟨pure wd8_bs, pure hwd8_len, hwd8P⟩ from hyp hwd8u
  ipm have hsplit400 consuming [hdec400, hg2296] by (v2_split_400_to_s770 c.a0 bs400 hbs400)
  ipm update [hs770P, hg1936_all] from hyp hsplit400
  have hrm : ∀ o n, o + n ≤ 376 → readSlice bs400 (8 + o) n = readSlice mid376 o n := fun o n h => by
    rw [← hbs400_def]; exact v2_dec400_readSlice_mid cap0 dec.ptsNeeded mid376 wDone hmid o n h
  have hrm_pts : readSlice bs400 384 8 = leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_pts cap0 dec.ptsNeeded mid376 wDone hmid
  have hrm_done : readSlice bs400 392 8 = leBytes64 wDone := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_done cap0 dec.ptsNeeded mid376 wDone hmid
  have hstg := arm46_stage_dec400 c.a0 bs400 u250 u360lo u360m u360hi 80
    hbs400 hu250 hu360lo hu360m hu360hi (Or.inr rfl)
  simp only [Nat.reduceAdd, Nat.reduceSub] at hstg
  ipm have ⟨pure s250, pure s360, pure hsP, hs250P, hs360P⟩ consuming
    [hu250P, h616u, h632u, h648u, h664u, h680u, h696u, h712u, h728u, h744u, h760u, h776u,
     h792u, h808u, h824u, h840u, h856, hu360mP, h888] by hstg
  rcases hsP with ⟨hs250_len, hd250, hs360_len, hr23, hr15⟩
  have hwa8_eq : leBytes64 (word64OfBytesLE wa8_bs 0) = wa8_bs :=
    (leBytes64_word64_exact wa8_bs hwa8_len).symm
  have hwd8_eq : leBytes64 (word64OfBytesLE wd8_bs 0) = wd8_bs :=
    (leBytes64_word64_exact wd8_bs hwd8_len).symm
  rw [← hwa8_eq, ← hwd8_eq]
  have hval64 : ∀ (v : Val), v.ty = .int .w64 → ∃ x : BitVec 64, v = .int .w64 x := by
    intro v hv; cases v with | int w x => cases hv; exact ⟨x, rfl⟩ | _ => cases hv
  rename_i v14 hv14
  obtain ⟨x14_v, hx14⟩ := hval64 v14 hv14
  obtain ⟨x17_v, hx17⟩ := hval64 _v ‹_›
  rw [hx14, hx17]
  dsimp only [BitVec.toNat]
  rw [show c.allocaBase 0 + 864#64 = c.a0 + 856#64 by dsimp [StatesV5Ctx.a0]; bv_omega,
    show c.allocaBase 0 + 592#64 = c.a0 + 584#64 by dsimp [StatesV5Ctx.a0]; bv_omega]
  ipm goal apply by (wp_ok_429 c
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE wa8_bs 0)
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 56 1).headD 0#8)))
    (word64OfBytesLE (readSlice bs400 360 8) 0) (word64OfBytesLE wd8_bs 0)
    (word64OfBytesLE (readSlice bs400 328 8) 0) s100 s250 s360 (bs400.take 40)
    (word64OfBytesLE (readSlice bs400 344 8) 0)
    (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m ptrHdr u.hdr capHdr ∗ PolyDecCoreHeap m.Block dec cap0 mid376) pa sa
    hb94 (v5_leBytes32_len _) hs100 hs250_len hs360_len (by simp [hbs400]) hpa hsa ?_)
  · dsimp only [V2OkStageOwn, V2OkStageGaps]
    ipm frame!
  · rw [hres]
    set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 56 1).headD 0#8))
    let rb0 : MachineRegs := { (default : MachineRegs) with
      x6 := BitVec.zeroExtend 64 ((readSlice bs400 8 1).headD 0#8)
      x28 := BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs400 9 4) 0) |||
        (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 (word16OfBytesLE (readSlice bs400 13 2) 0)) |||
          ((BitVec.zeroExtend 32 ((readSlice bs400 15 1).headD 0#8)) <<< 16)) <<< 32)
      x21 := BitVec.zeroExtend 64 ((readSlice bs400 32 1).headD 0#8)
      x4 := word64OfBytesLE (readSlice bs400 48 8) 0
      simd := { (default : SimdRegs) with v3 := word128OfBytesLE (readSlice bs400 16 16) 0 } }
    have hmid_eq : sretBytes060_190 rb0 bbc s250 s360 ++
        (leBytes64 (word64OfBytesLE (readSlice bs400 312 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 320 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 328 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 336 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 344 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 352 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 360 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 368 8) 0) ++
            leBytes64 (word64OfBytesLE (readSlice bs400 376 8) 0))))))))) = mid376 := by
      dsimp only [rb0, sretBytes060_190, sretBytes090_190, bbc]
      have hb1 (o : Nat) (ho : o < 376) :
          [(BitVec.zeroExtend 64 ((readSlice bs400 (8 + o) 1).headD 0#8)).truncate 8] =
            readSlice mid376 o 1 := by
        rw [v5_trunc8_zext64, hrm o 1 (by omega)]
        unfold readSlice
        cases hd : mid376.drop o with
        | nil => have := congrArg List.length hd; simp [hmid] at this; omega
        | cons _ _ => rfl
      have h0_8 : [(BitVec.zeroExtend 64 ((readSlice bs400 8 1).headD 0#8)).truncate 8] ++
          (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs400 9 4) 0) |||
            (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 (word16OfBytesLE (readSlice bs400 13 2) 0)) |||
              ((BitVec.zeroExtend 32 ((readSlice bs400 15 1).headD 0#8)) <<< 16)) <<< 32))).take 7 =
          readSlice mid376 0 8 := by
        rw [hb1 0 (by decide), v2_x28_take7_of_readSlice bs400 8 (by omega), hrm 1 7 (by decide),
          readSlice_adj_append mid376 0 1 7 (by omega)]
      have hv3_eq : leBytes128 (word128OfBytesLE (readSlice bs400 16 16) 0) = readSlice mid376 8 16 := by
        rw [hrm 8 16 (by decide), leBytes128_word128_readSlice16 mid376 8 (by omega)]
      have hbbc0 : [(leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 56 1).headD 0#8))).getD 0 0#8] =
          readSlice mid376 48 1 := by
        rw [v2_leBytes32_getD0_readSlice1 bs400 56 (by omega), hrm 48 1 (by decide)]
      have hw8 : ∀ o, o + 8 ≤ 376 →
          leBytes64 (word64OfBytesLE (readSlice bs400 (8 + o) 8) 0) = readSlice mid376 o 8 :=
        fun o ho => by rw [hrm o 8 ho, leBytes64_word64_readSlice8 mid376 o (by omega)]
      rw [hr23, hr15, hd250, hrm 49 23 (by decide), hrm 25 15 (by decide), hrm 72 232 (by decide),
        h0_8, hv3_eq, hb1 24 (by decide), hbbc0, hw8 40 (by decide),
        hw8 304 (by decide), hw8 312 (by decide), hw8 320 (by decide), hw8 328 (by decide),
        hw8 336 (by decide), hw8 344 (by decide), hw8 352 (by decide), hw8 360 (by decide),
        hw8 368 (by decide)]
      simp only [List.append_assoc]
      have cat (o k n : Nat) (ho : o + k + n ≤ 376 := by decide) :
          readSlice mid376 o k ++ readSlice mid376 (o + k) n = readSlice mid376 o (k + n) :=
        readSlice_adj_append mid376 o k n (by omega)
      rw [cat 360 8 8, cat 352 8 16, cat 344 8 24, cat 336 8 32, cat 328 8 40, cat 320 8 48,
        cat 312 8 56, cat 304 8 64, cat 72 232 72, cat 49 23 304, cat 48 1 327, cat 40 8 328,
        cat 25 15 336, cat 24 1 351, cat 8 16 352, cat 0 8 368]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]
    have hrk := pack_cloned_byteVec m (c.sretPtr + 8#64) dstRk a.rootKey (add_ofNat_bound c.hsret (by decide))
    have hmk := pack_cloned_byteVec m (c.sretPtr + 0x20#64) dstMk a.macKey (add_ofNat_bound c.hsret (by decide))
    have hhdr := pack_byteVec_hdr m (c.sretPtr + 0x38#64) u.hdr capHdr ptrHdr
      (add_ofNat_bound c.hsret (by decide)) vhdr.hle vhdr.hc63 vhdr.hne vhdr.hbnd
    let htail {x14 x17 v4} := pack_tail_1e8 c.sretPtr x14 (word64OfBytesLE wd8_bs 0) x17 v4
      (word64OfBytesLE wa8_bs 0) b94 s100 s250 (bs400.take 40) hs100 (by omega) (by simp [hbs400])
    have hm60 := merge_sret_060_190 c.sretPtr rb0 bbc s250 s360 hs250_len hs360_len
    dsimp only [rb0] at hm60
    have hlen60 := sretBytes060_190_len rb0 bbc s250 s360 hs250_len hs360_len
    have hm_mid : (ptsTo (c.sretPtr + 0x60#64) .full (sretBytes060_190 rb0 bbc s250 s360) ∗
        ptsToU64 (c.sretPtr + 0x190#64) .full (word64OfBytesLE (readSlice bs400 312 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x198#64) .full (word64OfBytesLE (readSlice bs400 320 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a0#64) .full (word64OfBytesLE (readSlice bs400 328 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a8#64) .full (word64OfBytesLE (readSlice bs400 336 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b0#64) .full (word64OfBytesLE (readSlice bs400 344 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b8#64) .full (word64OfBytesLE (readSlice bs400 352 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1c0#64) .full (word64OfBytesLE (readSlice bs400 360 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1c8#64) .full (word64OfBytesLE (readSlice bs400 368 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1d0#64) .full (word64OfBytesLE (readSlice bs400 376 8) 0)) =
        ptsTo ((c.sretPtr + 0x58#64) + 8#64) .full mid376 := by
      rw [← hmid_eq]; dsimp only [ptsToU64]
      rw [ptsTo_append (by simp [hlen60]), hlen60]
      iterate 8 rw [ptsTo_append (by simp), leBytes64_length]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have hdec_pack := pack_polyDecoder_u64Done m.Block (c.sretPtr + 0x58#64) dec cap0 mid376
      (BitVec.ofNat 64 cap0) (word64OfBytesLE (readSlice bs400 384 8) 0)
      (word64OfBytesLE (readSlice bs400 392 8) 0) (add_ofNat_bound c.hsret (by decide)) hmid rfl
      (by rw [hrm_pts, AtomSep.Pure.word64OfBytesLE_leBytes64])
      (by rw [hrm_done, AtomSep.Pure.word64OfBytesLE_leBytes64]; exact hwDone)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hhdr hm60 hm_mid hdec_pack
    dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, UnchunkedHeaderReceivedOwn,
      AuthenticatorOwn, Authenticator.fromPb, IteBuf, mkOk429Regs]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    ipm enter as [[hw0, [hw8, [hw10, [hw18, [hw20, [hw28, [hw30, [hw38, [hw40, [hw48, [hw50, [hw58, [hw60, [hw68,
      [hw78, [hw88, [hw90, [hwa8, [hw190, [hw198, [hw1a0, [hw1a8, [hw1b0, [hw1b8, [hw1c0, [hw1c8, [hw1d0, [hw1d8,
      [hw1e0, [hw1e8, [hw1f0, [hw1f8, [hw200, [hw210, [hw218, [hw230, hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],
      [hrkC, [hmkC, [hhdrB, hcore]]]]
    ipm have ⟨pure tail, pure htl, htlP⟩ consuming [hw1e8, hw1f0, hw1f8, hw200, hw210, hw218, hw230, hw378] by htail
    ipm have h60_raw consuming [hw60, hw68, hw78, hw88, hw90, hwa8] by (Entails.of_eq hm60)
    ipm have hmid_raw consuming [h60_raw, hw190, hw198, hw1a0, hw1a8, hw1b0, hw1b8, hw1c0, hw1c8, hw1d0] by
      (Entails.of_eq hm_mid)
    ipm have hRkO consuming [hw8, hw10, hw18, hrkC] by hrk
    ipm have hMkO consuming [hw20, hw28, hw30, hmkC] by hmk
    ipm have hHdrO consuming [hw38, hw40, hw48, hhdrB] by hhdr
    ipm have hDecO consuming [hw58, hmid_raw, hw1d8, hw1e0, hcore] by hdec_pack
    ipm goal exists tail; ipm goal split left []; · ipm goal pure; exact ⟨c.hsret, htl⟩
    ipm goal split left [hw0]; · ipm goal exact hw0
    simp only [sepConj_assoc]
    ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
    ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
    ipm frame!

private theorem arm6_b425_dec (v : V1State.Chunked.HeaderReceived)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (ptrHdr dstRk dstMk dCap dPtr dLen d8 d16 : BitVec 64)
    (v8 : BitVec 128) (capHdr : Nat) (dSrc32 : List (BitVec 8)) (pa sa : Nat)
    (hpb : c.pb.innerState = some (.headerReceived v)) (huc : v.uc = some u)
    (hhdr64 : u.hdr.length = 64) (hauth : u.auth = some a)
    (vhdr : VecProps ptrHdr u.hdr capHdr) (hv8 : v8.truncate 64 = d8)
    (hpa_ge : optDecPhys c.deps v.receivingEk ≤ pa) (hsa_ge : optDecSlots c.deps v.receivingEk ≤ sa)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa - optDecPhys c.deps v.receivingEk)
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa - optDecSlots c.deps v.receivingEk)
    (hdecOk : match v.receivingEk with
      | none => True
      | some d => d.ptsNeeded = 0x240#32 ∧ dSrc32.length = 32 ∧
          leBytes64 dPtr ++ leBytes64 dLen ++ leBytes64 d8 ++ leBytes64 d16 = dSrc32) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      (|==> ptsToUninit c.pbPtr 0xe0) ∗ m.Heap pa sa ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m ptrHdr u.hdr capHdr ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ W0 c.a0 120 u.epoch ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 ptrHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 capHdr) ∗ (|==> U0 c.a0 224 16) ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 2064 ∗
      (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 425 [.int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 dLen, .int .w64 dstRk,
        .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 dPtr,
        .int .w64 (dstRk >>> 8), .int .w64 dCap, .v128 v8, .int .w64 d16] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpbAllB, [hheap, [hrkC, [hmkC, [hhdrB, [hdecH,
    [hg0, [h120, [h128, [hg136, [h144, [hg152, [h168, [hg176, [h216, [hg224B, [h240, [hg248, ha1B]]]]]]]]]]]]]]]]]]]]]
  dsimp only [W0, U0]
  v5_auto_ops
  cases hdec : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap, hdec]; ipm have pure hdNone from hyp hdecH; rw [hdNone]; v5_br_t
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
        hdec, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
        hhdr64, HEADER_SIZE, hauth, decoderFromPbStateDecode,
        Bind.bind, Except.bind, Functor.map, Except.map]
    have hpa_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa := by
      simp [hdec, optDecPhys] at hpa_sub; omega
    have hsa_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa := by
      simp [hdec, optDecSlots] at hsa_sub; omega
    v5_auto_ops
    rw [v5_bvInsertBits_8_56_reasm]
    v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa, sa, hrkC, hheap => (
      ipm goal apply by (arm6_err_445 c dstMk ptrHdr a.macKey u.hdr capHdr pa sa
        ⟨herr_pb, hpa_ok, hsa_ok⟩ vhdr)
      dsimp only [W0, U0]
      ipm frame [hctx, h8, hsretU, hpbAllB, hheap, h144, hg152, h168, hg176, h216, ha1B, hmkC, hhdrB]
      ipm goal split left [hg0, h120, h128, hg136]
      · v5_reclaim [hg0 h120 h128 hg136] => hg0_144
        exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
      · ipm update hg224 from hyp hg224B
        v5_reclaim [hg224 h240 hg248] => hg224_all
        exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp]))
  | some d =>
    simp only [hdec] at hdecOk; rcases hdecOk with ⟨hpts240, hd32, hsrc32⟩
    ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
      (unpack_optDecHeap_some m d dCap dSrc32)
    rcases hdP with ⟨hc59, hleD, hneD, rfl, _, _, _, ht25⟩
    v5_br_false (v5_add1_ne_zero (by omega))
    v5_split_uo hg248, c.a0, 248, [1152, 8, 8, 8, 8, 8, 456, 400, 16] =>
      [hg248a, [h1400, [h1408, [h1416, [h1424, [h1432, [hg1440, [h1896_400, hg2296]]]]]]]]
    v5_auto_ops
    rw [hv8]
    have h1408_m := arm46_merge_4u64 (c.a0 + 1408#64) dPtr dLen d8 d16 dSrc32 hsrc32
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc] at h1408_m
    ipm have h1408P consuming [h1408, h1416, h1424, h1432] by h1408_m
    ipm have hoptD consuming [hnest] by (v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25)
    have hr := repack_optPolyDec_some m.Block (c.a0 + 1400#64) d (BitVec.ofNat 64 capD) dSrc32
      (add_ofNat_bound c.hab (by decide)) hd32
    dsimp only [ptsToU64] at hr; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
    ipm have hdec1400 consuming [h1400, h1408P, hoptD] by hr
    obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder d)
    simp only [hdec, optDecPhys, optDecSlots] at hpa_ge hsa_ge hpa_sub hsa_sub
    v5_call_polyDec m, (c.a0 + 1896#64), (c.a0 + 1400#64), (pbToProtoPolyDecoder d), decRes,
      pa, sa, (c.deps.decPhysNeed (pbToProtoPolyDecoder d)), (c.deps.decSlotsNeed (pbToProtoPolyDecoder d)),
      h1896_400, hdec1400, hheap,
      ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
       hdecRes, add_ofNat_bound c.hab (by decide), add_ofNat_bound c.hab (by decide), hpa_ge, hsa_ge⟩,
      pa1, sa1, hpa1, hdecOut, h1400_40
    v5_step_one
    ipm update ha1 from hyp ha1B
    v5_reclaim [hg248a h1400_40 hg1440] => hg248_all
    cases decRes with
    | error errP =>
      dsimp only [PolyDecoderFromPbOutOwn]
      ipm have [pure _hb400, [hneg1, [herrB, herrRest]]] from hyp hdecOut
      dsimp only [ptsToU64, AtomSep.ptsToU8]
      v5_auto_steps; v5_br_t
      v5_auto_ops
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec, hpts240, ENCAPSULATION_KEY_SIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
          hhdr64, HEADER_SIZE, hauth, decoderFromPbStateDecode, spqrPolyApi, hdecRes,
          StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      by_cases hc : a.rootKey.length = 0
      · ipm have pure _hTriv consuming [hrkC] by
          ((show ClonedVecBuf m dstRk a.rootKey ⊢ emp by
              dsimp only [ClonedVecBuf]; simp only [hc, ↓reduceIte]
              exact AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl).trans
            (Entails.of_eq (AtomSep.pure_true).symm))
        rw [hc]; v5_br_f
        v5_step_jmp
        ipm goal apply by (arm6_err_445 c dstMk ptrHdr a.macKey u.hdr capHdr pa1 sa1
          ⟨herr_pb, by omega, by omega⟩ vhdr)
        dsimp only [W0, U0]
        ipm frame [hctx, h8, hsretU, hpbAllB, hheap, h144, hg152, h168, hg176, h216, hmkC, hhdrB]
        ipm goal split left [hg0, h120, h128, hg136]
        · v5_reclaim [hg0 h120 h128 hg136] => hg0_144
          exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
        · ipm goal split left [hg224B, h240, hg248_all, hneg1, herrB, herrRest, hg2296]
          · simp only [Nat.reduceSub]
            ipm update hg224 from hyp hg224B
            v5_reclaim [hg224 h240 hg248_all hneg1 herrB herrRest hg2296] => hg224_all
            exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
          · exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
      · ipm have [pure _hrkP, [_hrkBs, _hrkBlk]] consuming [hrkC] by
          (show ClonedVecBuf m dstRk a.rootKey ⊢
              ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧ a.rootKey.length < 2 ^ 63⌝ ∗
                ptsTo dstRk .full a.rootKey ∗ m.Block dstRk a.rootKey.length by
            dsimp only [ClonedVecBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl)
        v5_br_true (ofNat64_bne_zero_true _hrkP.2.2 hc)
        rw [v5_bvInsertBits_8_56_reasm]
        v5_auto_ops
        ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
          (spec := StatesFromPbV2Defs.deallocV5Spec m dstRk a.rootKey.length pa1 sa1)
          ⟨dstRk, a.rootKey.length, pa1, sa1, rfl⟩)
        ipm goal split left [_hrkBs, _hrkBlk, hheap]
        · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64,
            ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
          ipm have _hrkUB consuming [_hrkBs] by (AtomSep.ptsTo_uninit_of_full dstRk a.rootKey)
          ipm update _hrkU from hyp _hrkUB
          ipm goal apply by (AtomSep.bupd_intro _)
          ipm goal split left []
          · ipm goal pure; exact ⟨rfl, _hrkP.1⟩
          · ipm frame!
        ipm intro pure _rets, _hPost
        dsimp only [StatesFromPbV2Defs.deallocV5Spec]
        ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
        dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
        v5_auto_steps; v5_jump_fast
        ipm goal apply by (arm6_err_445 c dstMk ptrHdr a.macKey u.hdr capHdr pa1 sa1
          ⟨herr_pb, by omega, by omega⟩ vhdr)
        dsimp only [W0, U0]
        ipm frame [hctx, h8, hsretU, hpbAllB, hheap, h144, hg152, h168, hg176, h216, hmkC, hhdrB]
        ipm goal split left [hg0, h120, h128, hg136]
        · v5_reclaim [hg0 h120 h128 hg136] => hg0_144
          exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
        · ipm goal split left [hg224B, h240, hg248_all, hneg1, herrB, herrRest, hg2296]
          · simp only [Nat.reduceSub]
            ipm update hg224 from hyp hg224B
            v5_reclaim [hg224 h240 hg248_all hneg1 herrB herrRest hg2296] => hg224_all
            exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
          · exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
    | ok dec =>
      ipm have ⟨pure cap0, pure mid376, pure wDone, pure hdecP, hcap0P, hmidP, hptsP, hdoneP, hcore⟩
        consuming [hdecOut] by (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec)
      rcases hdecP with ⟨hcap0_63, hmid_len, hwDone⟩; dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      v5_auto_steps
      v5_br_false (v5_add1_ne_zero hcap0_63)
      have hm := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid_len
      dsimp only [ptsToU64] at hm
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm
      ipm have hdec400 consuming [hcap0P, hmidP, hptsP, hdoneP] by hm
      have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
          .ok (.headerReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.mk
            { epoch := u.epoch, auth := Authenticator.fromPb a, hdr := u.hdr } dec)) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec, hpts240, ENCAPSULATION_KEY_SIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
          hhdr64, HEADER_SIZE, hauth, decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hdecRes,
          StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      rw [v5_bvInsertBits_8_56_reasm]
      ipm goal apply by (arm6_ok_427 c ptrHdr dstRk dstMk _ a u capHdr dec cap0 mid376 wDone pa1 sa1
        hres_pb vhdr hmid_len hwDone (by omega) (by omega))
      ipm update hpbAll from hyp hpbAllB
      ipm update hg224 from hyp hg224B
      ipm update intro; dsimp only [StatesV5Ctx.base, W0, U0, P0]; ipm frame!

private theorem arm6_b420_free (v : V1State.Chunked.HeaderReceived)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (bHdr bRk bMk dstRk dstMk dCap : BitVec 64) (v8_2 : BitVec 128)
    (cHdr cRk cMk : Nat) (dSrc32 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.headerReceived v))
    (huc_c : v.uc = some u) (hhdr64 : u.hdr.length = 64) (hau : u.auth = some a)
    (vhdr : VecProps bHdr u.hdr cHdr) (vrk : VecProps bRk a.rootKey cRk)
    (vmk : VecProps bMk a.macKey cMk) (hd32 : dSrc32.length = 32)
    (hv8_2 : v8_2.truncate 64 = word64OfBytesLE (readSlice dSrc32 16 8) 0)
    (hpa2_ge : optDecPhys c.deps v.receivingEk ≤ pa2)
    (hsa2_ge : optDecSlots c.deps v.receivingEk ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optDecPhys c.deps v.receivingEk)
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optDecSlots c.deps v.receivingEk)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      (|==> ptsToUninit c.pbPtr 0xe0) ∗ m.Heap pa2 sa2 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bHdr u.hdr cHdr ∗
      OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ W0 c.a0 120 u.epoch ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 bHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 cHdr) ∗ (|==> U0 c.a0 224 16) ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 2064 ∗
      ptsTo c.a1 .full (leBytes64 dstRk)) ⊢
      SWP c 420 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 (BitVec.ofNat 64 cMk), .int .w64 bMk,
        .int .w64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .int .w64 (BitVec.ofNat 64 cRk),
        .int .w64 dCap, .v128 v8_2, .int .w64 bRk,
        .int .w64 (word64OfBytesLE (readSlice dSrc32 24 8) 0)] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpbAllB, [hheap, [hrkC, [hmkC, [hrkB, [hmkB, [hhdrB, [hdecH,
    [hg0, [h120, [h128, [hg136, [h144, [hg152, [h168, [hg176, [h216, [hg224B, [h240, [hg248, ha1]]]]]]]]]]]]]]]]]]]]]]]
  have hdecOk' : match v.receivingEk with
      | none => True
      | some d => d.ptsNeeded = 0x240#32 ∧ dSrc32.length = 32 ∧
          leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice dSrc32 8 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice dSrc32 16 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice dSrc32 24 8) 0) = dSrc32 := by
    cases hdc : v.receivingEk with
    | none => trivial
    | some d => simp only [hdc] at hdecOk; exact ⟨hdecOk, hd32, arm46_src32_eq dSrc32 hd32⟩
  dsimp only [W0, U0]
  v5_auto_ops
  v5_opt_dealloc_ite m, bRk, a.rootKey, cRk, vrk, pa2, sa2, hrkB, hheap => (
    v5_auto_ops
    v5_opt_dealloc_ite m, bMk, a.macKey, cMk, vmk, pa2, sa2, hmkB, hheap => (
      v5_auto_ops
      v5_br_false (v5_add1_ne_zero (by have := vrk.hle; have := vrk.hc63; omega))
      dsimp only [BitVec.toNat]
      rw [show 8 % 64 = 8 from rfl]
      ipm goal apply by (arm6_b425_dec c v u a bHdr dstRk dstMk dCap _ _ _ _ _ cHdr dSrc32 pa2 sa2
        hpb huc_c hhdr64 hau vhdr (by simp only [*]) hpa2_ge hsa2_ge hpa2_sub hsa2_sub hdecOk')
      dsimp only [W0, U0]
      ipm frame [hctx, h8, hsretU, hpbAllB, hheap, hrkC, hmkC, hhdrB, hdecH,
        hg0, h120, h128, hg136, h144, hg152, h168, hg176, h216, hg224B, h240, hg248]
      v5_reclaim [ha1] => ha1u
      exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])))

private theorem arm6_b133_clone (v : V1State.Chunked.HeaderReceived)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (bHdr bRk bMk dCap : BitVec 64) (cHdr cRk cMk : Nat) (dSrc32 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.headerReceived v))
    (huc_c : v.uc = some u) (hhdr64 : u.hdr.length = 64) (hau : u.auth = some a)
    (vhdr : VecProps bHdr u.hdr cHdr) (vrk : VecProps bRk a.rootKey cRk)
    (vmk : VecProps bMk a.macKey cMk) (hd32 : dSrc32.length = 32)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      (|==> ptsToUninit c.pbPtr 0xe0) ∗ m.Heap c.physAvail c.slotsAvail ∗
      IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
      IteBuf m bHdr u.hdr cHdr ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ U0 c.a0 120 8 ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ U0 c.a0 144 8 ∗ U0 c.a0 152 16 ∗ U0 c.a0 168 8 ∗ U0 c.a0 176 40 ∗
      U0 c.a0 216 8 ∗ U0 c.a0 224 8 ∗ U0 c.a0 232 8 ∗ U0 c.a0 240 8 ∗ U0 c.a0 248 2064 ∗
      ptsToUninit c.a1 8) ⊢
      SWP c 133 [.int .w64 bHdr, .int .w64 (BitVec.ofNat 64 cHdr),
        .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 u.epoch,
        .int .w64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 (BitVec.ofNat 64 cMk), .int .w64 bMk,
        .int .w64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .int .w64 (BitVec.ofNat 64 cRk),
        .int .w64 dCap, .v128 (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0)),
        .int .w64 bRk, .int .w64 (word64OfBytesLE (readSlice dSrc32 24 8) 0)] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpbAllB, [hheap, [hrkB, [hmkB, [hhdrB, [hdecH,
    [hg0, [h120u, [h128, [hg136, [h144u, [hg152, [h168u, [hg176, [h216u, [hg224a, [h232u,
    [h240u, [hg248, ha1]]]]]]]]]]]]]]]]]]]]]]
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb =
      optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
      optDecPhys c.deps v.receivingEk := by
    simp [statesFromPbPhysNeed, hpb, huc_c, hau, optInlineAuthPhys, inlineAuthPhysCost]
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb =
      optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
      optDecSlots c.deps v.receivingEk := by
    simp [statesFromPbSlotsNeed, hpb, huc_c, hau, optInlineAuthSlots, inlineAuthSlotsCost]
  have hv8_0 : (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0)).truncate 64 =
      word64OfBytesLE (readSlice dSrc32 16 8) 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have hrk_leMax : a.rootKey.length ≤ MAX_MALLOC_REQ :=
    (by simpa [V1StateAuthMaxOk, hpb, huc_c, hau, OptAuthMaxOk] using c.hmax : _ ∧ _).1
  have hmk_leMax : a.macKey.length ≤ MAX_MALLOC_REQ :=
    (by simpa [V1StateAuthMaxOk, hpb, huc_c, hau, OptAuthMaxOk] using c.hmax : _ ∧ _).2
  dsimp only [W0, U0]
  v5_auto_ops
  v5_clone_vec_fast m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hheap, hrkB,
    hrk_leMax, (by have := c.hphys; rw [hpn_eq] at this; omega),
    (by have := c.hslots; rw [hsn_eq] at this; omega), dstRk, hrkC => (
      v5_auto_ops
      v5_clone_vec_fast m, bMk, a.macKey, cMk, vmk,
        (c.physAvail - optAllocPhysCost a.rootKey.length),
        (c.slotsAvail - optAllocSlotsCost a.rootKey.length), hheap, hmkB,
        hmk_leMax, (by have := c.hphys; rw [hpn_eq] at this; omega),
        (by have := c.hslots; rw [hsn_eq] at this; omega), dstMk, hmkC => (
          ipm goal apply by (arm6_b420_free c v u a bHdr bRk bMk dstRk dstMk dCap _ cHdr cRk cMk dSrc32
            (c.physAvail - optAllocPhysCost a.rootKey.length - optAllocPhysCost a.macKey.length)
            (c.slotsAvail - optAllocSlotsCost a.rootKey.length - optAllocSlotsCost a.macKey.length)
            hpb huc_c hhdr64 hau vhdr vrk vmk hd32 (by simp only [*])
            (by have := c.hphys; rw [hpn_eq] at this; omega)
            (by have := c.hslots; rw [hsn_eq] at this; omega)
            (by rw [hpn_eq]; omega) (by rw [hsn_eq]; omega) hdecOk)
          have h1eq : ∀ p, ({ toFin := ⟨1, p⟩ } : BitVec 64) = 1#64 := fun _ => rfl
          try simp only [h1eq]
          dsimp only [W0, U0]
          ipm frame [hctx, h8, hsretU, hpbAllB, hheap, hrkC, hmkC, hrkB, hmkB, hhdrB, hdecH,
            hg0, h120u, h128, hg136, h144u, hg152, h168u, hg176, h216u, h240u, hg248, ha1]
          v5_reclaim [hg224a h232u] => hg224
          exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])))

private theorem arm6_b212_err (v : V1State.Chunked.HeaderReceived)
    (u : V1State.Unchunked.HeaderReceived) (bHdr dCap x24' x28' : BitVec 64) (v8' : BitVec 128)
    (cHdr : Nat) (dSrc32 : List (BitVec 8))
    (herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (vhdr : VecProps bHdr u.hdr cHdr) (hd32 : dSrc32.length = 32) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      (|==> ptsToUninit c.pbPtr 0xe0) ∗ m.Heap c.physAvail c.slotsAvail ∗
      IteBuf m bHdr u.hdr cHdr ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ U0 c.a0 120 8 ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ U0 c.a0 144 8 ∗ U0 c.a0 152 16 ∗ U0 c.a0 168 8 ∗ U0 c.a0 176 40 ∗
      U0 c.a0 216 8 ∗ U0 c.a0 224 8 ∗ U0 c.a0 232 8 ∗ U0 c.a0 240 8 ∗ U0 c.a0 248 2064 ∗
      ptsToUninit c.a1 8) ⊢
      SWP c 212 [.int .w64 bHdr, .int .w64 (BitVec.ofNat 64 cHdr), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .int .w64 x28',
        .int .w64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .int .w64 x24', .int .w64 dCap,
        .v128 v8', .int .w64 (word64OfBytesLE (readSlice dSrc32 24 8) 0)] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpbAllB, [hheap, [hhdrB, [hdecH, [hg0, [h120u, [h128,
    [hg136, [h144u, [hg152, [h168u, [hg176, [h216u, [hg224a, [h232u, [h240u, [hg248, ha1]]]]]]]]]]]]]]]]]]]]
  dsimp only [W0, U0]
  have hpack_sd : ∀ (x25' x28'' : BitVec 64), x25'.truncate 8 = 0#8 →
      Arm6ErrPack c.sretPtr x25' x28'' .stateDecode :=
    fun x25' x28'' h0 wf8 => pack_err_3u64_sd_p c.sretPtr x25' wf8 x28'' c.hsret h0
  v5_auto_ops
  by_cases hc : cHdr = 0
  · ipm have pure _hTriv consuming [hhdrB] by
      ((show IteBuf m bHdr u.hdr cHdr ⊢ emp by
          dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
        (Entails.of_eq (AtomSep.pure_true).symm))
    v5_br_true (ofNat64_beq_zero_true hc)
    v5_step_jmp
    v5_step_jmp
    ipm goal apply by (arm6_err_432 c dCap _ _ _ _ v.receivingEk dSrc32 .stateDecode
      c.physAvail c.slotsAvail ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩
      (by cases v.receivingEk <;> simp [hd32]) (hpack_sd _ _ (v5_bvInsertBits_8_56_trunc8 _)))
    ipm frame [hctx, h8, hsretU, hheap, hdecH]
    ipm update hpbAll from hyp hpbAllB
    v5_reclaim [hg0 h120u h128 hg136 h144u hg152 h168u hg176 h216u hg224a h232u h240u hg248] => ha0
    ipm update intro; ipm frame!
  · v5_br_false (ofNat64_beq_zero_false vhdr.hc63 hc)
    v5_step_jmp
    v5_auto_ops
    ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
      (spec := StatesFromPbV2Defs.deallocV5Spec m bHdr cHdr c.physAvail c.slotsAvail)
      ⟨bHdr, cHdr, c.physAvail, c.slotsAvail, rfl⟩)
    ipm goal split left [hhdrB, hheap]
    · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      have hite := iteBuf_to_uninit m bHdr u.hdr cHdr vhdr
      simp only [hc, ↓reduceIte] at hite
      ipm have hhdrD consuming [hhdrB] by hite
      ipm update [hu, hblk] from hyp hhdrD
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, vhdr.hne⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [StatesFromPbV2Defs.deallocV5Spec]
    ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    v5_auto_steps; v5_jump_fast
    v5_auto_ops; v5_br_t
    v5_step_jmp
    ipm goal apply by (arm6_err_432 c dCap _ _ _ _ v.receivingEk dSrc32 .stateDecode
      c.physAvail c.slotsAvail ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩
      (by cases v.receivingEk <;> simp [hd32]) (hpack_sd _ _ (v5_bvInsertBits_8_56_trunc8 _)))
    ipm frame [hctx, h8, hsretU, hheap, hdecH]
    ipm update hpbAll from hyp hpbAllB
    v5_reclaim [hg0 h120u h128 hg136 h144u hg152 h168u hg176 h216u hg224a h232u h240u hg248] => ha0
    ipm update intro; ipm frame!

private theorem arm6_b130_check (v : V1State.Chunked.HeaderReceived)
    (u80 dSrc32 : List (BitVec 8)) (dCap : BitVec 64) (ucHeap : SepProp)
    (hpb : c.pb.innerState = some (.headerReceived v))
    (hd32 : dSrc32.length = 32) (hucSpec : Arm6UcSpec m v u80 ucHeap)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      (|==> ptsToUninit c.pbPtr 0xe0) ∗ m.Heap c.physAvail c.slotsAvail ∗
      ucHeap ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 130 [.int .w64 (word64OfBytesLE (readSlice u80 8 8) 0),
        .int .w64 (word64OfBytesLE (readSlice u80 0 8) 0),
        .int .w64 (word64OfBytesLE (readSlice u80 40 8) 0), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (word64OfBytesLE (readSlice u80 72 8) 0),
        .int .w64 (word64OfBytesLE (readSlice u80 16 8) 0),
        .int .w64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .int .w64 (word64OfBytesLE (readSlice u80 64 8) 0), .int .w64 c.pbPtr,
        .int .w64 (word64OfBytesLE (readSlice u80 48 8) 0),
        .int .w64 (word64OfBytesLE (readSlice u80 56 8) 0),
        .int .w64 (word64OfBytesLE (readSlice dSrc32 0 8) 0),
        .int .w64 (word64OfBytesLE (readSlice u80 24 8) 0), .int .w64 dCap,
        .v128 (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0)),
        .int .w64 (word64OfBytesLE (readSlice u80 32 8) 0),
        .int .w64 (word64OfBytesLE (readSlice dSrc32 24 8) 0)] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpbAllB, [hheap, [hucH, [hdecH, [ha0, ha1]]]]]]]]
  v5_auto_ops
  dsimp only [Arm6UcSpec] at hucSpec
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; v5_br_t
    v5_step_jmp
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      cases hdec_c : v.receivingEk with
      | none =>
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec_c, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
      | some d =>
        simp only [hdec_c] at hdecOk
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec_c, hdecOk, ENCAPSULATION_KEY_SIZE, huc_c,
          Bind.bind, Except.bind, Functor.map, Except.map]
    ipm goal apply by (arm6_err_432 c dCap _ _ 0#64 _ v.receivingEk dSrc32 .stateDecode
      c.physAvail c.slotsAvail ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩
      (by cases v.receivingEk <;> simp [hd32])
      (fun wf8 => pack_err_3u64_sd_p c.sretPtr 0#64 wf8 _ c.hsret rfl))
    ipm frame [hctx, h8, hsretU, hheap, hdecH]
    ipm update hpbAll from hyp hpbAllB
    ipm update intro; ipm frame!
  | some u =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨cHdr, bHdr, vhdr, hw0, hw8, hw16, hw72, hauSpec⟩
    rw [hw0, hw8, hw16, hw72]; v5_br_false (v5_add1_ne_zero vhdr.hc63)
    v5_split_u ha0, c.a0, [120, 8, 8, 8, 8, 16, 8, 40, 8, 8, 8, 8, 2064] =>
      [hg0, [h120u, [h128u, [hg136, [h144u, [hg152, [h168u, [hg176, [h216u, [hg224a, [h232u,
        [h240u, hg248]]]]]]]]]]]]
    v5_auto_ops
    by_cases hhdr64 : u.hdr.length = 64
    · rw [hhdr64]; v5_br_f
      v5_auto_ops
      cases hau : u.auth with
      | none =>
        simp only [hau] at hauSpec; rcases hauSpec with ⟨hw24, rfl⟩; rw [hw24]; v5_br_t
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          cases hdec_c : v.receivingEk with
          | none =>
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
              hdec_c, huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
              hhdr64, HEADER_SIZE, hau, Bind.bind, Except.bind, Functor.map, Except.map]
          | some d =>
            simp only [hdec_c] at hdecOk
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
              hdec_c, hdecOk, ENCAPSULATION_KEY_SIZE, huc_c,
              CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
              hhdr64, HEADER_SIZE, hau, Bind.bind, Except.bind, Functor.map, Except.map]
        ipm goal apply by (arm6_b212_err c v u bHdr dCap _ _ _ cHdr dSrc32 herr_pb vhdr hd32)
        rw [hhdr64]; dsimp only [W0, U0]; ipm frame!
      | some a =>
        simp only [hau] at hauSpec
        rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw24, hw32, hw40, hw48, hw56, hw64, rfl⟩
        rw [hw24, hw32, hw40, hw48, hw56, hw64]; v5_br_false (v5_add1_ne_zero vrk.hc63)
        ipm have [hrkB, [hmkB, hhdrB]] from hyp hucH
        ipm goal apply by (arm6_b133_clone c v u a bHdr bRk bMk dCap cHdr cRk cMk dSrc32
          hpb huc_c hhdr64 hau vhdr vrk vmk hd32 hdecOk)
        rw [hhdr64]; dsimp only [W0, U0]; ipm frame!
    · have hne_bv : (BitVec.ofNat 64 u.hdr.length != 64#64) = true := by
        simp only [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; have := vhdr.hle; have := vhdr.hc63; omega
      v5_br_true hne_bv
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        cases hdec_c : v.receivingEk with
        | none =>
          simp [States.from_pb, hpb,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
            hdec_c, huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
            hhdr64, HEADER_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
        | some d =>
          simp only [hdec_c] at hdecOk
          simp [States.from_pb, hpb,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
            hdec_c, hdecOk, ENCAPSULATION_KEY_SIZE, huc_c,
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
            hhdr64, HEADER_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      v5_auto_ops
      cases hau : u.auth with
      | none =>
        simp only [hau] at hauSpec; rcases hauSpec with ⟨hw24, rfl⟩; rw [hw24]; v5_br_t
        ipm goal apply by (arm6_b212_err c v u bHdr dCap _ _ _ cHdr dSrc32 herr_pb vhdr hd32)
        dsimp only [W0, U0]; ipm frame!
      | some a =>
        simp only [hau] at hauSpec
        rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw24, hw32, _, hw48, hw56, _, rfl⟩
        rw [hw24, hw32, hw48, hw56]; v5_br_false (v5_add1_ne_zero vrk.hc63)
        ipm have [hrkB, [hmkB, hhdrB]] from hyp hucH
        v5_auto_ops
        v5_opt_dealloc_ite m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hrkB, hheap => (
          v5_auto_ops
          v5_opt_dealloc_ite m, bMk, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail, hmkB, hheap => (
            ipm goal apply by (arm6_b212_err c v u bHdr dCap _ _ _ cHdr dSrc32 herr_pb vhdr hd32)
            dsimp only [W0, U0]; ipm frame!))

end Arm6

private theorem wp_arm6_headerReceived {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrV5Fn)
    (v : V1State.Chunked.HeaderReceived) (tail96 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.headerReceived v)) (htl96 : tail96.length = 96) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToU64 c.pbPtr .full 0x8000000000000006#64 ∗
      ChunkedHeaderReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0x80#64) .full tail96 ∗
      m.Heap c.physAvail c.slotsAvail ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 63 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 c.pbPtr] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpb0P, [hchunk, [hpbHiP, [hheap, [ha0, ha1]]]]]]]]
  dsimp only [ChunkedHeaderReceivedPBOwn, ptsToU64]
  ipm have [pure _hchunkB, [hucOwn, hdecOwn]] from hyp hchunk
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have ⟨pure dCap, pure dSrc32, pure hd32P, hdCapP, hdSrcP, hdecH⟩ consuming [hdecOwn] by
    (unpack_optPolyDecPB m.Block (c.pbPtr + 0x58#64) v.receivingEk)
  have hd32 : dSrc32.length = 32 := hd32P.2
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have ⟨pure u80, pure ucHeap, pure hu80P, hu80P_pts, hucH⟩ consuming [hucOwn] by
    (arm6_flatten_uc c v)
  rcases hu80P with ⟨hu80_len, hucSpec⟩
  set pb120 := u80 ++ leBytes64 dCap ++ dSrc32
  have hpb120_len : pb120.length = 120 := by simp [pb120, hu80_len, hd32]
  have hpb120_m : (ptsTo (c.pbPtr + 8#64) .full u80 ∗ ptsTo (c.pbPtr + 0x58#64) .full (leBytes64 dCap) ∗
      ptsTo (c.pbPtr + 0x60#64) .full dSrc32) = ptsTo (c.pbPtr + 8#64) .full pb120 := by
    rw [merge_pts_off (base := c.pbPtr) (o1 := 0x58) (o2 := 0x60) (n1 := 8) (n2 := 32)
          (leBytes64 dCap) dSrc32 (leBytes64_length _) hd32,
        merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 0x58) (n1 := 80) (n2 := 40)
          u80 _ hu80_len (by simp [hd32])]
    simp only [pb120, List.append_assoc]
  dsimp only [ptsToU64]
  ipm have hpb120 consuming [hu80P_pts, hdCapP, hdSrcP] by (Entails.of_eq hpb120_m)
  v5_enter
  v5_reclaim [hpb0P] => hpb0
  v5_reclaim [hpbHiP] => hpbHi
  v5_auto_steps
  have hr_u (o : Nat) (ho : o + 8 ≤ 80) : readSlice pb120 o 8 = readSlice u80 o 8 := by
    dsimp only [pb120]; rw [List.append_assoc, readSlice_append_left (by omega)]
  have hr_cap : word64OfBytesLE (readSlice pb120 80 8) 0 = dCap := by
    dsimp only [pb120]
    rw [List.append_assoc, readSlice_append_right (by omega), hu80_len, Nat.sub_self]
    exact word64_readSlice_0_leBytes64 dCap dSrc32
  have hr_d (o n : Nat) (ho : o + n ≤ 32) : readSlice pb120 (88 + o) n = readSlice dSrc32 o n := by
    dsimp only [pb120]
    rw [readSlice_append_right (by simp [hu80_len]),
      show (u80 ++ leBytes64 dCap).length = 88 by simp [hu80_len], show 88 + o - 88 = o by omega]
  rw [hr_cap, hr_u 0 (by decide), hr_u 8 (by decide), hr_u 16 (by decide), hr_u 24 (by decide),
    hr_u 32 (by decide), hr_u 40 (by decide), hr_u 48 (by decide), hr_u 56 (by decide),
    hr_u 64 (by decide), hr_u 72 (by decide),
    hr_d 0 8 (by decide), hr_d 8 8 (by decide), hr_d 16 8 (by decide), hr_d 24 8 (by decide)]
  cases hdec_c : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap, hdec_c]; ipm have pure hdNone from hyp hdecH; rw [hdNone]; v5_br_t
    ipm goal apply by (arm6_b130_check c v u80 dSrc32 vecNoneNicheWord ucHeap hpb hd32 hucSpec (by simp [hdec_c]))
    ipm frame [hctx, h8, hsretU, hheap, hucH, ha0, ha1]
    ipm goal split left [hpb0, hpb120, hpbHi]
    · v5_reclaim [hpb0 hpb120 hpbHi] => hpbAll
      exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
    · rw [hdec_c]; dsimp only [OptDecHeap]; ipm goal pure; rfl
  | some d =>
    ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
      (unpack_optDecHeap_some m d dCap dSrc32)
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, hd16, ht25⟩
    v5_br_false (v5_add1_ne_zero (by omega))
    v5_auto_ops
    have hpts_ld : word32OfBytesLE (readSlice pb120 104 4) 0 = d.ptsNeeded := by
      rw [hr_d 16 4 (by decide), hd16]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 d.ptsNeeded
    by_cases h240 : d.ptsNeeded = 0x240#32
    · rw [hpts_ld, h240]; v5_br_t
      ipm have hdecO consuming [hnest] by (v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25)
      ipm goal apply by (arm6_b130_check c v u80 dSrc32 (BitVec.ofNat 64 capD) ucHeap hpb hd32 hucSpec
        (by simp [hdec_c, h240]))
      rw [hdec_c]; ipm frame [hctx, h8, hsretU, hheap, hucH, hdecO, ha0, ha1]
      v5_reclaim [hpb0 hpb120 hpbHi] => hpbAll
      exact v5_bupd_solo (by simp [AtomSep.IPM.Env.interp])
    · rw [hpts_ld]
      have hne240 : (d.ptsNeeded == 0x240#32) = false := by simp [beq_eq_false_iff_ne, h240]
      v5_br_false hne240
      dsimp only [Arm6UcSpec] at hucSpec
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .msgDecode) := by
        have h240_nat : d.ptsNeeded.toNat ≠ 576 := fun h => h240 (BitVec.eq_of_toNat_eq h)
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec_c, h240_nat, ENCAPSULATION_KEY_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      have hpack_md : ∀ (x28' : BitVec 64), Arm6ErrPack c.sretPtr 2#64 x28' .msgDecode :=
        fun x28' wf8 => pack_err_3u64_md_p c.sretPtr 2#64 wf8 x28' c.hsret rfl
      have hB164 : ∀ (x28' : BitVec 64),
          (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
            m.Heap c.physAvail c.slotsAvail ∗ IteNestedBuf m bufD d.pts capD ∗
            (|==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8))) ⊢
          SWP c 164 [.int .w64 c.sretPtr, .int .w64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
            .int .w64 x28', .int .w64 (word64OfBytesLE (readSlice dSrc32 0 8) 0),
            .int .w64 (BitVec.ofNat 64 capD)] := by
        intro x28'
        ipm enter as [pers hctx, [h8, [hsretU, [hheap, [hnest, hdead]]]]]
        v5_step_jmp
        rw [hd0, hd8]
        ipm goal apply by (arm6_drop_pts_433 c d capD bufD 2#64 x28' .msgDecode c.physAvail c.slotsAvail
          ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ hleD hc59 hneD (hpack_md x28'))
        ipm frame!
      v5_auto_ops
      cases huc_c : v.uc with
      | none =>
        simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; v5_br_t
        ipm goal apply by (hB164 _)
        ipm frame [hctx, h8, hsretU, hheap, hnest]
        v5_reclaim [hpb0 hpb120 hpbHi] => hpbAll
        ipm update intro; ipm frame!
      | some u =>
        simp only [huc_c] at hucSpec; rcases hucSpec with ⟨cHdr, bHdr, vhdr, hw0, hw8, _, _, hauSpec⟩
        rw [hw0, hw8]; v5_br_false (v5_add1_ne_zero vhdr.hc63)
        have hB71 : ∀ (x28' : BitVec 64),
            (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
              m.Heap c.physAvail c.slotsAvail ∗ IteNestedBuf m bufD d.pts capD ∗
              IteBuf m bHdr u.hdr cHdr ∗
              (|==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8))) ⊢
            SWP c 71 [.int .w64 bHdr, .int .w64 (BitVec.ofNat 64 cHdr),
              .int .w64 c.sretPtr, .int .w64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
              .int .w64 x28', .int .w64 (word64OfBytesLE (readSlice dSrc32 0 8) 0),
              .int .w64 (BitVec.ofNat 64 capD)] := by
          intro x28'
          ipm enter as [pers hctx, [h8, [hsretU, [hheap, [hnest, [hhdrB, hdead]]]]]]
          v5_auto_ops
          by_cases hc : cHdr = 0
          · ipm have pure _hTriv consuming [hhdrB] by
              ((show IteBuf m bHdr u.hdr cHdr ⊢ emp by
                  dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
                (Entails.of_eq (AtomSep.pure_true).symm))
            v5_br_true (ofNat64_beq_zero_true hc)
            ipm goal apply by (hB164 _); ipm frame!
          · v5_br_false (ofNat64_beq_zero_false vhdr.hc63 hc)
            v5_auto_ops
            ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
              (spec := StatesFromPbV2Defs.deallocV5Spec m bHdr cHdr c.physAvail c.slotsAvail)
              ⟨bHdr, cHdr, c.physAvail, c.slotsAvail, rfl⟩)
            ipm goal split left [hhdrB, hheap]
            · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64,
                ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
              have hite := iteBuf_to_uninit m bHdr u.hdr cHdr vhdr
              simp only [hc, ↓reduceIte] at hite
              ipm have hhdrD consuming [hhdrB] by hite
              ipm update [hu, hblk] from hyp hhdrD
              ipm goal apply by (AtomSep.bupd_intro _)
              ipm goal split left []
              · ipm goal pure; exact ⟨rfl, vhdr.hne⟩
              · ipm frame!
            ipm intro pure _rets, _hPost
            dsimp only [StatesFromPbV2Defs.deallocV5Spec]
            ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
            dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
            v5_auto_steps; v5_jump_fast
            rw [hd0, hd8]
            ipm goal apply by (arm6_drop_pts_433 c d capD bufD 2#64 x28' .msgDecode c.physAvail c.slotsAvail
              ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ hleD hc59 hneD (hpack_md x28'))
            ipm frame!
        v5_auto_ops
        cases hau : u.auth with
        | none =>
          simp only [hau] at hauSpec; rcases hauSpec with ⟨hw24, rfl⟩; rw [hw24]; v5_br_t
          ipm goal apply by (hB71 _)
          ipm frame [hctx, h8, hsretU, hheap, hnest, hucH]
          v5_reclaim [hpb0 hpb120 hpbHi] => hpbAll
          ipm update intro; ipm frame!
        | some a =>
          simp only [hau] at hauSpec
          rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw24, hw32, _, hw48, hw56, _, rfl⟩
          rw [hw24, hw32, hw48, hw56]; v5_br_false (v5_add1_ne_zero vrk.hc63)
          ipm have [hrkB, [hmkB, hhdrB]] from hyp hucH
          v5_auto_ops
          v5_opt_dealloc_ite m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hrkB, hheap => (
            v5_auto_ops
            v5_opt_dealloc_ite m, bMk, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail, hmkB, hheap => (
              ipm goal apply by (hB71 _)
              ipm frame [hctx, h8, hsretU, hheap, hnest, hhdrB]
              v5_reclaim [hpb0 hpb120 hpbHi] => hpbAll
              ipm update intro; ipm frame!))

/-- Top-level ProofLib V5 theorem for Arm 6 (`HeaderReceived`). -/
public theorem states_from_pb_arm6_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.HeaderReceived)
    (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hpb : pb.innerState = some (.headerReceived v)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  have hro : ctx ⊢ AtomSep.ObjLink.RODataAtomLoaded StatesFromPbBase.statesFromPbJtAtom pl :=
    hctx.trans ((AtomSep.sepConj_elim_right _ _).trans
      ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_right _ _)))
  refine spqr_v5_run m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx
    fun c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hpbEq => ?_
  have hpb' : c.pb.innerState = some (.headerReceived v) := hpbEq ▸ hpb
  dsimp only [V1StatePBOwn]; rw [hpb']
  ipm enter as [pers hc, h8, ha0, ha1, hsret, ⟨pure tail96, pure htp, htag, hchunk, htail⟩, hheap]
  have htl96 : tail96.length = 96 := htp.2
  ipm goal apply by (wp_entry_b0_to_b2 c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 0x8000000000000006#64
    (ctx ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ChunkedHeaderReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0x80#64) .full tail96 ∗ m.Heap c.physAvail c.slotsAvail)
    (by decide) ?_)
  · ipm goal split left [h8]; · ipm goal exact h8
    ipm goal split left [htag]; · ipm goal exact htag
    ipm goal split left []; · ipm goal exact hc
    ipm frame!
  · ipm enter as [h8, htag, [pers hc2, [ha0, [ha1, [hsret, [hchunk, [htail, hheap]]]]]]]
    ipm goal apply by (wp_entry_b2_arm c hro x1 x2 x3 x4 x5 x6 v3 v4 6 (by decide) 63 _
      (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToU64 c.pbPtr .full 0x8000000000000006#64 ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ChunkedHeaderReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
        ptsTo (c.pbPtr + 0x80#64) .full tail96 ∗ m.Heap c.physAvail c.slotsAvail)
      ⟨rfl, rfl⟩ ?_)
    · ipm goal split left []; · ipm goal exact hc2
      ipm frame!
    · ipm enter as [pers hc3, [h8, [hpb0, [ha0, [ha1, [hsret, [hchunk, [htail, hheap]]]]]]]]
      ipm goal apply by (wp_arm6_headerReceived c v tail96 hpb' htl96)
      ipm frame!

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group3
