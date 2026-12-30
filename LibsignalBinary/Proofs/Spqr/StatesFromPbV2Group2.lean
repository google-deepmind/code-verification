/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.VDec.SpqrV5StatesFromPbDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `States::from_pb` V5 Group 2 Arms (`Arm 5`, `Arm 9`)

Proves Arm 5 (`NoHeaderReceived`, `B56`) and Arm 9 (`Ct1Acknowledged`, `B21`)
on `GeneratedLean.VDec.SpqrV5StatesFromPbDecomp` using ProofLib V5 (`StatesFromPbV2Defs`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group2

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk MachineRegs SimdRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.Pure (readSlice readSlice_length writeSlice leBytes128_length leBytes32_length)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (V4Fn Val)
open ProofLib.Arm64.V4 (arm64V4Arch)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyDecoder PolynomialDecoder ProtoPolynomialDecoder ProtoAuthenticator Authenticator
  V1State States StatesResult spqrPolyApi spqrAuthApi
  decoderFromPbStateDecode pbToProtoPolyDecoder HEADER_SIZE AUTHENTICATOR_MACSIZE
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  PolyDecoderOwn ProtoPolyDecoderOwn ProtoAuthenticatorOwn AuthenticatorOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  V1StatePBOwn ChunkedCt1AcknowledgedPBOwn ChunkedNoHeaderReceivedPBOwn OptPolyDecoderPBOwn
  OptProtoAuthenticatorOwn OptUnchunkedCt1SentPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  PolynomialDecoderPBOwn UnchunkedCt1SentEkReceivedPBOwn UnchunkedCt1SentPBOwn
  UnchunkedNoHeaderReceivedPBOwn nicheMinus2Word polyDecoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  statesFromPbSpec Ct1SentResultOwn PolyDecoderFromPbOutOwn StatesOwn StatesResultOwn
  UnchunkedCt1SentOwn UnchunkedNoHeaderReceivedOwn polyErrTagByte
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyDecCoreHeap ProtoPolyDecHeap NestedVecHeap
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom statesFromPbJtAtom ct1SentFromPbAtom ekSentCt1RecvFromPbAtom
  SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx SpqrStatesFromPbDeps
  V1StateAuthMaxOk OptAuthMaxOk optAllocPhysCost optAllocSlotsCost
  inlineAuthPhysCost inlineAuthSlotsCost add_ofNat_bound
  leBytes64_length ptsTo_leBytes64_pair pack_byteVec_hdr unchunkedCt1SentPB_eq_ct1SentEkRecvPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed statesFromPbStackNeed
  SpqrErrWitness pack_spqrErr_3u64
  optInlineAuthPhys optInlineAuthSlots optCallAuthPhys optCallAuthSlots optDecPhys optDecSlots
  spqrErrWitness_stateDecode spqrErrWitness_msgDecode
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes128_word128_readSlice16 leBytes64_word64_readSlice8 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_tail_1d0 pack_tail_218 pack_polyDecoder_u64Done sretBytes048_190 sretBytes060_190
  sretBytes090_190 merge_sret_048_190 merge_sret_090_190 sretBytes048_190_len
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt (
  ct1SentFromPbPhysNeed ct1SentFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  spqrStatesFromPbDeadIds markDeadHints markDeadFn raiseFn_markDead_getElem?
  StatesV5EpBlocks StatesV5Ctx SWP sretInitOwn spqrStatesFromPb_v5_ctx_sound
  wp_entry_b0_to_b2 wp_entry_b2_arm wp_err_441 wp_ok_429 wp_drop_byteVecSlice_loop
  Ct1SentUcParts IteBuf IteNestedBuf VecProps OptAuthFlatSpec V2OkStageGaps V2OkStageOwn
  V2SretWritten mkOk429Regs
  ct1SentFromPbV5Spec dropGlueV5Spec polyDecFromPbV5Spec v5A64 wpOps_call_ipm
  OptDecHeap unpack_optPolyDecPB repack_optPolyDec_some optDec_some_pure
  Ct1SentPBHeap unpack_unchunkedCt1SentPB repack_unchunkedCt1SentPB lsr8_reconstruct_u64
  byte_getD_readSlice1 leBytes32_zext8_slice1 zext_trunc8_slice1 pack_x28_bytes7_slices merge_pts_off
  byte0_append_drop1_u64 copy24_b1_q16_u8 fmov_roundtrip_trunc64
  iteBuf_close_ne iteBuf_open_ne iteBuf_to_uninit ite_emp_eq_zero ite_emp_ne_zero
  leBytes128_simdIns64_hi leBytes64_word64_exact
  list_headD_eq_getD0 mul24_shl_eq ofNat64_beq_zero_false ofNat64_beq_zero_true ofNat64_bne_zero_true
  ptsTo_merge_eq readSlice_append_left readSlice_append_right trunc8_word64_1byte
  unpack_ct1SentUcOwn_v2 unpack_optDecHeap_some unpack_polyDecFromPb_ok unpack_spqrErr_3u64_v2
  v2_flatten_optAuth48 v2_polyDec_merge_400 v2_split_400_to_s770
  v2_stage_merge_s250_L v2_stage_merge_s360 v2_x28_eq_v1_x28
  word64_readSlice_0_leBytes64 word64_readSlice_append_left word64_readSlice_append_right
  writeSlice_length_eq writeSlice_take_exact ws_s360_hi_take15 ws_s360_lo_rev_take23
  ws_s360_lo_take23 zext64_zext32_8
)
open GeneratedLean.VDec.SpqrV5StatesFromPbDecomp (
  spqrStatesFromPb_ccTable spqrStatesFromPb_hints spqrStatesFromPb_l1
  spqrStatesFromPb_atom_ok spqrStatesFromPb_no_tpidr
)

/-! ### 0. Local V5 Context & Pure Byte / Slice Helpers -/

private abbrev P0 (base : BitVec 64) (off : Nat) (bs : List (BitVec 8)) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full bs

private abbrev U0 (base : BitVec 64) (off n : Nat) : SepProp :=
  ptsToUninit (base + BitVec.ofNat 64 off) n

private abbrev W0 (base : BitVec 64) (off : Nat) (w : BitVec 64) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 w)

private abbrev spqrFn2Live : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased (markDeadFn spqrStatesFromPb_l1 spqrStatesFromPbDeadIds) {}

set_option maxRecDepth 4096 in
private theorem spqrEpBlocks : StatesV5EpBlocks spqrFn2Live :=
  { h0 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 0 (by decide) (by rfl) (by rfl)
    h1 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 1 (by decide) (by rfl) (by rfl)
    h2 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 2 (by decide) (by rfl) (by rfl)
    h301 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 301 (by decide) (by rfl) (by rfl)
    h429 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 429 (by decide) (by rfl) (by rfl)
    h430 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 430 (by decide) (by rfl) (by rfl)
    h441 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 441 (by decide) (by rfl) (by rfl)
    h442 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 442 (by decide) (by rfl) (by rfl) }

private theorem spqrDeadOk :
    (markDeadHints spqrStatesFromPb_hints spqrStatesFromPbDeadIds).blocks.all
      (fun b => b.dead || b.off + b.insnsLen * 4 <= 11480 || 11540 < b.off) = true := by
  decide +kernel

private theorem spqr_v5_run {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hBody : ∀ (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrFn2Live)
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
        (statesFromPbStackNeed deps)) .sysv := by
  have hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl :=
    hctx.trans (by dsimp only [SpqrStatesFromPbCodeCtx]; exact AtomSep.sepConj_elim_left _ _)
  have hcode_ek : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl :=
    hctx.trans (by
      dsimp only [SpqrStatesFromPbCodeCtx]
      exact (AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _))
  have hcode_main : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl :=
    hctx.trans (by
      dsimp only [SpqrStatesFromPbCodeCtx]
      exact (AtomSep.sepConj_elim_right _ _).trans
        ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _)))
  exact spqrStatesFromPb_v5_ctx_sound deps hpl hcode_main hcode_ct1 hcode_ek
    spqrStatesFromPb_ccTable spqrStatesFromPb_hints spqrStatesFromPb_l1
    spqrStatesFromPb_atom_ok (by decide +kernel) spqrDeadOk
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide +kernel)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl spqrEpBlocks
    pbPtr sretPtr pb physAvail slotsAvail hmax_or hBody

private theorem ws_b248_15 (u16 : List (BitVec 8)) (w0 w1 : BitVec 64) (hu : u16.length = 16) :
    let b16 := writeSlice
      (writeSlice u16 0 (leBytes64 (word64OfBytesLE (readSlice (leBytes64 w0 ++ leBytes64 w1) 1 8) 0)))
      7 (leBytes64 w1)
    b16.length = 16 ∧ readSlice b16 7 8 = leBytes64 w1 ∧
    b16.take 8 = (leBytes64 w0).drop 1 ++ (leBytes64 w1).take 1 := by
  intro b16
  set s8 := readSlice (leBytes64 w0 ++ leBytes64 w1) 1 8
  have hs8 : s8.length = 8 := readSlice_length (by simp)
  have h1 : (writeSlice u16 0 s8).length = 16 := (writeSlice_length_eq (by rw [hu, hs8]; decide)).trans hu
  have hb16 : b16 = writeSlice (writeSlice u16 0 s8) 7 (leBytes64 w1) := by
    dsimp only [b16]; rw [leBytes64_word64_readSlice8 (leBytes64 w0 ++ leBytes64 w1) 1 (by simp)]
  have hw1_t7 : (writeSlice u16 0 s8).take 7 = (leBytes64 w0).drop 1 := by
    rw [show (writeSlice u16 0 s8).take 7 = ((writeSlice u16 0 s8).take 8).take 7 by simp [List.take_take],
      show (writeSlice u16 0 s8).take 8 = s8 by simpa [hs8] using writeSlice_take_exact u16 s8 0 (by rw [hu, hs8]; decide)]
    dsimp only [s8]; unfold readSlice
    rw [List.take_take, show min 7 8 = 7 by decide, List.drop_append_of_le_length (by simp),
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hb_t15 : b16.take 15 = (leBytes64 w0).drop 1 ++ leBytes64 w1 := by
    rw [hb16]; have h := writeSlice_take_exact (writeSlice u16 0 s8) (leBytes64 w1) 7 (by rw [h1, leBytes64_length]; decide)
    rw [leBytes64_length, hw1_t7] at h; exact h
  refine ⟨by rw [hb16]; exact (writeSlice_length_eq (by rw [h1, leBytes64_length]; decide)).trans h1, ?_, ?_⟩
  · unfold readSlice; rw [show (b16.drop 7).take 8 = (b16.take 15).drop 7 by rw [List.drop_take],
      hb_t15, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
  · rw [show b16.take 8 = (b16.take 15).take 8 by simp [List.take_take], hb_t15, List.take_append,
      List.take_of_length_le (by simp), show 8 - ((leBytes64 w0).drop 1).length = 1 by simp]

private theorem ws_s360_hi_arm9 (u16 : List (BitVec 8)) (w0 w1 : BitVec 64) (hu : u16.length = 16) :
    let x8 := word64OfBytesLE ((leBytes64 w0).drop 1 ++ (leBytes64 w1).take 1) 0
    (writeSlice (writeSlice u16 7 (leBytes64 w1)) 0 (leBytes64 x8)).take 15 =
      (leBytes64 w0).drop 1 ++ leBytes64 w1 := by
  intro x8; set lo8 := (leBytes64 w0).drop 1 ++ (leBytes64 w1).take 1
  have hx8_len : lo8.length = 8 := by simp [lo8]
  rw [show leBytes64 x8 = lo8 from (leBytes64_word64_exact lo8 hx8_len).symm]
  have hw1_t15 : (writeSlice u16 7 (leBytes64 w1)).take 15 = u16.take 7 ++ leBytes64 w1 := by
    simpa [leBytes64_length] using writeSlice_take_exact u16 (leBytes64 w1) 7 (by rw [hu, leBytes64_length]; decide)
  have hw1_d8_t7 : ((writeSlice u16 7 (leBytes64 w1)).drop 8).take 7 = (leBytes64 w1).drop 1 := by
    rw [show ((writeSlice u16 7 (leBytes64 w1)).drop 8).take 7 = ((writeSlice u16 7 (leBytes64 w1)).take 15).drop 8 by rw [List.drop_take],
      hw1_t15, List.drop_append, List.drop_of_length_le (by simp [hu]), List.nil_append]; simp [hu]
  rw [show writeSlice (writeSlice u16 7 (leBytes64 w1)) 0 lo8 =
      (writeSlice u16 7 (leBytes64 w1)).take 0 ++ lo8 ++ (writeSlice u16 7 (leBytes64 w1)).drop (0 + lo8.length) from rfl,
    List.take_zero, List.nil_append, Nat.zero_add, hx8_len, List.take_append, hx8_len,
    List.take_of_length_le (by omega), show 15 - 8 = 7 by decide, hw1_d8_t7]
  dsimp only [lo8]; rw [List.append_assoc, List.take_append_drop]

private theorem merge_dec32_4words (base : BitVec 64) (dec32 : List (BitVec 8)) (h32 : dec32.length = 32) :
    (ptsTo base .full (leBytes64 (word64OfBytesLE (readSlice dec32 0 8) 0)) ∗
      ptsTo (base + 8#64) .full (leBytes64 (word64OfBytesLE (readSlice dec32 8 8) 0)) ∗
      ptsTo (base + 16#64) .full (leBytes64 (word64OfBytesLE (readSlice dec32 16 8) 0)) ∗
      ptsTo (base + 24#64) .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      ptsTo base .full dec32 := by
  rw [leBytes64_word64_readSlice8 dec32 0 (by omega), leBytes64_word64_readSlice8 dec32 8 (by omega),
    leBytes64_word64_readSlice8 dec32 16 (by omega), leBytes64_word64_readSlice8 dec32 24 (by omega)]
  apply Entails.of_eq
  rw [merge_pts_off (base := base) (o1 := 16) (o2 := 24) (n1 := 8) (n2 := 8) _ _
      (readSlice_length (by omega)) (readSlice_length (by omega)),
    readSlice_adj_append dec32 16 8 8 (by omega),
    merge_pts_off (base := base) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 16) _ _
      (readSlice_length (by omega)) (readSlice_length (by omega)),
    readSlice_adj_append dec32 8 8 16 (by omega),
    show ptsTo base .full (readSlice dec32 0 8) = ptsTo (base + BitVec.ofNat 64 0) .full (readSlice dec32 0 8) by simp,
    merge_pts_off (base := base) (o1 := 0) (o2 := 8) (n1 := 8) (n2 := 24) _ _
      (readSlice_length (by omega)) (readSlice_length (by omega)),
    readSlice_adj_append dec32 0 8 24 (by omega)]
  simp only [BitVec.add_zero]
  rw [show readSlice dec32 0 32 = dec32 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h32)]]

private theorem val_eq_int64 {v : Val} (h : v.ty = .int .w64) : ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x =>
    cases w
    all_goals simp [Val.ty] at h
    exact ⟨x, rfl⟩
  | _ => simp [Val.ty] at h

private theorem add_ofNat_bv64_ne_zero {n : Nat} (hn : n < 2 ^ 63) (k : BitVec 64)
    (hk : k = 1#64 ∨ k = 2#64) : ((BitVec.ofNat 64 n + k) == 0#64) = false := by
  rcases hk with rfl | rfl <;> (simp only [beq_eq_false_iff_ne]; bv_omega)

private theorem bupd_merge_uninit_pair (a1 : BitVec 64) (n1 n2 n3 : Nat)
    (hm : n1 + n2 = n3) (hle : n3 ≤ 2 ^ 64) :
    ((|==> ptsToUninit a1 n1) ∗ (|==> ptsToUninit (a1 + BitVec.ofNat 64 n1) n2)) ⊢
      |==> ptsToUninit a1 n3 :=
  StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ a1 (a1 + BitVec.ofNat 64 n1) n1 n2 n3
    Entails.rfl Entails.rfl rfl hm hle

private theorem bupd_reclaim_3_pb (p : BitVec 64) (bs : List (BitVec 8)) (h96 : bs.length = 96) :
    ((|==> ptsToUninit p 8) ∗ ptsTo (p + 8#64) .full bs ∗ (|==> ptsToUninit (p + 104#64) 120)) ⊢
      |==> ptsToUninit p 0xe0 := by
  have h1 : ((|==> ptsToUninit p 8) ∗ ptsTo (p + 8#64) .full bs) ⊢ |==> ptsToUninit p 104 :=
    StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ p (p + 8#64) 8 96 104
      Entails.rfl (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ bs 96 h96) rfl rfl (by decide)
  have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ p (p + 104#64) 104 120 0xe0
    h1 Entails.rfl rfl rfl (by decide)
  exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans h2

private theorem bupd_reclaim_a0_216 (a0 : BitVec 64) (w : BitVec 64) :
    (ptsToUninit a0 216 ∗ ptsTo (a0 + 216#64) .full (leBytes64 w) ∗ ptsToUninit (a0 + 224#64) 2088) ⊢
      |==> ptsToUninit a0 2312 := by
  have h1 : (ptsToUninit a0 216 ∗ ptsTo (a0 + 216#64) .full (leBytes64 w)) ⊢ |==> ptsToUninit a0 224 :=
    StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ a0 (a0 + 216#64) 216 8 224
      (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl)
      (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ _ 8 (leBytes64_length _)) rfl rfl (by decide)
  have h2 : (ptsToUninit a0 224 ∗ ptsToUninit (a0 + 224#64) 2088) ⊢ |==> ptsToUninit a0 2312 :=
    StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ a0 (a0 + 224#64) 224 2088 2312
      (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl)
      (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) rfl rfl (by decide)
  have h12 : (|==> ptsToUninit a0 224 ∗ ptsToUninit (a0 + 224#64) 2088) ⊢ |==> ptsToUninit a0 2312 :=
    (AtomSep.bupd_frame_r _ _).trans ((AtomSep.bupd_mono h2).trans (Entails.of_eq (AtomSep.bupd_trans _)))
  exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans ((sepConj_mono_left _ h1).trans h12)

private theorem bupd_reclaim_w8 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 :=
  StatesFromPbV2Defs.v5_ptsTo_to_uninit_len p (leBytes64 w) 8 (leBytes64_length w)

private theorem bupd_reclaim_a0_176_err (a0 : BitVec 64) (uEp dstRk rkLen : BitVec 64) :
    (ptsToUninit (a0 + 176#64) 40 ∗ ptsTo (a0 + 216#64) .full (leBytes64 uEp) ∗
      ptsTo (a0 + 224#64) .full (leBytes64 dstRk) ∗ ptsToUninit (a0 + 232#64) 8 ∗
      ptsTo (a0 + 240#64) .full (leBytes64 rkLen) ∗ ptsToUninit (a0 + 248#64) 2064) ⊢
      |==> ptsToUninit (a0 + 176#64) 2136 := by
  have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (a0 + 176#64) (a0 + 216#64) 40 8 48
    (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl)
    (bupd_reclaim_w8 (a0 + 216#64) uEp) (by bv_omega) rfl (by decide)
  have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (a0 + 176#64) (a0 + 224#64) 48 8 56
    h1 (bupd_reclaim_w8 (a0 + 224#64) dstRk) (by bv_omega) rfl (by decide)
  have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (a0 + 176#64) (a0 + 232#64) 56 8 64
    h2 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
  have h4 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (a0 + 176#64) (a0 + 240#64) 64 8 72
    h3 (bupd_reclaim_w8 (a0 + 240#64) rkLen) (by bv_omega) rfl (by decide)
  have h5 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (a0 + 176#64) (a0 + 248#64) 72 2064 2136
    h4 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
  exact (show _ ⊢ (((((ptsToUninit (a0 + 176#64) 40 ∗ ptsTo (a0 + 216#64) .full (leBytes64 uEp)) ∗
      ptsTo (a0 + 224#64) .full (leBytes64 dstRk)) ∗ ptsToUninit (a0 + 232#64) 8) ∗
      ptsTo (a0 + 240#64) .full (leBytes64 rkLen)) ∗ ptsToUninit (a0 + 248#64) 2064) by sep_perm).trans h5

private theorem bupd_reclaim_a0_248_decErr (a0 : BitVec 64) (derr : CryptoVerification.LibsignalSpqrV1.PolynomialError) :
    (ptsToUninit (a0 + 248#64) 1152 ∗ ptsToUninit (a0 + 1400#64) 40 ∗
      ptsToUninit (a0 + 1440#64) 456 ∗ ptsTo (a0 + 1896#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (a0 + 1904#64) .full [polyErrTagByte derr] ∗ ptsToUninit (a0 + 1905#64) 391 ∗
      ptsToUninit (a0 + 2296#64) 16) ⊢ |==> ptsToUninit (a0 + 248#64) 2064 := by
  have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (a0 + 248#64) (a0 + 1400#64) 1152 40 1192
    (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl)
    (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
  have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (a0 + 248#64) (a0 + 1440#64) 1192 456 1648
    h1 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
  have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (a0 + 248#64) (a0 + 1896#64) 1648 8 1656
    h2 (bupd_reclaim_w8 (a0 + 1896#64) vecNoneNicheWord) (by bv_omega) rfl (by decide)
  have h4 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (a0 + 248#64) (a0 + 1904#64) 1656 1 1657
    h3 (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len (a0 + 1904#64) [polyErrTagByte derr] 1 rfl) (by bv_omega) rfl (by decide)
  have h5 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (a0 + 248#64) (a0 + 1905#64) 1657 391 2048
    h4 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
  have h6 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (a0 + 248#64) (a0 + 2296#64) 2048 16 2064
    h5 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
  exact (show _ ⊢ ((((((ptsToUninit (a0 + 248#64) 1152 ∗ ptsToUninit (a0 + 1400#64) 40) ∗
      ptsToUninit (a0 + 1440#64) 456) ∗ ptsTo (a0 + 1896#64) .full (leBytes64 vecNoneNicheWord)) ∗
      ptsTo (a0 + 1904#64) .full [polyErrTagByte derr]) ∗ ptsToUninit (a0 + 1905#64) 391) ∗
      ptsToUninit (a0 + 2296#64) 16) by sep_perm).trans h6

private theorem bupd_reclaim_a0_168_mk (a0 : BitVec 64) (dstMk : BitVec 64) :
    (ptsToUninit a0 168 ∗ ptsTo (a0 + 168#64) .full (leBytes64 dstMk) ∗
      (|==> ptsToUninit (a0 + 176#64) 2136)) ⊢ |==> ptsToUninit a0 2312 := by
  have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ a0 (a0 + 168#64) 168 8 176
    (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl)
    (bupd_reclaim_w8 (a0 + 168#64) dstMk) rfl rfl (by decide)
  have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ a0 (a0 + 176#64) 176 2136 2312
    h1 Entails.rfl rfl rfl (by decide)
  exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans h2

private theorem evalOvf_addU_niche1 :
    (ProofLib.V4.evalOvfPred .addU .w64 vecNoneNicheWord 3#64 && vecNoneNicheWord + 3#64 != 0#64) = true := by
  decide

private theorem evalOvf_addU_niche2 :
    (ProofLib.V4.evalOvfPred .addU .w64 nicheMinus2Word 3#64 && nicheMinus2Word + 3#64 != 0#64) = true := by
  decide

private theorem evalOvf_addU_lt63 {n : Nat} (hn : n < 2 ^ 63) :
    (ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 n) 3#64 && BitVec.ofNat 64 n + 3#64 != 0#64) = false := by
  have h : ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 n) 3#64 = false := by
    dsimp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]
    simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat]
    omega
  rw [h]; rfl

private theorem ult_add2_niche1 : (vecNoneNicheWord + 2#64).ult 2#64 = true := by decide
private theorem ult_add2_niche2 : (nicheMinus2Word + 2#64).ult 2#64 = true := by decide
private theorem ult_add2_lt63 {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 2#64).ult 2#64 = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not]
  bv_omega

private abbrev baseB {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : StatesV5Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) spqrFn2Live)
    (pa sa : Nat) : SepProp :=
  ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
    (|==> ptsToUninit c.pbPtr 0xe0) ∗ m.Heap pa sa

local macro "v5_call_dealloc_bupd " m:term "," ptr:term "," sz:term "," pa:term "," sa:term ","
    huB:ident "," hblk:ident "," hheap:ident "," hne:term : tactic =>
  `(tactic| (
    ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
      (spec := StatesFromPbV2Defs.deallocV5Spec $m $ptr $sz $pa $sa) ⟨$ptr, $sz, $pa, $sa, rfl⟩)
    ipm goal split left [$huB:ident, $hblk:ident, $hheap:ident]
    · dsimp only [StatesFromPbV2Defs.deallocV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ProofLib.V4.Val.as64]
      ipm update _hu from hyp $huB:ident
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal split left []
      · ipm goal pure; exact ⟨by bv_omega, $hne⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [StatesFromPbV2Defs.deallocV5Spec]
    ipm have [pure _hrets, $hheap:ident] from hyp _hPost; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]))

private theorem stage_merge_s250_R (a0 : BitVec 64) (u250 bs : List (BitVec 8)) (o : Nat)
    (hu250 : u250.length = 32) (hbnd : o + 232 ≤ bs.length) :
    (ptsTo (a0 + 584#64) .full u250 ∗
      ptsTo (a0 + 616#64) .full (leBytes128 (word128OfBytesLE (readSlice bs o 16) 0)) ∗
      ptsTo (a0 + 632#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 16) 16) 0)) ∗
      ptsTo (a0 + 648#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 32) 16) 0)) ∗
      ptsTo (a0 + 664#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 48) 16) 0)) ∗
      ptsTo (a0 + 680#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 64) 16) 0)) ∗
      ptsTo (a0 + 696#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 80) 16) 0)) ∗
      ptsTo (a0 + 712#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 96) 16) 0)) ∗
      ptsTo (a0 + 728#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 112) 16) 0)) ∗
      ptsTo (a0 + 744#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 128) 16) 0)) ∗
      ptsTo (a0 + 760#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 144) 16) 0)) ∗
      ptsTo (a0 + 776#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 160) 16) 0)) ∗
      ptsTo (a0 + 792#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 176) 16) 0)) ∗
      ptsTo (a0 + 808#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 192) 16) 0)) ∗
      ptsTo (a0 + 824#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 208) 16) 0)) ∗
      ptsTo (a0 + 840#64) .full (leBytes64 (word64OfBytesLE (readSlice bs (o + 224) 8) 0))) ⊢
      ptsTo (a0 + 584#64) .full (u250 ++ readSlice bs o 232) := by
  refine (Entails.of_eq ?_).trans (v2_stage_merge_s250_L a0 u250 bs o hu250 hbnd)
  simp only [sepConj_assoc]

/-! ## 1. Arm 5 (`NoHeaderReceived`, `B56`) -/

section Arm5Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV5Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) spqrFn2Live)

private abbrev OptUcNoHdrFlat (m : MallocngIface onExit pl)
    (ouc : Option V1State.Unchunked.NoHeaderReceived) (uc56 : List (BitVec 8)) (H : SepProp) : Prop :=
  match ouc with
  | none => word64OfBytesLE (readSlice uc56 0 8) 0 = nicheMinus2Word ∧ H = emp
  | some u =>
      word64OfBytesLE (readSlice uc56 48 8) 0 = u.epoch ∧
      match u.auth with
      | none => word64OfBytesLE (readSlice uc56 0 8) 0 = vecNoneNicheWord ∧ H = emp
      | some a =>
          ∃ cRk cMk bRk bMk, VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
            word64OfBytesLE (readSlice uc56 0 8) 0 = BitVec.ofNat 64 cRk ∧
            word64OfBytesLE (readSlice uc56 8 8) 0 = bRk ∧
            word64OfBytesLE (readSlice uc56 16 8) 0 = BitVec.ofNat 64 a.rootKey.length ∧
            word64OfBytesLE (readSlice uc56 24 8) 0 = BitVec.ofNat 64 cMk ∧
            word64OfBytesLE (readSlice uc56 32 8) 0 = bMk ∧
            word64OfBytesLE (readSlice uc56 40 8) 0 = BitVec.ofNat 64 a.macKey.length ∧
            H = (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk)

private theorem arm5_err_299 (x26 x25 : BitVec 64) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) :
    (baseB c pa sa ∗ SpqrErrWitness x26 vecNoneNicheWord x25 err ∗
      (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 299 [.int .w64 c.sretPtr, .int .w64 x25, .int .w64 x26] := by
  dsimp only [baseB, sretInitOwn]
  rw [hok.1]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hwit, [ha0B, ha1B]]]
  ipm have [hs32, ⟨pure tail, pure htail, hsTail⟩] from hyp hsretU
  v5_split_u hs32, c.sretPtr, [8, 8, 8, 8] => [hs0, [hs8, [hs16, hs24]]]
  v5_step_jmp
  ipm update hpb from hyp hpbB
  ipm update ha0 from hyp ha0B
  ipm update ha1 from hyp ha1B
  have hpack := pack_spqrErr_3u64 (c.sretPtr + 8#64) x26 vecNoneNicheWord x25 err
    (add_ofNat_bound c.hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hpack
  ipm have herrO consuming [hs8, hs16, hs24, hwit] by hpack
  ipm goal apply by (wp_err_441 c err tail pa sa hok.1 htail hok.2.1 hok.2.2)
  ipm frame!

private theorem arm5_drop_pts_292 (x26 x25 : BitVec 64) (err : Error) (d : PolynomialDecoder)
    (capPts : Nat) (bufPts : BitVec 64) (pa sa : Nat) (hok : c.errOk err pa sa)
    (hc59 : capPts < 2 ^ 59) (hle : d.pts.length ≤ capPts) (hne : bufPts ≠ 0#64) :
    (baseB c pa sa ∗ IteNestedBuf m bufPts d.pts capPts ∗
      SpqrErrWitness x26 vecNoneNicheWord x25 err ∗
      (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 292 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 capPts), .int .w64 x25,
        .int .w64 bufPts, .int .w64 (BitVec.ofNat 64 d.pts.length), .int .w64 x26] := by
  have h297 : (baseB c pa sa ∗ SpqrErrWitness x26 vecNoneNicheWord x25 err ∗
      (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8) ∗
      (if capPts = 0 then emp else (|==> ptsToUninit bufPts (24 * capPts)) ∗ m.Block bufPts (24 * capPts))) ⊢
      SWP c 297 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 capPts), .int .w64 x25,
        .int .w64 bufPts, .int .w64 x26] := by
    dsimp only [baseB]
    ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hwit, [ha0B, [ha1B, hrem]]]]
    v5_auto_ops
    by_cases hc0 : capPts = 0
    · ipm have pure _hTriv consuming [hrem] by
        ((ite_emp_eq_zero hc0).trans (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true hc0)
      ipm goal apply by (arm5_err_299 c x26 x25 err pa sa hok)
      dsimp only [baseB]; ipm frame!
    · ipm have [huB, hblk] consuming [hrem] by (ite_emp_ne_zero hc0)
      v5_br_false (ofNat64_beq_zero_false (by omega) hc0)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := StatesFromPbV2Defs.deallocV5Spec m bufPts (24 * capPts) pa sa)
        ⟨bufPts, 24 * capPts, pa, sa, rfl⟩)
      ipm goal split left [huB, hblk, hheap]
      · dsimp only [StatesFromPbV2Defs.deallocV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
          List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ProofLib.V4.Val.as64]
        ipm update hu from hyp huB
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, hne⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [StatesFromPbV2Defs.deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      ipm goal apply by (arm5_err_299 c x26 x25 err pa sa hok)
      dsimp only [baseB]; ipm frame!
  dsimp only [baseB]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hnv, [hwit, [ha0B, ha1B]]]]
  v5_auto_ops
  by_cases hlen0 : d.pts.length = 0
  · v5_br_true (ofNat64_beq_zero_true hlen0)
    ipm have hrem consuming [hnv] by (show IteNestedBuf m bufPts d.pts capPts ⊢
        (if capPts = 0 then emp else (|==> ptsToUninit bufPts (24 * capPts)) ∗ m.Block bufPts (24 * capPts)) by
      dsimp only [IteNestedBuf, NestedVecHeap]
      ipm enter as [pure _, hbody]
      by_cases hc0 : capPts = 0
      · simp only [hc0, ↓reduceIte]; ipm goal exact hbody
      · simp only [hc0, ↓reduceIte]
        cases hpts : d.pts with
        | nil =>
          simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
          dsimp only [SpqrByteVecSliceOwn]; rw [Nat.mul_comm capPts 24, emp_sepConj]
          ipm have [hu, hblk] from hyp hbody
          ipm have huB consuming [hu] by (AtomSep.bupd_intro _)
          ipm frame!
        | cons _ _ => simp [hpts] at hlen0)
    ipm goal apply by h297
    dsimp only [baseB]; ipm frame!
  · v5_br_false (ofNat64_beq_zero_false (by omega) hlen0)
    have hcNe : capPts ≠ 0 := by omega
    ipm have [hslice, [htailU, hblk]] consuming [hnv] by
      (show IteNestedBuf m bufPts d.pts capPts ⊢
          SpqrByteVecSliceOwn m.Block bufPts .full d.pts ∗
            ptsToUninit (bufPts + BitVec.ofNat 64 (24 * d.pts.length)) (24 * (capPts - d.pts.length)) ∗
            m.Block bufPts (24 * capPts) by
        dsimp only [IteNestedBuf, NestedVecHeap]; simp only [hcNe, ↓reduceIte]
        rw [Nat.mul_comm d.pts.length 24, Nat.mul_comm (capPts - d.pts.length) 24, Nat.mul_comm capPts 24]
        ipm enter as [pure _, hbody]; ipm goal exact hbody)
    v5_step_jmp
    have hloop : ∀ (vs : List (List (BitVec 8))) (base : BitVec 64) (R : SepProp),
        vs ≠ [] → 24 * vs.length < 2 ^ 64 →
        (((|==> ptsToUninit base (24 * vs.length)) ∗ R ∗ m.Heap pa sa) ⊢
          SWP c 297 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 capPts), .int .w64 x25,
            .int .w64 bufPts, .int .w64 x26]) →
        (SpqrByteVecSliceOwn m.Block base .full vs ∗ m.Heap pa sa ∗ R) ⊢
          SWP c 295 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 capPts), .int .w64 x25,
            .int .w64 (base + 8#64), .int .w64 bufPts, .int .w64 (BitVec.ofNat 64 vs.length),
            .int .w64 x26] := by
      intro vs
      induction vs with
      | nil => intro _ _ hne'; exact absurd rfl hne'
      | cons v vs' ih =>
        intro base R _ hlen' hExit
        dsimp only [SpqrByteVecSliceOwn, List.length_cons]
        ipm enter as [[hv, hrest], [hheap, hR]]
        dsimp only [SpqrByteVecOwn, ptsToU64]
        ipm have ⟨pure capV, pure ptrV, pure hvp, hcapP, hptrP, hlenP, hbufV⟩ from hyp hv
        rcases hvp with ⟨_, hvLe, hvCap63, hvNe, hvBnd⟩
        v5_auto_ops
        have hstepDone : ((|==> ptsToUninit base 24) ∗ SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗
            m.Heap pa sa ∗ R) ⊢
            SWP c 294 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 capPts), .int .w64 x25,
              .int .w64 (base + 8#64), .int .w64 bufPts, .int .w64 (BitVec.ofNat 64 (vs'.length + 1)),
              .int .w64 x26] := by
          ipm enter as [h24B, [hrest', [hheap', hR']]]
          v5_auto_ops
          cases vs' with
          | nil =>
            dsimp only [List.length_nil, SpqrByteVecSliceOwn]
            v5_br_t
            ipm goal apply by hExit
            dsimp only [List.length_cons, List.length_nil]; ipm frame!
          | cons v2 vs2 =>
            have hne1 : (BitVec.ofNat 64 ((v2 :: vs2).length + 1) == 1#64) = false := by
              simp only [beq_eq_false_iff_ne, List.length_cons] at hlen' ⊢; bv_omega
            v5_br_false hne1
            have hsub1 : BitVec.ofNat 64 (vs2.length + 1 + 1) - { toFin := ⟨1, by decide⟩ } =
                BitVec.ofNat 64 (vs2.length + 1) := by bv_omega
            have hadd24 : base + 8#64 + { toFin := ⟨24, by decide⟩ } = base + 24#64 + 8#64 := by bv_omega
            dsimp only [List.length_cons]
            rw [hsub1, hadd24]
            ipm goal apply by (ih (base + 24#64) ((|==> ptsToUninit base 24) ∗ R) (by simp)
              (by simp at hlen' ⊢; omega) ?_)
            · ipm frame!
            · ipm enter as [huTailB, [[h24B', hR''], hheap'']]
              ipm have huAllB consuming [h24B', huTailB] by
                (bupd_merge_uninit_pair base 24 (24 * (v2 :: vs2).length) (24 * (v :: v2 :: vs2).length)
                  (by simp only [List.length_cons]; omega) (by simp at hlen' ⊢; omega))
              ipm goal apply by hExit; ipm frame!
        have h24B_lem : (ptsTo base .full (leBytes64 (BitVec.ofNat 64 capV)) ∗
            ptsTo (base + 8#64) .full (leBytes64 ptrV) ∗
            ptsTo (base + 16#64) .full (leBytes64 (BitVec.ofNat 64 v.length))) ⊢ |==> ptsToUninit base 24 := by
          have h12 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ base (base + 8#64) 8 8 16
            (bupd_reclaim_w8 base (BitVec.ofNat 64 capV))
            (bupd_reclaim_w8 (base + 8#64) ptrV) rfl rfl (by decide)
          have h123 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ base (base + 16#64) 16 8 24
            h12 (bupd_reclaim_w8 (base + 16#64) (BitVec.ofNat 64 v.length)) rfl rfl (by decide)
          exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans h123
        by_cases hcV : capV = 0
        · ipm have pure _hTriv consuming [hbufV] by
            ((show (if capV = 0 then emp else ptsTo ptrV .full v ∗
                (if Dfrac.full = Dfrac.full then ptsToUninit (ptrV + BitVec.ofNat 64 v.length) (capV - v.length) ∗ m.Block ptrV capV else emp)) ⊢ emp by
              simp only [hcV, ↓reduceIte]; exact Entails.rfl).trans (Entails.of_eq (AtomSep.pure_true).symm))
          v5_br_true (ofNat64_beq_zero_true hcV)
          ipm have h24B consuming [hcapP, hptrP, hlenP] by h24B_lem
          ipm goal apply by hstepDone; ipm frame!
        · ipm have [hvBs, [hvTail, hvBlk]] consuming [hbufV] by
            (show (if capV = 0 then emp else ptsTo ptrV .full v ∗
                (if Dfrac.full = Dfrac.full then ptsToUninit (ptrV + BitVec.ofNat 64 v.length) (capV - v.length) ∗ m.Block ptrV capV else emp)) ⊢
                ptsTo ptrV .full v ∗ ptsToUninit (ptrV + BitVec.ofNat 64 v.length) (capV - v.length) ∗ m.Block ptrV capV by
              simp only [hcV, ↓reduceIte]; exact Entails.rfl)
          v5_br_false (ofNat64_beq_zero_false hvCap63 hcV)
          v5_auto_ops
          have hvAllB : (ptsTo ptrV .full v ∗ ptsToUninit (ptrV + BitVec.ofNat 64 v.length) (capV - v.length)) ⊢
              |==> ptsToUninit ptrV capV :=
            StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ ptrV (ptrV + BitVec.ofNat 64 v.length) v.length (capV - v.length) capV
              (ptsTo_uninit_of_full ptrV v) (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) rfl (by omega) (by omega)
          ipm have hvU2B consuming [hvBs, hvTail] by hvAllB
          v5_call_dealloc_bupd m, ptrV, capV, pa, sa, hvU2B, hvBlk, hheap, hvNe
          v5_auto_steps; v5_jump_fast
          ipm have h24B consuming [hcapP, hptrP, hlenP] by h24B_lem
          ipm goal apply by hstepDone; ipm frame!
    ipm goal apply by (hloop d.pts bufPts
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        (|==> ptsToUninit c.pbPtr 0xe0) ∗ SpqrErrWitness x26 vecNoneNicheWord x25 err ∗
        (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8) ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (24 * d.pts.length)) (24 * (capPts - d.pts.length)) ∗
        m.Block bufPts (24 * capPts))
      (by intro h; simp [h] at hlen0) (by omega) ?_)
    · ipm frame!
    · ipm enter as [hu1B, [[pers hctx', [h8', [hsret', [hpbB', [hwit', [ha0B', [ha1B', [htailU', hblk']]]]]]]], hheap']]
      ipm have htailB consuming [htailU'] by (AtomSep.bupd_intro _)
      ipm have huAllB consuming [hu1B, htailB] by
        (bupd_merge_uninit_pair bufPts (24 * d.pts.length) (24 * (capPts - d.pts.length)) (24 * capPts)
          (by omega) (by omega))
      ipm goal apply by h297
      dsimp only [baseB]; simp only [hcNe, ↓reduceIte]; ipm frame!

private theorem arm5_err_291 (v : V1State.Chunked.NoHeaderReceived) (x25 w08 : BitVec 64)
    (dec32 : List (BitVec 8)) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (baseB c pa sa ∗ OptDecHeap m.Block v.receivingHdr w08 dec32 ∗
      (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 291 [.int .w64 c.sretPtr, .int .w64 w08, .int .w64 x25,
        .int .w64 (word64OfBytesLE (readSlice dec32 0 8) 0),
        .int .w64 (word64OfBytesLE (readSlice dec32 8 8) 0), .int .w64 0#64] := by
  dsimp only [baseB]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hdec, [ha0B, ha1B]]]
  cases hrh : v.receivingHdr with
  | none =>
    dsimp only [OptDecHeap]; ipm have pure hw0 from hyp hdec; subst hw0
    v5_auto_ops; v5_br_t
    ipm goal apply by (arm5_err_299 c 0#64 x25 .stateDecode pa sa hok)
    dsimp only [baseB]; ipm frame [hctx, h8, hsretU, hpbB, hheap, ha0B, ha1B]
    ipm goal apply by (spqrErrWitness_stateDecode _ _); ipm goal pure
  | some rhdr =>
    ipm have ⟨pure capPts, pure bufPts, pure hdP, hnest⟩ consuming [hdec] by
      (unpack_optDecHeap_some m rhdr w08 dec32)
    rcases hdP with ⟨hc59, hle, hne, rfl, hd0, hd8, _, _⟩
    rw [hd0, hd8]
    v5_auto_ops
    v5_br_false (add_ofNat_bv64_ne_zero (by omega) 1#64 (Or.inl rfl))
    ipm goal apply by (arm5_drop_pts_292 c 0#64 x25 .stateDecode rhdr capPts bufPts pa sa hok hc59 hle hne)
    dsimp only [baseB]; ipm frame [hctx, h8, hsretU, hpbB, hheap, hnest, ha0B, ha1B]
    ipm goal apply by (spqrErrWitness_stateDecode _ _); ipm goal pure

private theorem arm5_err_mk (b : Nat) (dstMk : BitVec 64) (mk : List (BitVec 8)) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) (hb : b = 352 ∨ b = 451) :
    (baseB c pa sa ∗ ClonedVecBuf m dstMk mk ∗ W0 c.a0 168 dstMk ∗
      ptsToUninit c.a0 168 ∗ (|==> U0 c.a0 176 2136) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c b [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 mk.length)] := by
  dsimp only [baseB, W0, U0]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hmk, [h168, [ha0a, [ha0bB, ha1B]]]]]
  have h452 : (baseB c pa sa ∗ (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 452 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 mk.length)] := by
    dsimp only [baseB]
    ipm enter as [[pers hctx', [h8', [hsretU', [hpbB', hheap']]]], [ha0B, ha1B]]
    v5_step_jmp
    ipm goal apply by (arm5_err_299 c 0#64 _ .stateDecode pa sa hok)
    dsimp only [baseB]; ipm frame [hctx', h8', hsretU', hpbB', hheap', ha0B, ha1B]
    ipm goal apply by (spqrErrWitness_stateDecode _ _); ipm goal pure
  rcases hb with rfl | rfl
  · v5_auto_ops
    by_cases h0 : mk.length = 0
    · ipm have pure _hTriv consuming [hmk] by
        ((show ClonedVecBuf m dstMk mk ⊢ emp by
            dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]; exact pure_sepConj_elim_left fun _ => Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true h0)
      ipm have ha0B consuming [ha0a, h168, ha0bB] by (bupd_reclaim_a0_168_mk c.a0 dstMk)
      ipm goal apply by h452; dsimp only [baseB]; ipm frame!
    · ipm have [pure hmkP, [hBs, hBlk]] consuming [hmk] by
        (show ClonedVecBuf m dstMk mk ⊢
            ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + mk.length ≤ 2 ^ 64 ∧ mk.length < 2 ^ 63⌝ ∗
              ptsTo dstMk .full mk ∗ m.Block dstMk mk.length by
          dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]; exact Entails.rfl)
      v5_br_false (ofNat64_beq_zero_false hmkP.2.2 h0)
      v5_auto_ops
      ipm have huB consuming [hBs] by (ptsTo_uninit_of_full dstMk mk)
      v5_call_dealloc_bupd m, dstMk, mk.length, pa, sa, huB, hBlk, hheap, hmkP.1
      v5_auto_steps; v5_jump_fast
      ipm have ha0B consuming [ha0a, h168, ha0bB] by (bupd_reclaim_a0_168_mk c.a0 dstMk)
      ipm goal apply by (arm5_err_299 c 0#64 _ .stateDecode pa sa hok)
      dsimp only [baseB]; ipm frame [hctx, h8, hsretU, hpbB, hheap, ha0B, ha1B]
      ipm goal apply by (spqrErrWitness_stateDecode _ _); ipm goal pure
  · v5_auto_ops
    by_cases h0 : mk.length = 0
    · ipm have pure _hTriv consuming [hmk] by
        ((show ClonedVecBuf m dstMk mk ⊢ emp by
            dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]; exact pure_sepConj_elim_left fun _ => Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_false (show (BitVec.ofNat 64 mk.length != 0#64) = false by simp [h0])
      ipm have ha0B consuming [ha0a, h168, ha0bB] by (bupd_reclaim_a0_168_mk c.a0 dstMk)
      ipm goal apply by h452; dsimp only [baseB]; ipm frame!
    · ipm have [pure hmkP, [hBs, hBlk]] consuming [hmk] by
        (show ClonedVecBuf m dstMk mk ⊢
            ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + mk.length ≤ 2 ^ 64 ∧ mk.length < 2 ^ 63⌝ ∗
              ptsTo dstMk .full mk ∗ m.Block dstMk mk.length by
          dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]; exact Entails.rfl)
      v5_br_true (ofNat64_bne_zero_true hmkP.2.2 h0)
      v5_auto_ops
      ipm have huB consuming [hBs] by (ptsTo_uninit_of_full dstMk mk)
      v5_call_dealloc_bupd m, dstMk, mk.length, pa, sa, huB, hBlk, hheap, hmkP.1
      v5_auto_steps; v5_jump_fast
      ipm have ha0B consuming [ha0a, h168, ha0bB] by (bupd_reclaim_a0_168_mk c.a0 dstMk)
      ipm goal apply by (arm5_err_299 c 0#64 _ .stateDecode pa sa hok)
      dsimp only [baseB]; ipm frame [hctx, h8, hsretU, hpbB, hheap, ha0B, ha1B]
      ipm goal apply by (spqrErrWitness_stateDecode _ _); ipm goal pure

set_option maxRecDepth 4096 in
private theorem arm5_ok_289 (v : V1State.Chunked.NoHeaderReceived)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (rhdr : PolynomialDecoder) (dec : PolyDecoder) (cap0 : Nat)
    (dstRk dstMk x27 x22 wa1 : BitVec 64) (v4_in : BitVec 128) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (pa sa : Nat)
    (hpb : c.pb.innerState = some (.noHeaderReceived v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrhdr : v.receivingHdr = some rhdr) (hptsN : rhdr.ptsNeeded = 0x30#32)
    (hdec : PolyDecoder.fromPb (pbToProtoPolyDecoder rhdr) = .ok (.ok dec))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (baseB c pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 168 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 u.epoch ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 8 ∗ W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗
      U0 c.a0 248 1648 ∗ W0 c.a0 1896 (BitVec.ofNat 64 cap0) ∗ P0 c.a0 1904 mid376 ∗
      W0 c.a0 2280 (BitVec.ofNat 64 dec.ptsNeeded) ∗ W0 c.a0 2288 wDone ∗
      U0 c.a0 2296 16 ∗ ptsTo c.a1 .full (leBytes64 wa1)) ⊢
      SWP c 289 [.v128 v4_in, .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 x22,
        .int .w64 (c.allocaBase 0 + 1904#64), .int .w64 x27, .int .w64 dstRk,
        .int .w64 (BitVec.ofNat 64 cap0)] := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.noHeaderReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.mk
        { epoch := u.epoch, auth := Authenticator.fromPb a } dec)) := by
    simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
      hrhdr, hptsN, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb,
      hauth, decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hdec,
      StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
  dsimp only [baseB, sretInitOwn, W0, U0, P0]
  rw [hres]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hcrk, [hcmk, [hcore, [ha0_0, [h168,
    [ha0_176, [h216, [h224, [h232u, [h240, [ha0_248, [h1896, [hmidP, [h2280, [h2288, [hg2296, ha1]]]]]]]]]]]]]]]]]
  v5_split_u ha0_0, c.a0, [140, 4, 16, 8] => [hg0, [hb94u, [hg144, hwa8u]]]
  v5_split_uo ha0_176, c.a0, 176, [4, 4, 8, 16, 8] => [hg176, [h180u, [h184u, [hg192, hwd8u]]]]
  v5_split_uo ha0_248, c.a0, 248, [328, 8, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 8, 8, 24, 8, 16, 992] =>
    [hs100u, [hg576, [hu250u, [h616u, [h632u, [h648u, [h664u, [h680u, [h696u, [h712u, [h728u, [h744u,
      [h760u, [h776u, [h792u, [h808u, [h824u, [h840u, [hg848, [h856u, [hu360mu, [h888u, hg904]]]]]]]]]]]]]]]]]]]]]]
  v5_enter
  ipm update ⟨pure b94, pure hb94, hb94⟩ from hyp hb94u
  ipm update ⟨pure wa8bs, pure hwa8bs, hwa8p⟩ from hyp hwa8u
  ipm update ⟨pure wd8bs, pure hwd8bs, hwd8p⟩ from hyp hwd8u
  ipm update ⟨pure s100, pure hs100, hs100⟩ from hyp hs100u
  ipm update ⟨pure u250, pure hu250, hu250⟩ from hyp hu250u
  ipm update ⟨pure u360lo, pure hu360lo, h856⟩ from hyp h856u
  ipm update ⟨pure u360m, pure hu360m, hu360m⟩ from hyp hu360mu
  ipm update ⟨pure u360hi, pure hu360hi, h888⟩ from hyp h888u
  v5_auto_steps; v5_jump_fast
  v5_step_jmp
  rename_i _v1 _hv1 _v2 _hv2
  obtain ⟨_, rfl⟩ := val_eq_int64 _hv1
  obtain ⟨_, rfl⟩ := val_eq_int64 _hv2
  obtain ⟨_, rfl⟩ := val_eq_int64 ‹_v.ty = .int .w64›
  ipm update hpbU from hyp hpbB
  ipm have hs250 consuming [hu250, h616u, h632u, h648u, h664u, h680u, h696u, h712u, h728u, h744u,
    h760u, h776u, h792u, h808u, h824u, h840u] by (stage_merge_s250_R c.a0 u250 mid376 96 hu250 (by omega))
  set b856 := writeSlice (writeSlice u360lo 15 (leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)))
      0 (leBytes128 (word128OfBytesLE (readSlice mid376 73 16) 0))
  set b888 := writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)))
      7 (leBytes64 (word64OfBytesLE (readSlice mid376 56 8) 0))
  have hb856_len : b856.length = 24 := by
    have h1 := writeSlice_length_eq (xs := u360lo) (ys := leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)) (off := 15) (by rw [hu360lo, leBytes64_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360lo, leBytes128_length]; decide)).trans (h1.trans hu360lo)
  have hb888_len : b888.length = 16 := by
    have h1 := writeSlice_length_eq (xs := u360hi) (ys := leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)) (off := 0) (by rw [hu360hi, leBytes64_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360hi, leBytes64_length]; decide)).trans (h1.trans hu360hi)
  ipm have hs360 consuming [h856, hu360m, h888] by
    (v2_stage_merge_s360 c.a0 b856 u360m b888 hb856_len hu360m hb888_len)
  have hdec4 := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hdec4
  ipm have hdec400 consuming [h1896, hmidP, h2280, h2288] by hdec4
  ipm update [hs770, hg1936] consuming [hdec400, hg2296] by
    (v2_split_400_to_s770 c.a0
      (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone)
      (by simp [hmid]))
  v5_reclaim [h168 hg176] => hg168
  v5_reclaim [h216 h224] => hg216
  v5_reclaim [h240] => h240u
  rw [leBytes64_word64_exact _ hwa8bs, leBytes64_word64_exact _ hwd8bs]
  set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 72 1).headD 0#8))
  set s250 := u250 ++ readSlice mid376 96 232
  set s360 := b856 ++ u360m ++ b888
  set s770 := (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone).take 40
  have hs250_len : s250.length = 264 := by simp [s250, hu250, readSlice_length (show 96 + 232 ≤ mid376.length by omega)]
  have hs360_len : s360.length = 48 := by simp [s360, hb856_len, hu360m, hb888_len]
  have hs770_len : s770.length = 40 := by simp [s770, List.length_take, hmid]
  have ha864 : c.allocaBase 0 + 864#64 = c.a0 + 856#64 := by dsimp only [StatesV5Ctx.a0]; bv_omega
  have ha592 : c.allocaBase 0 + 592#64 = c.a0 + 584#64 := by dsimp only [StatesV5Ctx.a0]; bv_omega
  rw [ha864, ha592]
  ipm goal apply by (wp_ok_429 c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE wa8bs 0) bbc (BitVec.ofNat 64 dec.ptsNeeded) (word64OfBytesLE wd8bs 0)
    (word64OfBytesLE (readSlice mid376 344 8) 0) s100 s250 s360 s770 (word64OfBytesLE (readSlice mid376 360 8) 0)
    (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
    pa sa hb94 (leBytes32_length _) hs100 hs250_len hs360_len hs770_len hpa hsa ?_)
  · dsimp only [V2OkStageGaps, V2OkStageOwn] at *; ipm frame!
  · rw [hres]
    let rb0 : MachineRegs := { (default : MachineRegs) with
      x1 := word64OfBytesLE (readSlice mid376 0 8) 0
      x0 := word64OfBytesLE (readSlice mid376 8 8) 0
      x3 := word64OfBytesLE (readSlice mid376 16 8) 0
      x6 := BitVec.zeroExtend 64 ((readSlice mid376 24 1).headD 0#8)
      x28 := BitVec.zeroExtend 64 (word32OfBytesLE (readSlice mid376 25 4) 0) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice mid376 29 2) 0) |||
          BitVec.zeroExtend 32 ((readSlice mid376 31 1).headD 0#8) <<< (({ toFin := ⟨16, by decide⟩ } : BitVec 32).toNat % 32)) <<<
            (({ toFin := ⟨32, by decide⟩ } : BitVec 64).toNat % 64)
      simd := { (default : SimdRegs) with v3 := word128OfBytesLE (readSlice mid376 32 16) 0 }
      x21 := BitVec.zeroExtend 64 ((readSlice mid376 48 1).headD 0#8)
      x4 := word64OfBytesLE (readSlice mid376 64 8) 0 }
    have ht23 : s360.take 23 = readSlice mid376 73 23 := by
      dsimp only [s360]; rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      exact ws_s360_lo_rev_take23 u360lo mid376 73 hu360lo (by omega)
    have hr15 : readSlice s360 0x20 15 = readSlice mid376 49 15 := by
      rw [show readSlice s360 0x20 15 = (s360.drop 32).take 15 from rfl]; dsimp only [s360, b888]
      rw [List.drop_append, show (b856 ++ u360m).length = 32 by simp [hb856_len, hu360m],
        List.drop_of_length_le (by simp [hb856_len, hu360m]), List.nil_append, Nat.sub_self, List.drop_zero,
        leBytes64_word64_readSlice8 mid376 49 (by omega), leBytes64_word64_readSlice8 mid376 56 (by omega)]
      exact (ws_s360_hi_take15 u360hi mid376 49 hu360hi (by omega)).2
    have hd20 : s250.drop 0x20 = readSlice mid376 96 232 := by
      dsimp only [s250]; rw [List.drop_append, hu250, List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero]
    have hmid_eq : sretBytes048_190 rb0 bbc s250 s360 ++
        (leBytes64 (word64OfBytesLE (readSlice mid376 328 8) 0) ++
        (leBytes64 (word64OfBytesLE (readSlice mid376 336 8) 0) ++
        (leBytes64 (word64OfBytesLE (readSlice mid376 344 8) 0) ++
        (leBytes64 (word64OfBytesLE (readSlice mid376 352 8) 0) ++
        (leBytes64 (word64OfBytesLE (readSlice mid376 360 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice mid376 368 8) 0)))))) = mid376 := by
      have hx28_eq : rb0.x28 = (word32OfBytesLE (readSlice mid376 25 4) 0).zeroExtend 64 |||
          ((BitVec.truncate 32 ((word16OfBytesLE (readSlice mid376 29 2) 0).zeroExtend 64 |||
            (((readSlice mid376 31 1).getD 0 0#8).zeroExtend 32 <<< 16).zeroExtend 64)).zeroExtend 64 <<< 32) := by
        dsimp only [rb0]; rw [list_headD_eq_getD0]; exact v2_x28_eq_v1_x28 _ _ _
      dsimp only [sretBytes048_190, sretBytes060_190, sretBytes090_190]; rw [hx28_eq]; dsimp only [rb0, bbc]
      rw [list_headD_eq_getD0 (readSlice mid376 24 1), list_headD_eq_getD0 (readSlice mid376 48 1),
        list_headD_eq_getD0 (readSlice mid376 72 1),
        leBytes64_word64_readSlice8 mid376 0 (by omega), leBytes64_word64_readSlice8 mid376 8 (by omega),
        leBytes64_word64_readSlice8 mid376 16 (by omega), zext_trunc8_slice1 mid376 24 (by omega),
        pack_x28_bytes7_slices (readSlice mid376 25 4) (readSlice mid376 29 2) ((readSlice mid376 31 1).getD 0 0#8)
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        byte_getD_readSlice1 mid376 31 (by omega), leBytes128_word128_readSlice16 mid376 32 (by omega),
        zext_trunc8_slice1 mid376 48 (by omega), hr15, leBytes64_word64_readSlice8 mid376 64 (by omega),
        leBytes32_zext8_slice1 mid376 72 (by omega), ht23, hd20,
        leBytes64_word64_readSlice8 mid376 328 (by omega), leBytes64_word64_readSlice8 mid376 336 (by omega),
        leBytes64_word64_readSlice8 mid376 344 (by omega), leBytes64_word64_readSlice8 mid376 352 (by omega),
        leBytes64_word64_readSlice8 mid376 360 (by omega), leBytes64_word64_readSlice8 mid376 368 (by omega)]
      simp only [List.append_assoc]
      rw [readSlice_adj_append mid376 360 8 8 (by omega), readSlice_adj_append mid376 352 8 16 (by omega),
        readSlice_adj_append mid376 344 8 24 (by omega), readSlice_adj_append mid376 336 8 32 (by omega),
        readSlice_adj_append mid376 328 8 40 (by omega), readSlice_adj_append mid376 96 232 48 (by omega),
        readSlice_adj_append mid376 73 23 280 (by omega), readSlice_adj_append mid376 72 1 303 (by omega),
        readSlice_adj_append mid376 64 8 304 (by omega), readSlice_adj_append mid376 49 15 312 (by omega),
        readSlice_adj_append mid376 48 1 327 (by omega), readSlice_adj_append mid376 32 16 328 (by omega),
        readSlice_adj_append mid376 31 1 344 (by omega), readSlice_adj_append mid376 29 2 345 (by omega),
        readSlice_adj_append mid376 25 4 347 (by omega), readSlice_adj_append mid376 24 1 351 (by omega),
        readSlice_adj_append mid376 16 8 352 (by omega), readSlice_adj_append mid376 8 8 360 (by omega),
        readSlice_adj_append mid376 0 8 368 (by omega)]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]
    have hrk := pack_cloned_byteVec m (c.sretPtr + 8#64) dstRk a.rootKey (add_ofNat_bound c.hsret (by decide))
    have hmk := pack_cloned_byteVec m (c.sretPtr + 0x20#64) dstMk a.macKey (add_ofNat_bound c.hsret (by decide))
    let htail {x22' x2' x27' x14' x17' v4'} := pack_tail_1d0 c.sretPtr x22' x2' x27' x14' (word64OfBytesLE wd8bs 0) x17' v4'
      (word64OfBytesLE wa8bs 0) b94 s100 s250 s770 hs100 (by omega) hs770_len
    have hm48 := merge_sret_048_190 c.sretPtr rb0 bbc s250 s360 hs250_len hs360_len
    have hlen48 := sretBytes048_190_len rb0 bbc s250 s360 hs250_len hs360_len
    have hm_mid : (ptsTo (c.sretPtr + 0x48#64) .full (sretBytes048_190 rb0 bbc s250 s360) ∗
        ptsToU64 (c.sretPtr + 0x190#64) .full (word64OfBytesLE (readSlice mid376 328 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x198#64) .full (word64OfBytesLE (readSlice mid376 336 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a0#64) .full (word64OfBytesLE (readSlice mid376 344 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a8#64) .full (word64OfBytesLE (readSlice mid376 352 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b0#64) .full (word64OfBytesLE (readSlice mid376 360 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b8#64) .full (word64OfBytesLE (readSlice mid376 368 8) 0)) =
        ptsTo (c.sretPtr + 0x48#64) .full mid376 := by
      dsimp only [ptsToU64]
      rw [merge_pts_off (base := c.sretPtr) (o1 := 0x1b0) (o2 := 0x1b8) (n1 := 8) (n2 := 8) _ _ (leBytes64_length _) (leBytes64_length _),
        merge_pts_off (base := c.sretPtr) (o1 := 0x1a8) (o2 := 0x1b0) (n1 := 8) (n2 := 16) _ _ (leBytes64_length _) (by simp),
        merge_pts_off (base := c.sretPtr) (o1 := 0x1a0) (o2 := 0x1a8) (n1 := 8) (n2 := 24) _ _ (leBytes64_length _) (by simp),
        merge_pts_off (base := c.sretPtr) (o1 := 0x198) (o2 := 0x1a0) (n1 := 8) (n2 := 32) _ _ (leBytes64_length _) (by simp),
        merge_pts_off (base := c.sretPtr) (o1 := 0x190) (o2 := 0x198) (n1 := 8) (n2 := 40) _ _ (leBytes64_length _) (by simp),
        merge_pts_off (base := c.sretPtr) (o1 := 0x48) (o2 := 0x190) (n1 := 328) (n2 := 48) _ _ hlen48 (by simp), hmid_eq]
    have hdec_pack := pack_polyDecoder_u64Done m.Block (c.sretPtr + 0x40#64) dec cap0 mid376
      (BitVec.ofNat 64 cap0) (BitVec.ofNat 64 dec.ptsNeeded) wDone
      (add_ofNat_bound c.hsret (by decide)) hmid rfl rfl hwDone
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hdec_pack
    dsimp only [rb0] at hm48 hm_mid
    dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, UnchunkedNoHeaderReceivedOwn,
      AuthenticatorOwn, Authenticator.fromPb, mkOk429Regs]
    simp only [show ({ toFin := ⟨7, by decide⟩ } : BitVec 64) = 7#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    ipm enter as [[hw0, [hw8, [hw10, [hw18, [hw20, [hw28, [hw30, [hw38, [hw40, [hw48, [hw50, [hw58, [hw60, [hw68,
      [hw78, [hw88, [hw90, [hwa8, [hw190, [hw198, [hw1a0, [hw1a8, [hw1b0, [hw1b8, [hw1c0, [hw1c8,
      [hw1d0, [hw1d8, [hw1e0, [hw1e8, [hw1f0, [hw1f8, [hw200, [hw210, [hw218, [hw230, hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],
      [hcrk, [hcmk, hcore]]]
    ipm have ⟨pure tail, pure htl, htlP⟩ consuming [hw1d0, hw1d8, hw1e0, hw1e8, hw1f0, hw1f8, hw200, hw210, hw218, hw230, hw378] by htail
    ipm have hrkO consuming [hw8, hw10, hw18, hcrk] by hrk
    ipm have hmkO consuming [hw20, hw28, hw30, hcmk] by hmk
    ipm have h48O consuming [hw48, hw50, hw58, hw60, hw68, hw78, hw88, hw90, hwa8] by (Entails.of_eq hm48)
    ipm have hmidO consuming [h48O, hw190, hw198, hw1a0, hw1a8, hw1b0, hw1b8] by (Entails.of_eq hm_mid)
    ipm have hdecO consuming [hw40, hmidO, hw1c0, hw1c8, hcore] by hdec_pack
    ipm goal exists tail; ipm goal split left []; · ipm goal pure; exact ⟨c.hsret, htl⟩
    ipm frame [hw0, hdecO, htlP]
    ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
    ipm frame [hw38]
    ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
    ipm frame!

private theorem arm5_after_auth_286 (v : V1State.Chunked.NoHeaderReceived)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (dstRk dstMk w08 x22 : BitVec 64) (dec32 : List (BitVec 8)) (v8 : BitVec 128) (pa sa : Nat)
    (hpb : c.pb.innerState = some (.noHeaderReceived v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (h32 : dec32.length = 32) (hrk63 : a.rootKey.length < 2 ^ 63)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32)
    (hv8 : v8.truncate 64 = word64OfBytesLE (readSlice dec32 16 8) 0)
    (hpa_dec : optDecPhys c.deps v.receivingHdr ≤ pa)
    (hsa_dec : optDecSlots c.deps v.receivingHdr ≤ sa)
    (hpa_rem : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa - optDecPhys c.deps v.receivingHdr)
    (hsa_rem : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa - optDecSlots c.deps v.receivingHdr) :
    (baseB c pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      OptDecHeap m.Block v.receivingHdr w08 dec32 ∗
      ptsToUninit c.a0 168 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 u.epoch ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 8 ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 2064 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      SWP c 286 [.int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 w08,
        .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 x22,
        .int .w64 (word64OfBytesLE (readSlice dec32 0 8) 0),
        .int .w64 (word64OfBytesLE (readSlice dec32 8 8) 0), .v128 v8] := by
  dsimp only [baseB, W0, U0, P0]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hcrk, [hcmk, [hdec, [ha0_0, [h168,
    [ha0_176, [h216, [h224, [ha0_232, [h240, [ha0_248, ha1]]]]]]]]]]]]
  v5_auto_ops
  v5_br_false (add_ofNat_bv64_ne_zero hrk63 1#64 (Or.inl rfl))
  cases hrh : v.receivingHdr with
  | none =>
    simp only [hrh, optDecPhys, optDecSlots, Nat.sub_zero] at hpa_rem hsa_rem
    dsimp only [OptDecHeap]; ipm have pure hw0 from hyp hdec; subst hw0
    v5_auto_ops; v5_br_t
    ipm have ha0bB consuming [ha0_176, h216, h224, ha0_232, h240, ha0_248] by
      (bupd_reclaim_a0_176_err c.a0 u.epoch dstRk (BitVec.ofNat 64 a.rootKey.length))
    ipm have ha1B consuming [ha1] by (bupd_reclaim_w8 c.a1 _)
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb, hrh,
        huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, hauth,
        decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
    v5_auto_ops
    v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa, sa, hcrk, hheap => (
      ipm goal apply by (arm5_err_mk c 352 dstMk a.macKey pa sa ⟨herr, hpa_rem, hsa_rem⟩ (Or.inl rfl))
      dsimp only [baseB, W0, U0]; ipm frame!)
  | some rhdr =>
    simp only [hrh, optDecPhys, optDecSlots] at hptsN_ok hpa_dec hsa_dec hpa_rem hsa_rem
    ipm have [pure hpure, hdec] consuming [hdec] by (optDec_some_pure m.Block rhdr w08 dec32)
    rcases hpure with ⟨capPts, hcap63, rfl, _⟩
    v5_auto_ops
    v5_br_false (add_ofNat_bv64_ne_zero hcap63 1#64 (Or.inl rfl))
    v5_split_uo ha0_248, c.a0, 248, [1152, 8, 8, 8, 8, 8, 456, 400, 16] =>
      [hg248, [h1400u, [h1408u, [h1416u, [h1424u, [h1432u, [hg1440, [h1896u, hg2296]]]]]]]]
    v5_auto_ops
    rw [hv8]
    have hm32 := merge_dec32_4words (c.a0 + 1408#64) dec32 h32
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm32
    ipm have h1408_32 consuming [h1408u, h1416u, h1424u, h1432u] by hm32
    have hre := repack_optPolyDec_some m.Block (c.a0 + 1400#64) rhdr (BitVec.ofNat 64 capPts) dec32
      (add_ofNat_bound c.hab (by decide)) h32
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hre
    ipm have hdpbOwn consuming [h1400u, h1408_32, hdec] by hre
    obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder rhdr)
    ipm goal apply by (wpOps_call_ipm (sym := 10) (cc := 7)
      (spec := polyDecFromPbV5Spec m (c.a0 + 1896#64) (c.a0 + 1400#64)
        (pbToProtoPolyDecoder rhdr) decRes pa sa
        (c.deps.decPhysNeed (pbToProtoPolyDecoder rhdr))
        (c.deps.decSlotsNeed (pbToProtoPolyDecoder rhdr)))
      ⟨c.a0 + 1896#64, c.a0 + 1400#64, pbToProtoPolyDecoder rhdr, decRes, pa, sa, rfl⟩)
    ipm goal split left [h1896u, hdpbOwn, hheap]
    · dsimp only [polyDecFromPbV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ProofLib.V4.Val.as64]
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal split left []
      · ipm goal pure
        exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
          hdecRes, add_ofNat_bound c.hab (by decide), add_ofNat_bound c.hab (by decide),
          hpa_dec, hsa_dec⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [polyDecFromPbV5Spec]
    ipm have ⟨pure _v0, pure _v1, pure _v2, pure _v3, pure _v4, [pure hrets, ⟨pure pa1, pure sa1, pure hbud1, hdecOut, h1400u, hheap⟩]⟩ from hyp _hPost
    subst hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    cases decRes with
    | error derr =>
      ipm have ha1B consuming [ha1] by (bupd_reclaim_w8 c.a1 _)
      dsimp only [PolyDecoderFromPbOutOwn, ptsToU64, ptsToU8]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub]
      ipm have [pure _hb, [htag, [htb, hrem391]]] from hyp hdecOut
      v5_auto_steps; v5_br_t
      v5_auto_ops
      ipm have ha0_248B consuming [hg248, h1400u, hg1440, htag, htb, hrem391, hg2296] by
        (bupd_reclaim_a0_248_decErr c.a0 derr)
      have h176_248 : (ptsToUninit (c.a0 + 176#64) 40 ∗ ptsTo (c.a0 + 216#64) .full (leBytes64 u.epoch) ∗
          ptsTo (c.a0 + 224#64) .full (leBytes64 dstRk) ∗ ptsToUninit (c.a0 + 232#64) 8 ∗
          ptsTo (c.a0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
          (|==> ptsToUninit (c.a0 + 248#64) 2064)) ⊢ |==> ptsToUninit (c.a0 + 176#64) 2136 := by
        have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 176#64) (c.a0 + 216#64) 40 8 48
          (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl)
          (bupd_reclaim_w8 (c.a0 + 216#64) u.epoch) (by bv_omega) rfl (by decide)
        have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 176#64) (c.a0 + 224#64) 48 8 56
          h1 (bupd_reclaim_w8 (c.a0 + 224#64) dstRk) (by bv_omega) rfl (by decide)
        have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 176#64) (c.a0 + 232#64) 56 8 64
          h2 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
        have h4 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 176#64) (c.a0 + 240#64) 64 8 72
          h3 (bupd_reclaim_w8 (c.a0 + 240#64) (BitVec.ofNat 64 a.rootKey.length)) (by bv_omega) rfl (by decide)
        have h5 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 176#64) (c.a0 + 248#64) 72 2064 2136
          h4 Entails.rfl (by bv_omega) rfl (by decide)
        exact (show _ ⊢ (((((ptsToUninit (c.a0 + 176#64) 40 ∗ ptsTo (c.a0 + 216#64) .full (leBytes64 u.epoch)) ∗
            ptsTo (c.a0 + 224#64) .full (leBytes64 dstRk)) ∗ ptsToUninit (c.a0 + 232#64) 8) ∗
            ptsTo (c.a0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length))) ∗
            (|==> ptsToUninit (c.a0 + 248#64) 2064)) by sep_perm).trans h5
      ipm have ha0bB consuming [ha0_176, h216, h224, ha0_232, h240, ha0_248B] by h176_248
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, hptsN_ok, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, hauth,
          decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hdecRes, StatesResult.ofPanic,
          Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa1, sa1, hcrk, hheap => (
        ipm goal apply by (arm5_err_mk c 451 dstMk a.macKey pa1 sa1
          ⟨herr, Nat.le_trans hpa_rem hbud1.1, Nat.le_trans hsa_rem hbud1.2⟩ (Or.inr rfl))
        dsimp only [baseB, W0, U0]; ipm frame!)
    | ok dec =>
      ipm have ⟨pure cap0, pure mid376, pure wDone, pure hpDec, h1896, hmidP, h2280, h2288, hcore⟩
        consuming [hdecOut] by (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec)
      rcases hpDec with ⟨hcap0_63, hmid_len, hwDone⟩
      dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      v5_auto_steps
      v5_br_false (add_ofNat_bv64_ne_zero hcap0_63 1#64 (Or.inl rfl))
      have h248_merge : (ptsToUninit (c.a0 + 248#64) 1152 ∗ ptsToUninit (c.a0 + 1400#64) 40 ∗
          ptsToUninit (c.a0 + 1440#64) 456) ⊢ ptsToUninit (c.a0 + 248#64) 1648 := by
        apply Entails.of_eq
        have hm1 : (ptsToUninit (c.a0 + 1400#64) 40 ∗ ptsToUninit (c.a0 + 1440#64) 456) =
            ptsToUninit (c.a0 + 1400#64) 496 := by
          rw [show c.a0 + 1440#64 = (c.a0 + 1400#64) + 40#64 by bv_omega]
          exact (ptsToUninit_add (addr := c.a0 + 1400#64) (m := 40) (n := 456) (by decide)).symm
        have hm2 : (ptsToUninit (c.a0 + 248#64) 1152 ∗ ptsToUninit (c.a0 + 1400#64) 496) =
            ptsToUninit (c.a0 + 248#64) 1648 := by
          rw [show c.a0 + 1400#64 = (c.a0 + 248#64) + 1152#64 by bv_omega]
          exact (ptsToUninit_add (addr := c.a0 + 248#64) (m := 1152) (n := 496) (by decide)).symm
        rw [hm1, hm2]
      ipm have ha0_248' consuming [hg248, h1400u, hg1440] by h248_merge
      ipm goal apply by (arm5_ok_289 c v u a rhdr dec cap0 dstRk dstMk
        (word64OfBytesLE (readSlice dec32 8 8) 0) x22 (word64OfBytesLE (readSlice dec32 24 8) 0)
        _v4 mid376 wDone pa1 sa1
        hpb huc hauth hrh hptsN_ok hdecRes hmid_len hwDone
        (Nat.le_trans hpa_rem hbud1.1) (Nat.le_trans hsa_rem hbud1.2))
      dsimp only [baseB, W0, U0, P0]; ipm frame!

private theorem arm5_free_auth_282 (v : V1State.Chunked.NoHeaderReceived)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (capRk capMk : Nat) (w08 w38 w50 dstRk dstMk : BitVec 64) (dec32 : List (BitVec 8))
    (v8b : BitVec 128) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.noHeaderReceived v)) (huc_c : v.uc = some u) (ha_c : u.auth = some a)
    (h32 : dec32.length = 32) (vrk : VecProps w38 a.rootKey capRk) (vmk : VecProps w50 a.macKey capMk)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32)
    (hv8b : v8b.truncate 64 = word64OfBytesLE (readSlice dec32 16 8) 0)
    (hpa_ge : optDecPhys c.deps v.receivingHdr ≤ pa2) (hsa_ge : optDecSlots c.deps v.receivingHdr ≤ sa2)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optDecPhys c.deps v.receivingHdr)
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optDecSlots c.deps v.receivingHdr) :
    (baseB c pa2 sa2 ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m w38 a.rootKey capRk ∗ IteBuf m w50 a.macKey capMk ∗
      OptDecHeap m.Block v.receivingHdr w08 dec32 ∗
      ptsToUninit c.a0 168 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 u.epoch ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 8 ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 2064 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      SWP c 282 [.int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 w08,
        .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 (BitVec.ofNat 64 capMk),
        .int .w64 w50, .int .w64 (word64OfBytesLE (readSlice dec32 0 8) 0),
        .int .w64 (BitVec.ofNat 64 capRk), .int .w64 (word64OfBytesLE (readSlice dec32 8 8) 0),
        .v128 v8b, .int .w64 w38] := by
  have hrk63 : a.rootKey.length < 2 ^ 63 := by have := vrk.hle; have := vrk.hc63; omega
  dsimp only [baseB, W0, U0]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hcrk, [hcmk, [hbr, [hbm, [hdec,
    [ha0_0, [h168, [ha0_176, [h216, [h224, [ha0_232, [h240, [ha0_248, ha1]]]]]]]]]]]]]]
  v5_auto_ops
  v5_opt_dealloc_ite m, w38, a.rootKey, capRk, vrk, pa2, sa2, hbr, hheap => (
    v5_auto_ops
    v5_opt_dealloc_ite m, w50, a.macKey, capMk, vmk, pa2, sa2, hbm, hheap => (
      ipm goal apply by (arm5_after_auth_286 c v u a dstRk dstMk w08 w50 dec32 _ pa2 sa2
        hpb huc_c ha_c h32 hrk63 hptsN_ok ?_
        hpa_ge hsa_ge hpa_sub hsa_sub)
      · dsimp only [baseB, W0, U0]; ipm frame!
      · simp only [*]))

private theorem arm5_clone_auth_165 (v : V1State.Chunked.NoHeaderReceived)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (capRk capMk : Nat) (w08 w38 w50 : BitVec 64) (dec32 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.noHeaderReceived v))
    (huc_c : v.uc = some u) (ha_c : u.auth = some a)
    (vrk : VecProps w38 a.rootKey capRk) (vmk : VecProps w50 a.macKey capMk)
    (h32 : dec32.length = 32)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32) :
    (baseB c c.physAvail c.slotsAvail ∗ OptDecHeap m.Block v.receivingHdr w08 dec32 ∗
      IteBuf m w38 a.rootKey capRk ∗ IteBuf m w50 a.macKey capMk ∗
      ptsToUninit c.a0 216 ∗ W0 c.a0 216 u.epoch ∗ U0 c.a0 224 2088 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      SWP c 165 [.int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 w08,
        .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 (BitVec.ofNat 64 capMk),
        .int .w64 w50, .int .w64 (word64OfBytesLE (readSlice dec32 0 8) 0),
        .int .w64 (BitVec.ofNat 64 capRk), .int .w64 (word64OfBytesLE (readSlice dec32 8 8) 0),
        .v128 ((word64OfBytesLE (readSlice dec32 16 8) 0).zeroExtend 128), .int .w64 w38] := by
  have hmax_a : a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ := by
    simpa [V1StateAuthMaxOk, hpb, huc_c, OptAuthMaxOk, ha_c] using c.hmax
  have hph_eq : statesFromPbPhysNeed c.deps c.pb =
      optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optDecPhys c.deps v.receivingHdr := by
    simp [statesFromPbPhysNeed, hpb, huc_c, optInlineAuthPhys, ha_c, inlineAuthPhysCost]
  have hsl_eq : statesFromPbSlotsNeed c.deps c.pb =
      optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length + optDecSlots c.deps v.receivingHdr := by
    simp [statesFromPbSlotsNeed, hpb, huc_c, optInlineAuthSlots, ha_c, inlineAuthSlotsCost]
  have hphys := c.hphys
  have hslots := c.hslots
  dsimp only [baseB, W0, U0]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hdecH, [hbufR, [hbufM, [ha0a, [h216, [ha0b, ha1]]]]]]]
  v5_split_u ha0a, c.a0, [168, 8, 40] => [ha0_0, [h168u, ha0_176]]
  v5_split_uo ha0b, c.a0, 224, [8, 8, 8, 2064] => [h224u, [ha0_232, [h240u, ha0_248]]]
  v5_auto_ops
  v5_clone_vec_fast m, w38, a.rootKey, capRk, vrk, c.physAvail, c.slotsAvail,
    hheap, hbufR, hmax_a.1, (by omega), (by omega), dstRk, hcrk => (
    v5_auto_ops
    v5_clone_vec_fast m, w50, a.macKey, capMk, vmk,
      (c.physAvail - optAllocPhysCost a.rootKey.length),
      (c.slotsAvail - optAllocSlotsCost a.rootKey.length),
      hheap, hbufM, hmax_a.2, (by omega), (by omega), dstMk, hcmk => (
      ipm goal apply by (arm5_free_auth_282 c v u a capRk capMk w08 w38 w50 dstRk dstMk dec32 _
        (c.physAvail - optAllocPhysCost a.rootKey.length - optAllocPhysCost a.macKey.length)
        (c.slotsAvail - optAllocSlotsCost a.rootKey.length - optAllocSlotsCost a.macKey.length)
        hpb huc_c ha_c h32 vrk vmk hptsN_ok ?_
        (by omega) (by omega) (by omega) (by omega))
      · dsimp only [baseB, W0, U0]; ipm frame!
      · (try simp only [*]); apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]))

private theorem arm5_auth_128 (v : V1State.Chunked.NoHeaderReceived) (w08 : BitVec 64)
    (dec32 uc56 : List (BitVec 8)) (Huc : SepProp)
    (hpb : c.pb.innerState = some (.noHeaderReceived v))
    (h32 : dec32.length = 32) (hucP : OptUcNoHdrFlat m v.uc uc56 Huc)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32) :
    (baseB c c.physAvail c.slotsAvail ∗ OptDecHeap m.Block v.receivingHdr w08 dec32 ∗ Huc ∗
      ptsToUninit c.a0 216 ∗ W0 c.a0 216 (word64OfBytesLE (readSlice uc56 48 8) 0) ∗
      U0 c.a0 224 2088 ∗ ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      SWP c 128 [.int .w64 (word64OfBytesLE (readSlice uc56 16 8) 0), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 w08,
        .int .w64 (word64OfBytesLE (readSlice uc56 40 8) 0),
        .int .w64 (word64OfBytesLE (readSlice uc56 24 8) 0),
        .int .w64 (word64OfBytesLE (readSlice uc56 32 8) 0),
        .int .w64 (word64OfBytesLE (readSlice dec32 0 8) 0),
        .int .w64 (word64OfBytesLE (readSlice uc56 0 8) 0),
        .int .w64 (word64OfBytesLE (readSlice dec32 8 8) 0),
        .v128 ((word64OfBytesLE (readSlice dec32 16 8) 0).zeroExtend 128),
        .int .w64 (word64OfBytesLE (readSlice uc56 8 8) 0)] := by
  dsimp only [baseB, W0, U0]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hdecH, [hucH, [ha0a, [h216, [ha0b, ha1]]]]]]
  cases huc_c : v.uc with
  | none =>
    simp only [OptUcNoHdrFlat, huc_c] at hucP; rcases hucP with ⟨hw30, rfl⟩
    rw [hw30]; v5_auto_ops; v5_br_true evalOvf_addU_niche2
    v5_step_jmp
    ipm have ha0B consuming [ha0a, h216, ha0b] by (bupd_reclaim_a0_216 c.a0 _)
    ipm have ha1B consuming [ha1] by (bupd_reclaim_w8 c.a1 _)
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      cases hrh : v.receivingHdr with
      | none =>
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
      | some rhdr =>
        simp only [hrh] at hptsN_ok
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, hptsN_ok, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
    ipm goal apply by (arm5_err_291 c v _ w08 dec32 c.physAvail c.slotsAvail ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩)
    dsimp only [baseB]; ipm frame!
  | some u =>
    simp only [OptUcNoHdrFlat, huc_c] at hucP; rcases hucP with ⟨hep, hauthP⟩
    cases ha_c : u.auth with
    | none =>
      simp only [ha_c] at hauthP; rcases hauthP with ⟨hw30, rfl⟩
      rw [hw30]; v5_auto_ops; v5_br_true evalOvf_addU_niche1
      v5_step_jmp
      ipm have ha0B consuming [ha0a, h216, ha0b] by (bupd_reclaim_a0_216 c.a0 _)
      ipm have ha1B consuming [ha1] by (bupd_reclaim_w8 c.a1 _)
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        cases hrh : v.receivingHdr with
        | none =>
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
            hrh, huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, ha_c,
            Bind.bind, Except.bind, Functor.map, Except.map]
        | some rhdr =>
          simp only [hrh] at hptsN_ok
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
            hrh, hptsN_ok, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc_c,
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, ha_c,
            Bind.bind, Except.bind, Functor.map, Except.map]
      ipm goal apply by (arm5_err_291 c v _ w08 dec32 c.physAvail c.slotsAvail ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩)
      dsimp only [baseB]; ipm frame!
    | some a =>
      simp only [ha_c] at hauthP
      rcases hauthP with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw30, hw38, hw40, hw48, hw50, hw58, rfl⟩
      rw [hw30, hw38, hw40, hw48, hw50, hw58, hep]
      v5_auto_ops
      v5_br_false (evalOvf_addU_lt63 vrk.hc63)
      ipm goal apply by (arm5_clone_auth_165 c v u a cRk cMk w08 bRk bMk dec32 hpb huc_c ha_c
        vrk vmk h32 hptsN_ok)
      dsimp only [baseB, W0, U0]; ipm frame!

private theorem arm5_b56 (v : V1State.Chunked.NoHeaderReceived)
    (hpb : c.pb.innerState = some (.noHeaderReceived v)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      (|==> ptsToUninit c.pbPtr 8) ∗ ChunkedNoHeaderReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      (|==> ptsToUninit (c.pbPtr + 0x68#64) 120) ∗ m.Heap c.physAvail c.slotsAvail ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 56 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 c.pbPtr] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpb0, [hchunk, [hpbTail, [hheap, [ha0, ha1]]]]]]]]
  dsimp only [ChunkedNoHeaderReceivedPBOwn]
  ipm have [pure _hbnd, [hoptDec, hoptUc]] from hyp hchunk
  ipm have ⟨pure w08, pure dec32, pure hdecP, hdec0, hdec32, hdecH⟩ consuming [hoptDec] by
    (unpack_optPolyDecPB m.Block (c.pbPtr + 8#64) v.receivingHdr)
  have h32 : dec32.length = 32 := hdecP.2
  dsimp only [ptsToU64]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  have hucFlat : OptUnchunkedNoHeaderReceivedPBOwn m.Block (c.pbPtr + 48#64) .full v.uc ⊢
      ∃ₛ uc56 : List (BitVec 8), ∃ₛ Huc : SepProp,
        ⌜uc56.length = 56 ∧ OptUcNoHdrFlat m v.uc uc56 Huc⌝ ∗ ptsTo (c.pbPtr + 48#64) .full uc56 ∗ Huc := by
    cases huc_c : v.uc with
    | none =>
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, ptsToU64]
      ipm enter as ⟨pure t48, pure ht48, hw30, htP⟩
      ipm have h56 consuming [hw30, htP] by
        (Entails.of_eq (ptsTo_merge_eq (n1 := 8) (n2 := 48) _ _ (leBytes64_length _) ht48.2))
      ipm goal exists (leBytes64 nicheMinus2Word ++ t48)
      ipm goal exists emp
      ipm goal split left []; · ipm goal pure; exact ⟨by simp [ht48.2], word64_readSlice_0_leBytes64 _ _, rfl⟩
      ipm frame!
    | some u =>
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn, ptsToU64]
      ipm enter as [pure _hb, [hauthO, hepP]]
      ipm have ⟨pure u48, pure H, pure h48P, hu48P, hH⟩ consuming [hauthO] by
        (v2_flatten_optAuth48 m (c.pbPtr + 48#64) u.auth)
      rcases h48P with ⟨hu48L, hauthF⟩
      ipm have h56 consuming [hu48P, hepP] by
        (Entails.of_eq (ptsTo_merge_eq (n1 := 48) (n2 := 8) _ _ hu48L (leBytes64_length _)))
      ipm goal exists (u48 ++ leBytes64 u.epoch)
      ipm goal exists H
      ipm goal split left []
      · ipm goal pure; refine ⟨by simp [hu48L], ?_, ?_⟩
        · rw [word64_readSlice_append_right (by omega), hu48L, Nat.sub_self]
          have h := word64_readSlice_0_leBytes64 u.epoch []
          simp only [List.append_nil] at h; exact h
        · cases ha_c : u.auth with
          | none =>
            simp only [OptAuthFlatSpec, ha_c] at hauthF
            exact ⟨by rw [word64_readSlice_append_left (by omega)]; exact hauthF.1, hauthF.2⟩
          | some a =>
            simp only [OptAuthFlatSpec, ha_c] at hauthF
            rcases hauthF with ⟨cRk, cMk, bRk, bMk, vrk, vmk, h0, h8, h16, h24, h32', h40, hHeq⟩
            exact ⟨cRk, cMk, bRk, bMk, vrk, vmk,
              by rw [word64_readSlice_append_left (by omega)]; exact h0,
              by rw [word64_readSlice_append_left (by omega)]; exact h8,
              by rw [word64_readSlice_append_left (by omega)]; exact h16,
              by rw [word64_readSlice_append_left (by omega)]; exact h24,
              by rw [word64_readSlice_append_left (by omega)]; exact h32',
              by rw [word64_readSlice_append_left (by omega)]; exact h40, hHeq⟩
      · ipm frame!
  ipm have ⟨pure uc56, pure Huc, pure hucFP, huc56P, hucH⟩ consuming [hoptUc] by hucFlat
  rcases hucFP with ⟨huc56L, hucP⟩
  set dec40 := leBytes64 w08 ++ dec32
  set pb96 := dec40 ++ uc56
  have hdec40L : dec40.length = 40 := by simp [dec40, h32]
  have hpb96L : pb96.length = 96 := by simp [pb96, hdec40L, huc56L]
  ipm have hdec40P consuming [hdec0, hdec32] by
    (Entails.of_eq (show (ptsTo (c.pbPtr + 8#64) .full (leBytes64 w08) ∗ ptsTo (c.pbPtr + 16#64) .full dec32) =
        ptsTo (c.pbPtr + 8#64) .full dec40 by
      symm; rw [ptsTo_append (by simp [h32]), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]))
  ipm have hpb96P consuming [hdec40P, huc56P] by
    (Entails.of_eq (show (ptsTo (c.pbPtr + 8#64) .full dec40 ∗ ptsTo (c.pbPtr + 48#64) .full uc56) =
        ptsTo (c.pbPtr + 8#64) .full pb96 by
      symm; rw [ptsTo_append (by simp [hdec40L, huc56L]), hdec40L, BitVec.add_assoc, ← BitVec.ofNat_add]))
  v5_split_u ha0, c.a0, [216, 8, 2088] => [ha0a, [ha0_216, ha0b]]
  v5_auto_ops
  have hr0 : word64OfBytesLE (readSlice pb96 0 8) 0 = w08 := by
    rw [word64_readSlice_append_left (by omega)]; exact word64_readSlice_0_leBytes64 w08 dec32
  have hrD (k n : Nat) (hk : k + n ≤ 32) : readSlice pb96 (8 + k) n = readSlice dec32 k n := by
    rw [readSlice_append_left (by omega)]
    dsimp only [dec40]; rw [readSlice_append_right (by simp), leBytes64_length, Nat.add_sub_cancel_left]
  have hrU (k : Nat) (hk : k + 8 ≤ 56) :
      word64OfBytesLE (readSlice pb96 (40 + k) 8) 0 = word64OfBytesLE (readSlice uc56 k 8) 0 := by
    rw [word64_readSlice_append_right (by omega), hdec40L, Nat.add_sub_cancel_left]
  rw [hr0, hrD 0 8 (by decide), hrD 8 8 (by decide), hrD 16 8 (by decide), hrD 24 8 (by decide),
    hrU 0 (by decide), hrU 8 (by decide), hrU 16 (by decide), hrU 24 (by decide),
    hrU 32 (by decide), hrU 40 (by decide), hrU 48 (by decide)]
  cases hrh : v.receivingHdr with
  | none =>
    dsimp only [OptDecHeap]; ipm have pure hw0 from hyp hdecH; subst hw0
    v5_br_t
    ipm have hpbB consuming [hpb0, hpb96P, hpbTail] by (bupd_reclaim_3_pb c.pbPtr pb96 hpb96L)
    ipm goal apply by (arm5_auth_128 c v vecNoneNicheWord dec32 uc56 Huc hpb h32 hucP (by simp [hrh]))
    simp only [hrh, OptDecHeap]; dsimp only [baseB, W0, U0]; ipm frame!
  | some rhdr =>
    ipm have [pure hpure, hdecH] consuming [hdecH] by (optDec_some_pure m.Block rhdr w08 dec32)
    rcases hpure with ⟨capPts, hcap63, rfl, hpn_eq⟩
    v5_br_false (add_ofNat_bv64_ne_zero hcap63 1#64 (Or.inl rfl))
    v5_auto_ops
    ipm have hpbB consuming [hpb0, hpb96P, hpbTail] by (bupd_reclaim_3_pb c.pbPtr pb96 hpb96L)
    rw [hrD 16 4 (by decide), hpn_eq]
    by_cases hpn : rhdr.ptsNeeded = 0x30#32
    · rw [hpn]; v5_br_t
      ipm goal apply by (arm5_auth_128 c v (BitVec.ofNat 64 capPts) dec32 uc56 Huc hpb h32 hucP
        (by simp [hrh, hpn]))
      simp only [hrh]; dsimp only [baseB, W0, U0]; ipm frame!
    · have hne48 : (rhdr.ptsNeeded == 0x30#32) = false := by simp [hpn]
      v5_br_false hne48
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .msgDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, hpn, HEADER_SIZE, AUTHENTICATOR_MACSIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      ipm have ha0B consuming [ha0a, ha0_216, ha0b] by (bupd_reclaim_a0_216 c.a0 _)
      ipm have ha1B consuming [ha1] by (bupd_reclaim_w8 c.a1 _)
      ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
        (unpack_optDecHeap_some m rhdr (BitVec.ofNat 64 capPts) dec32)
      rcases hdP with ⟨hc59, hleD, hneD, hcapEq, hd0, hd8, _, _⟩
      have hceq : capPts = capD := by
        have h1 := congrArg BitVec.toNat hcapEq; simp only [BitVec.toNat_ofNat] at h1; omega
      subst hceq; rw [hd0, hd8]
      have hok : c.errOk .msgDecode c.physAvail c.slotsAvail := ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩
      v5_auto_ops
      cases huc_c : v.uc with
      | none =>
        simp only [OptUcNoHdrFlat, huc_c] at hucP; rcases hucP with ⟨hw30, rfl⟩
        rw [hw30]; v5_br_true ult_add2_niche2
        v5_step_jmp
        ipm goal apply by (arm5_drop_pts_292 c _ _ .msgDecode rhdr capPts bufD c.physAvail c.slotsAvail hok hc59 hleD hneD)
        dsimp only [baseB]; ipm frame [hctx, h8, hsretU, hpbB, hheap, hnest, ha0B, ha1B]
        ipm goal apply by (spqrErrWitness_msgDecode _ _); ipm goal pure
      | some u =>
        simp only [OptUcNoHdrFlat, huc_c] at hucP; rcases hucP with ⟨_, hauthP⟩
        cases ha_c : u.auth with
        | none =>
          simp only [ha_c] at hauthP; rcases hauthP with ⟨hw30, rfl⟩
          rw [hw30]; v5_br_true ult_add2_niche1
          v5_step_jmp
          ipm goal apply by (arm5_drop_pts_292 c _ _ .msgDecode rhdr capPts bufD c.physAvail c.slotsAvail hok hc59 hleD hneD)
          dsimp only [baseB]; ipm frame [hctx, h8, hsretU, hpbB, hheap, hnest, ha0B, ha1B]
          ipm goal apply by (spqrErrWitness_msgDecode _ _); ipm goal pure
        | some a =>
          simp only [ha_c] at hauthP
          rcases hauthP with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw30, hw38, hw40, hw48, hw50, hw58, rfl⟩
          rw [hw30, hw38, hw48, hw50, hw58]
          ipm have [hbufR, hbufM] from hyp hucH
          v5_br_false (ult_add2_lt63 vrk.hc63)
          v5_auto_ops
          v5_opt_dealloc_ite m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hbufR, hheap => (
            v5_auto_ops
            v5_opt_dealloc_ite m, bMk, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail, hbufM, hheap => (
              (try v5_step_jmp)
              ipm goal apply by (arm5_drop_pts_292 c _ _ .msgDecode rhdr capPts bufD c.physAvail c.slotsAvail hok hc59 hleD hneD)
              dsimp only [baseB]; ipm frame [hctx, h8, hsretU, hpbB, hheap, hnest, ha0B, ha1B]
              ipm goal apply by (spqrErrWitness_msgDecode _ _); ipm goal pure))

end Arm5Helpers

/-- Exported V5 Arm 5 (`NoHeaderReceived`, `B56`) `AbiCallOk` contract. -/
public theorem states_from_pb_arm5_ok
    {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (v : V1State.Chunked.NoHeaderReceived) (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hpb : pb.innerState = some (.noHeaderReceived v)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) .sysv := by
  have hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl :=
    hctx.trans (by
      dsimp only [SpqrStatesFromPbCodeCtx]
      exact (AtomSep.sepConj_elim_right _ _).trans
        ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_right _ _)))
  refine spqr_v5_run m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx ?_
  intro c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hcpb
  have hpb' : c.pb.innerState = some (.noHeaderReceived v) := hcpb ▸ hpb
  ipm enter as [pers hc, [h8, [ha0, [ha1, [hsret, [hpbOwn, hheap]]]]]]
  dsimp only [V1StatePBOwn]
  rw [hpb']
  ipm have ⟨pure tail, pure hp, htag, hpay, htail⟩ from hyp hpbOwn
  ipm goal apply by (wp_entry_b0_to_b2 c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4
    (BitVec.ofNat 64 (0x8000000000000000 + 5))
    (ctx ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ChunkedNoHeaderReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0x68#64) .full tail ∗ m.Heap c.physAvail c.slotsAvail) (by decide) ?_)
  · ipm frame!
  · ipm enter as [h8', [htag', [pers hc', [ha0', [ha1', [hsret', [hpay', [htail', hheap']]]]]]]]
    ipm goal apply by (wp_entry_b2_arm c hro x1 x2 x3 x4 x5 x6 v3 v4 5 (by decide) 56
      [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 c.pbPtr]
      (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToU64 c.pbPtr .full (BitVec.ofNat 64 (0x8000000000000000 + 5)) ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ChunkedNoHeaderReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
        ptsTo (c.pbPtr + 0x68#64) .full tail ∗ m.Heap c.physAvail c.slotsAvail) ⟨rfl, rfl⟩ ?_)
    · ipm frame!
    · ipm enter as [pers hc'', [h8'', [htag'', [ha0'', [ha1'', [hsret'', [hpay'', [htail'', hheap'']]]]]]]]
      have hpb0_lem : ptsToU64 c.pbPtr .full (BitVec.ofNat 64 (0x8000000000000000 + 5)) ⊢ |==> ptsToUninit c.pbPtr 8 :=
        bupd_reclaim_w8 c.pbPtr _
      have hpbTail_lem : ptsTo (c.pbPtr + 0x68#64) .full tail ⊢ |==> ptsToUninit (c.pbPtr + 0x68#64) 120 :=
        StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ tail 120 hp.2
      ipm have hpb0 consuming [htag''] by hpb0_lem
      ipm have hpbTail consuming [htail''] by hpbTail_lem
      ipm goal apply by (arm5_b56 c v hpb')
      ipm frame!

/-! ## 2. Arm 9 (`Ct1Acknowledged`, `B21`) -/

section Arm9Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV5Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) spqrFn2Live)

private theorem arm9_err_374 (x24 x27 x26 : BitVec 64) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) :
    (baseB c pa sa ∗ SpqrErrWitness x26 x24 x27 err ∗
      (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 374 [.int .w64 c.sretPtr, .int .w64 x24, .int .w64 x27, .int .w64 x26] := by
  dsimp only [baseB]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hwit, [ha0B, ha1B]]]
  have hsretU_eq : sretInitOwn (F := F) c.sretPtr c.pb =
      (ptsToUninit c.sretPtr 32 ∗ ∃ₛ tail, ⌜tail.length = 896⌝ ∗ ptsTo (c.sretPtr + 32#64) .full tail) := by
    dsimp only [sretInitOwn]; rw [hok.1]
  rw [hsretU_eq]
  ipm have [hs32, htailEx] from hyp hsretU
  ipm have ⟨pure tail, pure htail, htailP⟩ from hyp htailEx
  v5_split_u hs32, c.sretPtr, [8, 8, 8, 8] => [hs0, [hs8, [hs16, hs24]]]
  v5_step_jmp
  v5_step_jmp
  ipm update hpbU from hyp hpbB
  ipm update ha0 from hyp ha0B
  ipm update ha1 from hyp ha1B
  have hpack := pack_spqrErr_3u64 (c.sretPtr + 8#64) x26 x24 x27 err
    (add_ofNat_bound c.hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hpack
  ipm have herrO consuming [hs8, hs16, hs24, hwit] by hpack
  ipm goal apply by (wp_err_441 c err tail pa sa hok.1 htail hok.2.1 hok.2.2)
  ipm frame!

private theorem arm9_drop_pts_227 (x26 x24 x27 : BitVec 64) (err : Error) (d : PolynomialDecoder)
    (capPts : Nat) (bufPts : BitVec 64) (pa sa : Nat) (hok : c.errOk err pa sa)
    (hc59 : capPts < 2 ^ 59) (hle : d.pts.length ≤ capPts) (hne : bufPts ≠ 0#64) :
    (baseB c pa sa ∗ IteNestedBuf m bufPts d.pts capPts ∗ SpqrErrWitness x26 x24 x27 err ∗
      (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 227 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 capPts),
        .int .w64 (BitVec.ofNat 64 d.pts.length), .int .w64 bufPts,
        .int .w64 x24, .int .w64 x27, .int .w64 x26] := by
  have h232 : (baseB c pa sa ∗ SpqrErrWitness x26 x24 x27 err ∗
      (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8) ∗
      (if capPts = 0 then emp else (|==> ptsToUninit bufPts (24 * capPts)) ∗ m.Block bufPts (24 * capPts))) ⊢
      SWP c 232 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 capPts), .int .w64 bufPts,
        .int .w64 x24, .int .w64 x27, .int .w64 x26] := by
    dsimp only [baseB]
    ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hwit, [ha0B, [ha1B, hbf]]]]
    v5_auto_ops
    by_cases hc0 : capPts = 0
    · ipm have pure _hTriv consuming [hbf] by
        ((ite_emp_eq_zero hc0).trans (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true hc0)
      ipm goal apply by (arm9_err_374 c x24 x27 x26 err pa sa hok)
      dsimp only [baseB]; ipm frame!
    · ipm have [huB, hblk] consuming [hbf] by (ite_emp_ne_zero hc0)
      v5_br_false (ofNat64_beq_zero_false (by omega) hc0)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := StatesFromPbV2Defs.deallocV5Spec m bufPts (24 * capPts) pa sa)
        ⟨bufPts, 24 * capPts, pa, sa, rfl⟩)
      ipm goal split left [huB, hblk, hheap]
      · dsimp only [StatesFromPbV2Defs.deallocV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
          List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ProofLib.V4.Val.as64]
        ipm update hu from hyp huB
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, hne⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [StatesFromPbV2Defs.deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      ipm goal apply by (arm9_err_374 c x24 x27 x26 err pa sa hok)
      dsimp only [baseB]; ipm frame!
  dsimp only [baseB]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hnv, [hwit, [ha0B, ha1B]]]]
  v5_auto_ops
  by_cases hlen0 : d.pts.length = 0
  · v5_br_true (ofNat64_beq_zero_true hlen0)
    ipm have hrem consuming [hnv] by (show IteNestedBuf m bufPts d.pts capPts ⊢
        (if capPts = 0 then emp else (|==> ptsToUninit bufPts (24 * capPts)) ∗ m.Block bufPts (24 * capPts)) by
      dsimp only [IteNestedBuf, NestedVecHeap]
      ipm enter as [pure _, hbody]
      by_cases hc0 : capPts = 0
      · simp only [hc0, ↓reduceIte]; ipm goal exact hbody
      · simp only [hc0, ↓reduceIte]
        cases hpts : d.pts with
        | nil =>
          simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
          dsimp only [SpqrByteVecSliceOwn]; rw [Nat.mul_comm capPts 24, emp_sepConj]
          ipm have [hu, hblk] from hyp hbody
          ipm have huB consuming [hu] by (AtomSep.bupd_intro _)
          ipm frame!
        | cons _ _ => simp [hpts] at hlen0)
    ipm goal apply by h232
    dsimp only [baseB]; ipm frame!
  · v5_br_false (ofNat64_beq_zero_false (by omega) hlen0)
    have hcNe : capPts ≠ 0 := by omega
    ipm have [hslice, [htailU, hblk]] consuming [hnv] by
      (show IteNestedBuf m bufPts d.pts capPts ⊢
          SpqrByteVecSliceOwn m.Block bufPts .full d.pts ∗
            ptsToUninit (bufPts + BitVec.ofNat 64 (24 * d.pts.length)) (24 * (capPts - d.pts.length)) ∗
            m.Block bufPts (24 * capPts) by
        dsimp only [IteNestedBuf, NestedVecHeap]; simp only [hcNe, ↓reduceIte]
        rw [Nat.mul_comm d.pts.length 24, Nat.mul_comm (capPts - d.pts.length) 24, Nat.mul_comm capPts 24]
        ipm enter as [pure _, hbody]; ipm goal exact hbody)
    v5_step_jmp
    have hloop : ∀ (vs : List (List (BitVec 8))) (base : BitVec 64) (R : SepProp),
        vs ≠ [] → 24 * vs.length < 2 ^ 64 →
        (((|==> ptsToUninit base (24 * vs.length)) ∗ R ∗ m.Heap pa sa) ⊢
          SWP c 232 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 capPts), .int .w64 bufPts,
            .int .w64 x24, .int .w64 x27, .int .w64 x26]) →
        (SpqrByteVecSliceOwn m.Block base .full vs ∗ m.Heap pa sa ∗ R) ⊢
          SWP c 230 [.int .w64 c.sretPtr, .int .w64 (base + 8#64), .int .w64 (BitVec.ofNat 64 capPts),
            .int .w64 (BitVec.ofNat 64 vs.length), .int .w64 bufPts,
            .int .w64 x24, .int .w64 x27, .int .w64 x26] := by
      intro vs
      induction vs with
      | nil => intro _ _ hne'; exact absurd rfl hne'
      | cons v vs' ih =>
        intro base R _ hlen' hExit
        dsimp only [SpqrByteVecSliceOwn, List.length_cons]
        ipm enter as [[hv, hrest], [hheap, hR]]
        dsimp only [SpqrByteVecOwn, ptsToU64]
        ipm have ⟨pure capV, pure ptrV, pure hvp, hcapP, hptrP, hlenP, hbufV⟩ from hyp hv
        rcases hvp with ⟨_, hvLe, hvCap63, hvNe, hvBnd⟩
        v5_auto_ops
        have hstepDone : ((|==> ptsToUninit base 24) ∗ SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗
            m.Heap pa sa ∗ R) ⊢
            SWP c 229 [.int .w64 c.sretPtr, .int .w64 (base + 8#64), .int .w64 (BitVec.ofNat 64 capPts),
              .int .w64 (BitVec.ofNat 64 (vs'.length + 1)), .int .w64 bufPts,
              .int .w64 x24, .int .w64 x27, .int .w64 x26] := by
          ipm enter as [h24B, [hrest', [hheap', hR']]]
          v5_auto_ops
          cases vs' with
          | nil =>
            dsimp only [List.length_nil, SpqrByteVecSliceOwn]
            v5_br_t
            ipm goal apply by hExit
            dsimp only [List.length_cons, List.length_nil]; ipm frame!
          | cons v2 vs2 =>
            have hne1 : (BitVec.ofNat 64 ((v2 :: vs2).length + 1) == 1#64) = false := by
              simp only [beq_eq_false_iff_ne, List.length_cons] at hlen' ⊢; bv_omega
            v5_br_false hne1
            have hsub1 : BitVec.ofNat 64 (vs2.length + 1 + 1) - { toFin := ⟨1, by decide⟩ } =
                BitVec.ofNat 64 (vs2.length + 1) := by bv_omega
            have hadd24 : base + 8#64 + { toFin := ⟨24, by decide⟩ } = base + 24#64 + 8#64 := by bv_omega
            dsimp only [List.length_cons]
            rw [hsub1, hadd24]
            ipm goal apply by (ih (base + 24#64) ((|==> ptsToUninit base 24) ∗ R) (by simp)
              (by simp at hlen' ⊢; omega) ?_)
            · ipm frame!
            · ipm enter as [huTailB, [[h24B', hR''], hheap'']]
              ipm have huAllB consuming [h24B', huTailB] by
                (bupd_merge_uninit_pair base 24 (24 * (v2 :: vs2).length) (24 * (v :: v2 :: vs2).length)
                  (by simp only [List.length_cons]; omega) (by simp at hlen' ⊢; omega))
              ipm goal apply by hExit; ipm frame!
        have h24B_lem : (ptsTo base .full (leBytes64 (BitVec.ofNat 64 capV)) ∗
            ptsTo (base + 8#64) .full (leBytes64 ptrV) ∗
            ptsTo (base + 16#64) .full (leBytes64 (BitVec.ofNat 64 v.length))) ⊢ |==> ptsToUninit base 24 := by
          have h12 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ base (base + 8#64) 8 8 16
            (bupd_reclaim_w8 base (BitVec.ofNat 64 capV))
            (bupd_reclaim_w8 (base + 8#64) ptrV) rfl rfl (by decide)
          have h123 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ base (base + 16#64) 16 8 24
            h12 (bupd_reclaim_w8 (base + 16#64) (BitVec.ofNat 64 v.length)) rfl rfl (by decide)
          exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans h123
        by_cases hcV : capV = 0
        · ipm have pure _hTriv consuming [hbufV] by
            ((show (if capV = 0 then emp else ptsTo ptrV .full v ∗
                (if Dfrac.full = Dfrac.full then ptsToUninit (ptrV + BitVec.ofNat 64 v.length) (capV - v.length) ∗ m.Block ptrV capV else emp)) ⊢ emp by
              simp only [hcV, ↓reduceIte]; exact Entails.rfl).trans (Entails.of_eq (AtomSep.pure_true).symm))
          v5_br_true (ofNat64_beq_zero_true hcV)
          ipm have h24B consuming [hcapP, hptrP, hlenP] by h24B_lem
          ipm goal apply by hstepDone; ipm frame!
        · ipm have [hvBs, [hvTail, hvBlk]] consuming [hbufV] by
            (show (if capV = 0 then emp else ptsTo ptrV .full v ∗
                (if Dfrac.full = Dfrac.full then ptsToUninit (ptrV + BitVec.ofNat 64 v.length) (capV - v.length) ∗ m.Block ptrV capV else emp)) ⊢
                ptsTo ptrV .full v ∗ ptsToUninit (ptrV + BitVec.ofNat 64 v.length) (capV - v.length) ∗ m.Block ptrV capV by
              simp only [hcV, ↓reduceIte]; exact Entails.rfl)
          v5_br_false (ofNat64_beq_zero_false hvCap63 hcV)
          v5_auto_ops
          have hvAllB : (ptsTo ptrV .full v ∗ ptsToUninit (ptrV + BitVec.ofNat 64 v.length) (capV - v.length)) ⊢
              |==> ptsToUninit ptrV capV :=
            StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ ptrV (ptrV + BitVec.ofNat 64 v.length) v.length (capV - v.length) capV
              (ptsTo_uninit_of_full ptrV v) (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) rfl (by omega) (by omega)
          ipm have hvU2B consuming [hvBs, hvTail] by hvAllB
          v5_call_dealloc_bupd m, ptrV, capV, pa, sa, hvU2B, hvBlk, hheap, hvNe
          v5_auto_steps; v5_jump_fast
          ipm have h24B consuming [hcapP, hptrP, hlenP] by h24B_lem
          ipm goal apply by hstepDone; ipm frame!
    ipm goal apply by (hloop d.pts bufPts
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        (|==> ptsToUninit c.pbPtr 224) ∗ SpqrErrWitness x26 x24 x27 err ∗
        (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8) ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (24 * d.pts.length)) (24 * (capPts - d.pts.length)) ∗
        m.Block bufPts (24 * capPts))
      (fun h => hlen0 (by simp [h])) (by omega) ?_)
    · ipm frame!
    · ipm enter as [huHeadB, [[pers hctx', [h8', [hsretU', [hpbB', [hwit', [ha0B', [ha1B', [htailU', hblk']]]]]]]], hheap']]
      ipm have htailB consuming [htailU'] by (AtomSep.bupd_intro _)
      ipm have huAllB consuming [huHeadB, htailB] by
        (bupd_merge_uninit_pair bufPts (24 * d.pts.length) (24 * (capPts - d.pts.length)) (24 * capPts)
          (by omega) (by omega))
      ipm goal apply by h232
      simp only [hcNe, ↓reduceIte]; dsimp only [baseB]; ipm frame!

private theorem arm9_err_226 (v : V1State.Chunked.Ct1Acknowledged)
    (w22 x24 x27 x26 : BitVec 64) (src32 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) :
    (baseB c pa sa ∗ OptDecHeap m.Block v.receivingEk w22 src32 ∗ SpqrErrWitness x26 x24 x27 err ∗
      (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 226 [.int .w64 c.sretPtr, .int .w64 w22,
        .int .w64 (word64OfBytesLE (readSlice src32 8 8) 0),
        .int .w64 (word64OfBytesLE (readSlice src32 0 8) 0),
        .int .w64 x24, .int .w64 x27, .int .w64 x26] := by
  dsimp only [baseB]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hdecH, [hwit, [ha0B, ha1B]]]]
  cases hrek : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; ipm have pure hw0 from hyp hdecH; subst hw0
    v5_auto_ops; v5_br_t
    ipm goal apply by (arm9_err_374 c x24 x27 x26 err pa sa hok)
    dsimp only [baseB]; ipm frame!
  | some rek =>
    ipm have ⟨pure capPts, pure buf0, pure hdP, hnest⟩ consuming [hdecH] by (unpack_optDecHeap_some m rek w22 src32)
    rcases hdP with ⟨hc59, hle, hne, rfl, hd0, hd8, _, _⟩
    rw [hd0, hd8]
    v5_auto_ops
    v5_br_false (add_ofNat_bv64_ne_zero (by omega) 1#64 (Or.inl rfl))
    ipm goal apply by (arm9_drop_pts_227 c x26 x24 x27 err rek capPts buf0 pa sa hok hc59 hle hne)
    dsimp only [baseB]; ipm frame!

private theorem arm9_err_371 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (baseB c pa sa ∗ IteBuf m up.bufCt1 uc.ct1 up.capCt1 ∗
      (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 371 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 up.capCt1),
        .int .w64 x24, .int .w64 up.bufCt1] := by
  have vct : VecProps up.bufCt1 uc.ct1 up.capCt1 := ⟨up.ct_le, up.ct63, up.ct_ne, up.ct_bnd⟩
  dsimp only [baseB]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hct, [ha0B, ha1B]]]
  v5_auto_ops
  v5_opt_dealloc_ite m, up.bufCt1, uc.ct1, up.capCt1, vct, pa, sa, hct, hheap => (
    v5_step_jmp
    ipm goal apply by (arm9_err_374 c x24 up.bufCt1 0#64 .stateDecode pa sa hok)
    dsimp only [baseB]; ipm frame [hctx, h8, hsretU, hpbB, hheap, ha0B, ha1B]
    ipm goal apply by (spqrErrWitness_stateDecode _ _); ipm goal pure)

private theorem arm9_err_370 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (baseB c pa sa ∗ ptsTo up.bufEs .full uc.es ∗
      ptsToUninit (up.bufEs + BitVec.ofNat 64 uc.es.length) (up.capEs - uc.es.length) ∗
      m.Block up.bufEs up.capEs ∗ IteBuf m up.bufCt1 uc.ct1 up.capCt1 ∗
      (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 370 [.int .w64 up.bufEs, .int .w64 (BitVec.ofNat 64 up.capEs),
        .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 up.capCt1),
        .int .w64 x24, .int .w64 up.bufCt1] := by
  dsimp only [baseB]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hesBs, [hesTail, [hesBlk, [hct, [ha0B, ha1B]]]]]]
  v5_auto_ops
  have hesU_lem : (ptsTo up.bufEs .full uc.es ∗
      ptsToUninit (up.bufEs + BitVec.ofNat 64 uc.es.length) (up.capEs - uc.es.length)) ⊢
      |==> ptsToUninit up.bufEs up.capEs :=
    StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ up.bufEs (up.bufEs + BitVec.ofNat 64 uc.es.length)
      uc.es.length (up.capEs - uc.es.length) up.capEs
      (ptsTo_uninit_of_full up.bufEs uc.es) (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) rfl
      (by have := up.es_le; omega) (by have := up.es_le; have := up.es63; omega)
  ipm have hesB consuming [hesBs, hesTail] by hesU_lem
  v5_call_dealloc_bupd m, up.bufEs, up.capEs, pa, sa, hesB, hesBlk, hheap, up.es_ne
  v5_auto_steps; v5_jump_fast
  ipm goal apply by (arm9_err_371 c uc up x24 pa sa hok)
  dsimp only [baseB]; ipm frame!

private theorem arm9_err_312 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (baseB c pa sa ∗ up.liveHeaps ∗ (|==> ptsToUninit c.a0 104) ∗
      W0 c.a0 104 (BitVec.ofNat 64 up.capMk) ∗ (|==> U0 c.a0 112 2200) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 312 [.int .w64 up.bufHdr, .int .w64 (BitVec.ofNat 64 up.capRk),
        .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 up.capHdr),
        .int .w64 up.bufMk, .int .w64 (BitVec.ofNat 64 up.capCt1),
        .int .w64 x24, .int .w64 up.bufCt1, .int .w64 up.bufRk,
        .int .w64 (BitVec.ofNat 64 up.capEs), .int .w64 up.bufEs] := by
  have vrk : VecProps up.bufRk uc.auth.rootKey up.capRk := ⟨up.rk_le, up.rk63, up.rk_ne, up.rk_bnd⟩
  have vmk : VecProps up.bufMk uc.auth.macKey up.capMk := ⟨up.mk_le, up.mk63, up.mk_ne, up.mk_bnd⟩
  have vhdr : VecProps up.bufHdr uc.hdr up.capHdr := ⟨up.hdr_le, up.hdr63, up.hdr_ne, up.hdr_bnd⟩
  have h316 : ∀ (x24' : BitVec 64),
      (baseB c pa sa ∗ IteBuf m up.bufHdr uc.hdr up.capHdr ∗
        IteBuf m up.bufEs uc.es up.capEs ∗ IteBuf m up.bufCt1 uc.ct1 up.capCt1 ∗
        (|==> ptsToUninit c.a0 2312) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 316 [.int .w64 up.bufHdr, .int .w64 c.sretPtr,
        .int .w64 (BitVec.ofNat 64 up.capCt1), .int .w64 (BitVec.ofNat 64 up.capHdr),
        .int .w64 x24', .int .w64 up.bufCt1, .int .w64 (BitVec.ofNat 64 up.capEs),
        .int .w64 up.bufEs] := by
    intro x24'; dsimp only [baseB]
    ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hhdr, [hes, [hct, [ha0B, ha1B]]]]]
    v5_auto_ops
    v5_opt_dealloc_ite m, up.bufHdr, uc.hdr, up.capHdr, vhdr, pa, sa, hhdr, hheap => (
      v5_auto_ops
      by_cases hc : up.capEs = 0
      · ipm have pure _hTriv consuming [hes] by
          ((ite_emp_eq_zero hc).trans (Entails.of_eq (AtomSep.pure_true).symm))
        v5_br_true (ofNat64_beq_zero_true hc)
        ipm goal apply by (arm9_err_371 c uc up _ pa sa hok)
        dsimp only [baseB]; ipm frame!
      · ipm have [hesBs, [hesTail, hesBlk]] consuming [hes] by (ite_emp_ne_zero hc)
        v5_br_false (ofNat64_beq_zero_false up.es63 hc)
        v5_step_jmp
        ipm goal apply by (arm9_err_370 c uc up _ pa sa hok)
        dsimp only [baseB]; ipm frame!)
  dsimp only [Ct1SentUcParts.liveHeaps, baseB, W0, U0]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [[hrk, [hmk, [hhdr, [hes, hct]]]], [ha0aB, [h104, [ha0bB, ha1B]]]]]
  v5_auto_ops
  v5_opt_dealloc_ite m, up.bufRk, uc.auth.rootKey, up.capRk, vrk, pa, sa, hrk, hheap => (
    v5_auto_ops
    ipm have h104B consuming [h104] by (bupd_reclaim_w8 (c.a0 + 104#64) (BitVec.ofNat 64 up.capMk))
    ipm have ha0_112B consuming [ha0aB, h104B] by (bupd_merge_uninit_pair c.a0 104 8 112 (by decide) (by decide))
    ipm have ha0B consuming [ha0_112B, ha0bB] by (bupd_merge_uninit_pair c.a0 112 2200 2312 (by decide) (by decide))
    v5_opt_dealloc_ite m, up.bufMk, uc.auth.macKey, up.capMk, vmk, pa, sa, hmk, hheap => (
      ipm goal apply by (h316 _)
      dsimp only [baseB]; ipm frame!))

private theorem arm9_err_362 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (baseB c pa sa ∗ up.liveHeaps ∗ (|==> ptsToUninit c.a0 80) ∗ W0 c.a0 80 up.bufEs ∗ (|==> U0 c.a0 88 8) ∗
      W0 c.a0 96 (BitVec.ofNat 64 up.capRk) ∗ W0 c.a0 104 (BitVec.ofNat 64 up.capMk) ∗
      (|==> U0 c.a0 112 8) ∗ W0 c.a0 120 (BitVec.ofNat 64 up.capEs) ∗ (|==> U0 c.a0 128 16) ∗
      W0 c.a0 144 up.bufHdr ∗ (|==> U0 c.a0 152 16) ∗ W0 c.a0 168 up.bufMk ∗ (|==> U0 c.a0 176 40) ∗
      W0 c.a0 216 (BitVec.ofNat 64 up.capHdr) ∗ (|==> U0 c.a0 224 2088) ∗ (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 362 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 up.capCt1),
        .int .w64 x24, .int .w64 up.bufCt1, .int .w64 up.bufRk] := by
  have vrk : VecProps up.bufRk uc.auth.rootKey up.capRk := ⟨up.rk_le, up.rk63, up.rk_ne, up.rk_bnd⟩
  have vmk : VecProps up.bufMk uc.auth.macKey up.capMk := ⟨up.mk_le, up.mk63, up.mk_ne, up.mk_bnd⟩
  have vhdr : VecProps up.bufHdr uc.hdr up.capHdr := ⟨up.hdr_le, up.hdr63, up.hdr_ne, up.hdr_bnd⟩
  have h366 : ∀ (x24' : BitVec 64),
      (baseB c pa sa ∗ IteBuf m up.bufHdr uc.hdr up.capHdr ∗
        IteBuf m up.bufEs uc.es up.capEs ∗ IteBuf m up.bufCt1 uc.ct1 up.capCt1 ∗
        (|==> ptsToUninit c.a0 80) ∗ W0 c.a0 80 up.bufEs ∗ (|==> U0 c.a0 88 32) ∗
        W0 c.a0 120 (BitVec.ofNat 64 up.capEs) ∗ (|==> U0 c.a0 128 16) ∗ W0 c.a0 144 up.bufHdr ∗
        (|==> U0 c.a0 152 64) ∗ W0 c.a0 216 (BitVec.ofNat 64 up.capHdr) ∗ (|==> U0 c.a0 224 2088) ∗
        (|==> ptsToUninit c.a1 8)) ⊢
      SWP c 366 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 up.capCt1),
        .int .w64 x24', .int .w64 up.bufCt1] := by
    intro x24'; dsimp only [baseB, W0, U0]
    ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hhdr, [hes, [hct, [hg0B, [h80, [hg88B, [h120, [hg128B, [h144, [hg152B, [h216, [hg224B, ha1B]]]]]]]]]]]]]
    v5_auto_ops
    v5_opt_dealloc_ite m, up.bufHdr, uc.hdr, up.capHdr, vhdr, pa, sa, hhdr, hheap => (
      v5_auto_ops
      have ha0B_lem : ((|==> ptsToUninit c.a0 80) ∗ ptsTo (c.a0 + 80#64) .full (leBytes64 up.bufEs) ∗
          (|==> ptsToUninit (c.a0 + 88#64) 32) ∗ ptsTo (c.a0 + 120#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
          (|==> ptsToUninit (c.a0 + 128#64) 16) ∗ ptsTo (c.a0 + 144#64) .full (leBytes64 up.bufHdr) ∗
          (|==> ptsToUninit (c.a0 + 152#64) 64) ∗ ptsTo (c.a0 + 216#64) .full (leBytes64 (BitVec.ofNat 64 up.capHdr)) ∗
          (|==> ptsToUninit (c.a0 + 224#64) 2088)) ⊢ |==> ptsToUninit c.a0 2312 := by
        have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 80#64) 80 8 88
          Entails.rfl (bupd_reclaim_w8 (c.a0 + 80#64) up.bufEs) rfl rfl (by decide)
        have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 88#64) 88 32 120
          h1 Entails.rfl rfl rfl (by decide)
        have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 120#64) 120 8 128
          h2 (bupd_reclaim_w8 (c.a0 + 120#64) (BitVec.ofNat 64 up.capEs)) rfl rfl (by decide)
        have h4 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 128#64) 128 16 144
          h3 Entails.rfl rfl rfl (by decide)
        have h5 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 144#64) 144 8 152
          h4 (bupd_reclaim_w8 (c.a0 + 144#64) up.bufHdr) rfl rfl (by decide)
        have h6 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 152#64) 152 64 216
          h5 Entails.rfl rfl rfl (by decide)
        have h7 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 216#64) 216 8 224
          h6 (bupd_reclaim_w8 (c.a0 + 216#64) (BitVec.ofNat 64 up.capHdr)) rfl rfl (by decide)
        have h8 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 224#64) 224 2088 2312
          h7 Entails.rfl rfl rfl (by decide)
        exact (Entails.of_eq (by sep_perm)).trans h8
      by_cases hc : up.capEs = 0
      · ipm have pure _hTriv consuming [hes] by
          ((ite_emp_eq_zero hc).trans (Entails.of_eq (AtomSep.pure_true).symm))
        v5_br_true (ofNat64_beq_zero_true hc)
        ipm have ha0B consuming [hg0B, h80, hg88B, h120, hg128B, h144, hg152B, h216, hg224B] by ha0B_lem
        ipm goal apply by (arm9_err_371 c uc up _ pa sa hok)
        dsimp only [baseB]; ipm frame!
      · ipm have [hesBs, [hesTail, hesBlk]] consuming [hes] by (ite_emp_ne_zero hc)
        v5_br_false (ofNat64_beq_zero_false up.es63 hc)
        v5_step_jmp
        ipm have ha0B consuming [hg0B, h80, hg88B, h120, hg128B, h144, hg152B, h216, hg224B] by ha0B_lem
        ipm goal apply by (arm9_err_370 c uc up _ pa sa hok)
        dsimp only [baseB]; ipm frame!)
  dsimp only [Ct1SentUcParts.liveHeaps, baseB, W0, U0]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [[hrk, [hmk, [hhdr, [hes, hct]]]],
    [hg0B, [h80, [hg88B, [h96, [h104, [hg112B, [h120, [hg128B, [h144, [hg152B, [h168, [hg176B, [h216, [hg224B, ha1B]]]]]]]]]]]]]]]]
  v5_auto_ops
  v5_opt_dealloc_ite m, up.bufRk, uc.auth.rootKey, up.capRk, vrk, pa, sa, hrk, hheap => (
    v5_auto_ops
    have hg88_32_lem : ((|==> ptsToUninit (c.a0 + 88#64) 8) ∗ ptsTo (c.a0 + 96#64) .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
        ptsTo (c.a0 + 104#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗ (|==> ptsToUninit (c.a0 + 112#64) 8)) ⊢
        |==> ptsToUninit (c.a0 + 88#64) 32 := by
      have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 88#64) (c.a0 + 96#64) 8 8 16
        Entails.rfl (bupd_reclaim_w8 (c.a0 + 96#64) (BitVec.ofNat 64 up.capRk)) (by bv_omega) rfl (by decide)
      have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 88#64) (c.a0 + 104#64) 16 8 24
        h1 (bupd_reclaim_w8 (c.a0 + 104#64) (BitVec.ofNat 64 up.capMk)) (by bv_omega) rfl (by decide)
      have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 88#64) (c.a0 + 112#64) 24 8 32
        h2 Entails.rfl (by bv_omega) rfl (by decide)
      exact (Entails.of_eq (by sep_perm)).trans h3
    ipm have hg88_32B consuming [hg88B, h96, h104, hg112B] by hg88_32_lem
    v5_opt_dealloc_ite m, up.bufMk, uc.auth.macKey, up.capMk, vmk, pa, sa, hmk, hheap => (
      have hg152_64_lem : ((|==> ptsToUninit (c.a0 + 152#64) 16) ∗ ptsTo (c.a0 + 168#64) .full (leBytes64 up.bufMk) ∗
          (|==> ptsToUninit (c.a0 + 176#64) 40)) ⊢ |==> ptsToUninit (c.a0 + 152#64) 64 := by
        have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 152#64) (c.a0 + 168#64) 16 8 24
          Entails.rfl (bupd_reclaim_w8 (c.a0 + 168#64) up.bufMk) (by bv_omega) rfl (by decide)
        have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 152#64) (c.a0 + 176#64) 24 40 64
          h1 Entails.rfl (by bv_omega) rfl (by decide)
        exact (Entails.of_eq (by sep_perm)).trans h2
      ipm have hg152_64B consuming [hg152B, h168, hg176B] by hg152_64_lem
      ipm goal apply by (h366 _)
      dsimp only [baseB, W0, U0]; ipm frame!))

set_option maxRecDepth 4096 in
private theorem arm9_ok_114 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (b248 : List (BitVec 8)) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .ok (.ct1Acknowledged { uc := uc, receiving_ek := dec }))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hb248_len : b248.length = 16) (hb248_r7 : readSlice b248 7 8 = leBytes64 uc.epoch)
    (hb248_t8 : b248.take 8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (baseB c pa sa ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 64 ∗ W0 c.a0 64 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      W0 c.a0 72 (BitVec.ofNat 64 uc.es.length) ∗ W0 c.a0 80 up.bufEs ∗ U0 c.a0 88 8 ∗
      W0 c.a0 96 (BitVec.ofNat 64 up.capRk) ∗ W0 c.a0 104 (BitVec.ofNat 64 up.capMk) ∗
      U0 c.a0 112 8 ∗ W0 c.a0 120 (BitVec.ofNat 64 up.capEs) ∗
      W0 c.a0 128 (BitVec.ofNat 64 uc.hdr.length) ∗ U0 c.a0 136 8 ∗ W0 c.a0 144 up.bufHdr ∗
      U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 up.capHdr) ∗
      ptsTo (c.a0 + 224#64) .full (leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8)))) ∗
      U0 c.a0 228 12 ∗ W0 c.a0 240 (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
      P0 c.a0 248 b248 ∗ U0 c.a0 264 1632 ∗ W0 c.a0 1896 (BitVec.ofNat 64 cap0) ∗
      P0 c.a0 1904 mid376 ∗ W0 c.a0 2280 (BitVec.ofNat 64 dec.ptsNeeded) ∗
      W0 c.a0 2288 wDone ∗ U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 114 [.int .w64 (BitVec.ofNat 64 cap0), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 (c.allocaBase 0 + 1904#64),
        .int .w64 (c.allocaBase 0 + 592#64), .int .w64 (BitVec.ofNat 64 up.capCt1),
        .int .w64 (c.allocaBase 0 + 864#64), .int .w64 up.bufCt1, .int .w64 up.bufRk] := by
  dsimp only [baseB, W0, U0, P0, sretInitOwn]
  rw [hres]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpbB, hheap]]]], [hucH, [hcore, [hg0, [h64, [h72, [h80, [hg88, [h96,
    [h104, [hg112, [h120, [h128, [hg136, [h144, [hg152, [h168, [hg176, [h216, [h224, [hg228, [h240, [h248,
    [hg264, [h1896, [hmidP, [h2280, [h2288, [hg2296, ha1]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  v5_split_uo hg136, c.a0, 136, [4, 4] => [hg136a, hb94u]
  v5_split_uo hg152, c.a0, 152, [8, 8] => [hg152a, h160u]
  v5_split_uo hg176, c.a0, 176, [4, 4, 8, 16, 8] => [hg176a, [h180u, [h184u, [hg192, h208u]]]]
  v5_split_uo hg228, c.a0, 228, [4, 8] => [hg228a, h232u]
  v5_split_uo hg264, c.a0, 264, [312, 8, 32, 232, 8, 24, 8, 16, 992] =>
    [hs100u, [hg576, [hu250u, [h616_all, [hg848, [hu360lo, [hu360m, [hu360hi, hg904]]]]]]]]
  v5_split_uo h616_all, c.a0, 616, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8] =>
    [h616u, [h632u, [h648u, [h664u, [h680u, [h696u, [h712u, [h728u, [h744u, [h760u, [h776u, [h792u, [h808u, [h824u, h840u]]]]]]]]]]]]]]
  set mid384 := mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)
  have hmid384 : mid384.length = 384 := by simp [mid384, hmid]
  have hm_mid384 : (ptsTo (c.a0 + 1904#64) .full mid376 ∗
      ptsTo (c.a0 + 2280#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded))) =
      ptsTo (c.a0 + 1904#64) .full mid384 := by
    symm; rw [ptsTo_append (by simp [hmid]), hmid, BitVec.add_assoc, ← BitVec.ofNat_add]
  ipm have hmid384P consuming [hmidP, h2280] by (Entails.of_eq hm_mid384)
  set b240 := leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length) ++ b248
  have hb240_len : b240.length = 24 := by simp [b240, hb248_len]
  have hm_b240 : (ptsTo (c.a0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
      ptsTo (c.a0 + 248#64) .full b248) = ptsTo (c.a0 + 240#64) .full b240 := by
    symm; rw [ptsTo_append (by simp [hb248_len]), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
  ipm have hb240P consuming [h240, h248] by (Entails.of_eq hm_b240)
  v5_enter
  ipm update ⟨pure b94, pure hb94, hb94⟩ from hyp hb94u
  ipm update ⟨pure s100tail, pure hs100t, hs100t⟩ from hyp hs100u
  ipm update ⟨pure u250, pure hu250, hu250⟩ from hyp hu250u
  ipm update ⟨pure u360lo, pure hu360lo, h856⟩ from hyp hu360lo
  ipm update ⟨pure u360m, pure hu360m, hu360m⟩ from hyp hu360m
  ipm update ⟨pure u360hi, pure hu360hi, h888⟩ from hyp hu360hi
  v5_auto_steps; v5_jump_fast
  have hr15 : word64OfBytesLE (readSlice b240 15 8) 0 = uc.epoch := by
    have h : readSlice b240 15 8 = leBytes64 uc.epoch := by
      unfold readSlice; dsimp only [b240]
      rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; decide), leBytes64_length, List.nil_append]
      exact hb248_r7
    rw [h, AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hr0 : word64OfBytesLE (readSlice b240 0 8) 0 = BitVec.ofNat 64 uc.auth.rootKey.length := by
    rw [readSlice_append_left (by simp), show readSlice (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) 0 8 =
      leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length) by unfold readSlice; simp, AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hr8 : readSlice b240 8 8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1 := by
    unfold readSlice; dsimp only [b240]
    rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]), leBytes64_length, List.nil_append, Nat.sub_self, List.drop_zero]
    exact hb248_t8
  rw [hr15, hr0, hr8]
  v5_step_jmp
  ipm update hpbU from hyp hpbB
  ipm have [h240, h248] consuming [hb240P] by (Entails.of_eq hm_b240.symm)
  v5_reclaim [hg0 h64 h72 h80 hg88 h96 h104 hg112 h120 h128 hg136a] => hg0_140
  v5_reclaim [h144 hg152a] => hg144_16
  v5_reclaim [h168 hg176a] => hg168_12
  v5_reclaim [h216 h224 hg228a] => hg216_16
  v5_reclaim [h240] => hg240
  have hm_s100 : (ptsTo (c.a0 + 248#64) .full b248 ∗ ptsTo (c.a0 + 264#64) .full s100tail) =
      ptsTo (c.a0 + 248#64) .full (b248 ++ s100tail) := by
    symm; rw [ptsTo_append (by simp [hb248_len, hs100t]), hb248_len, BitVec.add_assoc, ← BitVec.ofNat_add]
  ipm have hs100 consuming [h248, hs100t] by (Entails.of_eq hm_s100)
  have hm400 : (ptsTo (c.a0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗
      ptsTo (c.a0 + 1904#64) .full mid384 ∗ ptsTo (c.a0 + 2288#64) .full (leBytes64 wDone)) =
      ptsTo (c.a0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384 ++ leBytes64 wDone) := by
    rw [merge_pts_off (base := c.a0) (o1 := 1904) (o2 := 2288) (n1 := 384) (n2 := 8) _ _ hmid384 (leBytes64_length _),
      merge_pts_off (base := c.a0) (o1 := 1896) (o2 := 1904) (n1 := 8) (n2 := 392) _ _ (leBytes64_length _) (by simp [hmid384])]
    dsimp only [mid384]; simp only [List.append_assoc]
  ipm have hdec400 consuming [h1896, hmid384P, h2288] by (Entails.of_eq hm400)
  ipm have hdec416B consuming [hdec400, hg2296] by
    (v2_split_400_to_s770 c.a0 (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384 ++ leBytes64 wDone) (by simp [hmid384]))
  ipm update [hs770, hg1936] from hyp hdec416B
  ipm have hs250 consuming [hu250, h616u, h632u, h648u, h664u, h680u, h696u, h712u, h728u, h744u,
    h760u, h776u, h792u, h808u, h824u, h840u] by (stage_merge_s250_R c.a0 u250 mid384 24 hu250 (by omega))
  set x8hi := word64OfBytesLE ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1) 0
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice mid384 1 16) 0)))
      15 (leBytes64 (word64OfBytesLE (readSlice mid384 16 8) 0))
  set b888 := writeSlice (writeSlice u360hi 7 (leBytes64 uc.epoch)) 0 (leBytes64 x8hi)
  have hb856_len : b856.length = 24 := by
    have h1 := writeSlice_length_eq (xs := u360lo) (ys := leBytes128 (word128OfBytesLE (readSlice mid384 1 16) 0)) (off := 0) (by rw [hu360lo, leBytes128_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360lo, leBytes64_length]; decide)).trans (h1.trans hu360lo)
  have hb888_len : b888.length = 16 := by
    have h1 := writeSlice_length_eq (xs := u360hi) (ys := leBytes64 uc.epoch) (off := 7) (by rw [hu360hi, leBytes64_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360hi, leBytes64_length]; decide)).trans (h1.trans hu360hi)
  ipm have hs360 consuming [h856, hu360m, h888] by
    (v2_stage_merge_s360 c.a0 b856 u360m b888 hb856_len hu360m hb888_len)
  set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice mid384 0 1).headD 0#8))
  set s250 := u250 ++ readSlice mid384 24 232
  set s360 := b856 ++ u360m ++ b888
  set s770 := (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384 ++ leBytes64 wDone).take 40
  have hrmid : ∀ o n, o + n ≤ 376 → readSlice mid384 o n = readSlice mid376 o n := fun o n h => by
    dsimp only [mid384]; exact readSlice_append_left (by omega)
  have hs100_len : (b248 ++ s100tail).length = 328 := by simp [hb248_len, hs100t]
  have hs250_len : s250.length = 264 := by simp [s250, hu250, readSlice_length (show 24 + 232 ≤ mid384.length by omega)]
  have hs360_len : s360.length = 48 := by simp [s360, hb856_len, hu360m, hb888_len]
  have hs770_len : s770.length = 40 := by simp [s770, List.length_take, hmid384]
  have hs360_lo : s360.take 23 = readSlice mid376 1 23 := by
    dsimp only [s360]; rw [List.append_assoc, List.take_append_of_le_length (by omega)]; dsimp only [b856]
    rw [hrmid 1 16 (by decide), hrmid 16 8 (by decide),
      leBytes128_word128_readSlice16 mid376 1 (by omega), leBytes64_word64_readSlice8 mid376 16 (by omega)]
    exact (ws_s360_lo_take23 u360lo mid376 1 hu360lo (by omega)).2
  have hs360_hi : readSlice s360 0x20 15 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch := by
    rw [show readSlice s360 0x20 15 = (s360.drop 32).take 15 from rfl]; dsimp only [s360]
    rw [List.drop_append, show (b856 ++ u360m).length = 32 by simp [hb856_len, hu360m],
      List.drop_of_length_le (by simp [hb856_len, hu360m]), List.nil_append, Nat.sub_self, List.drop_zero]
    exact ws_s360_hi_arm9 u360hi (BitVec.ofNat 64 uc.ct1.length) uc.epoch hu360hi
  have hs250_hi : s250.drop 0x20 = readSlice mid376 24 232 := by
    dsimp only [s250]; rw [List.drop_append, hu250, List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero,
      hrmid 24 232 (by decide)]
  have hv4_eq : leBytes128 (word128OfBytesLE (readSlice mid384 368 16) 0) =
      readSlice mid376 368 8 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) := by
    rw [leBytes128_word128_readSlice16 mid384 368 (by omega)]; unfold readSlice; dsimp only [mid384]
    rw [List.drop_append_of_le_length (by omega), List.take_append, show (mid376.drop 368).length = 8 by simp [hmid],
      List.take_of_length_le (show (mid376.drop 368).length ≤ 16 by simp [hmid]),
      List.take_of_length_le (show (mid376.drop 368).length ≤ 8 by simp [hmid]),
      show 16 - 8 = 8 by decide, List.take_of_length_le (by simp)]
  have hbbc0 : bbc.getD 0 0#8 = mid376.getD 0 0#8 := by
    dsimp only [bbc]; rw [hrmid 0 1 (by decide), list_headD_eq_getD0]
    have h : (leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 0 1).getD 0 0#8))).getD 0 0#8 = (readSlice mid376 0 1).getD 0 0#8 := by
      unfold leBytes32; simp only [List.getD_cons_zero]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 32 by omega]
    rw [h]; cases mid376 with | nil => simp at hmid | cons _ _ => rfl
  have hx21_t8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8)))).truncate 8 =
      (BitVec.ofNat 64 uc.ct1.length).truncate 8 := by
    have hb : (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8 = (BitVec.ofNat 64 uc.ct1.length).truncate 8 := by
      unfold leBytes64; simp only [List.headD_cons]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [hb]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
  have hl8 (o : Nat) (ho : o + 8 ≤ 376) : leBytes64 (word64OfBytesLE (readSlice mid384 o 8) 0) = readSlice mid376 o 8 := by
    rw [hrmid o 8 ho]; exact leBytes64_word64_readSlice8 mid376 o (by omega)
  have ha864 : c.allocaBase 0 + 864#64 = c.a0 + 856#64 := by dsimp only [StatesV5Ctx.a0]; bv_omega
  have ha592 : c.allocaBase 0 + 592#64 = c.a0 + 584#64 := by dsimp only [StatesV5Ctx.a0]; bv_omega
  rw [ha864, ha592]
  ipm goal apply by (wp_ok_429 c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 wDone bbc
    (word64OfBytesLE (readSlice mid384 304 8) 0) (word64OfBytesLE (readSlice mid384 352 8) 0)
    (word64OfBytesLE (readSlice mid384 272 8) 0) (b248 ++ s100tail) s250 s360 s770
    (word64OfBytesLE (readSlice mid384 288 8) 0)
    (up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
    pa sa hb94 (leBytes32_length _) hs100_len hs250_len hs360_len hs770_len hpa hsa ?_)
  · dsimp only [V2OkStageGaps, V2OkStageOwn] at *; ipm frame!
  · rw [hres]
    have htail := pack_tail_218 c.sretPtr b94 (b248 ++ s100tail) s250 s770 hs100_len (by omega) hs770_len
    have hmid0 : [bbc.getD 0 0#8] = readSlice mid376 0 1 := by
      rw [hbbc0]; cases mid376 with | nil => simp at hmid | cons _ _ => rfl
    have hm090 := merge_sret_090_190 c.sretPtr bbc s250 s360 hs250_len hs360_len
    rw [show sretBytes090_190 bbc s250 s360 = readSlice mid376 0 256 by
      unfold sretBytes090_190
      rw [hmid0, hs360_lo, hs250_hi, readSlice_adj_append mid376 0 1 23 (by omega),
        readSlice_adj_append mid376 0 24 232 (by omega)]] at hm090
    have hm60 : ptsTo (c.sretPtr + 0x60#64) .full
        ([(BitVec.ofNat 64 uc.es.length).truncate 8] ++ (leBytes64 (BitVec.ofNat 64 uc.es.length >>> 8)).take 7) =
        ptsToU64 (c.sretPtr + 0x60#64) .full (BitVec.ofNat 64 uc.es.length) := by rw [lsr8_reconstruct_u64]; rfl
    have hm78 : ptsTo (c.sretPtr + 0x78#64) .full
        ([(BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
          ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8)))).truncate 8] ++
          readSlice s360 0x20 15) =
        (ptsToU64 (c.sretPtr + 0x78#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
          ptsToU64 (c.sretPtr + 0x80#64) .full uc.epoch) := by
      rw [hx21_t8, hs360_hi, ← List.append_assoc, byte0_append_drop1_u64, ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
    have hm200 : ptsTo (c.sretPtr + 0x200#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 368 16) 0)) =
        (ptsTo (c.sretPtr + 0x200#64) .full (readSlice mid376 368 8) ∗
          ptsToU64 (c.sretPtr + 0x208#64) .full (BitVec.ofNat 64 dec.ptsNeeded)) := by
      dsimp only [ptsToU64]
      rw [hv4_eq, ptsTo_append (by rw [readSlice_length (show 368 + 8 ≤ mid376.length by omega), leBytes64_length]; decide),
        readSlice_length (show 368 + 8 ≤ mid376.length by omega), BitVec.add_assoc]; rfl
    have hm_mid : (ptsTo (c.sretPtr + 0x90#64) .full (readSlice mid376 0 256) ∗
        ptsToU64 (c.sretPtr + 0x190#64) .full (word64OfBytesLE (readSlice mid384 256 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x198#64) .full (word64OfBytesLE (readSlice mid384 264 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a0#64) .full (word64OfBytesLE (readSlice mid384 272 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a8#64) .full (word64OfBytesLE (readSlice mid384 280 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b0#64) .full (word64OfBytesLE (readSlice mid384 288 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b8#64) .full (word64OfBytesLE (readSlice mid384 296 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1c0#64) .full (word64OfBytesLE (readSlice mid384 304 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1c8#64) .full (word64OfBytesLE (readSlice mid384 312 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1d0#64) .full (word64OfBytesLE (readSlice mid384 320 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1d8#64) .full (word64OfBytesLE (readSlice mid384 328 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1e0#64) .full (word64OfBytesLE (readSlice mid384 336 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1e8#64) .full (word64OfBytesLE (readSlice mid384 344 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1f0#64) .full (word64OfBytesLE (readSlice mid384 352 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1f8#64) .full (word64OfBytesLE (readSlice mid384 360 8) 0) ∗
        ptsTo (c.sretPtr + 0x200#64) .full (readSlice mid376 368 8)) = ptsTo ((c.sretPtr + 0x88#64) + 8#64) .full mid376 := by
      dsimp only [ptsToU64]
      rw [hl8 256 (by decide), hl8 264 (by decide), hl8 272 (by decide), hl8 280 (by decide),
        hl8 288 (by decide), hl8 296 (by decide), hl8 304 (by decide), hl8 312 (by decide),
        hl8 320 (by decide), hl8 328 (by decide), hl8 336 (by decide), hl8 344 (by decide),
        hl8 352 (by decide), hl8 360 (by decide)]
      have mstep (o1 o2 a1 n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : a1 + n1 + n2 ≤ 376 := by decide) :
          (ptsTo (c.sretPtr + BitVec.ofNat 64 o1) .full (readSlice mid376 a1 n1) ∗
            ptsTo (c.sretPtr + BitVec.ofNat 64 o2) .full (readSlice mid376 (a1 + n1) n2)) =
            ptsTo (c.sretPtr + BitVec.ofNat 64 o1) .full (readSlice mid376 a1 (n1 + n2)) := by
        rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
          readSlice_adj_append mid376 a1 n1 n2 (by omega)]
      rw [mstep 0x1f8 0x200 360 8 8, mstep 0x1f0 0x1f8 352 8 16, mstep 0x1e8 0x1f0 344 8 24,
        mstep 0x1e0 0x1e8 336 8 32, mstep 0x1d8 0x1e0 328 8 40, mstep 0x1d0 0x1d8 320 8 48,
        mstep 0x1c8 0x1d0 312 8 56, mstep 0x1c0 0x1c8 304 8 64, mstep 0x1b8 0x1c0 296 8 72,
        mstep 0x1b0 0x1b8 288 8 80, mstep 0x1a8 0x1b0 280 8 88, mstep 0x1a0 0x1a8 272 8 96,
        mstep 0x198 0x1a0 264 8 104, mstep 0x190 0x198 256 8 112, mstep 0x90 0x190 0 256 120,
        show readSlice mid376 0 376 = mid376 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)],
        BitVec.add_assoc]; rfl
    have hp_rk := pack_byteVec_hdr m (c.sretPtr + 8#64) uc.auth.rootKey up.capRk up.bufRk (add_ofNat_bound c.hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
    have hp_mk := pack_byteVec_hdr m (c.sretPtr + 0x20#64) uc.auth.macKey up.capMk up.bufMk (add_ofNat_bound c.hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
    have hp_hdr := pack_byteVec_hdr m (c.sretPtr + 0x38#64) uc.hdr up.capHdr up.bufHdr (add_ofNat_bound c.hsret (by decide)) up.hdr_le up.hdr63 up.hdr_ne up.hdr_bnd
    have hp_es := pack_byteVec_hdr m (c.sretPtr + 0x50#64) uc.es up.capEs up.bufEs (add_ofNat_bound c.hsret (by decide)) up.es_le up.es63 up.es_ne up.es_bnd
    have hp_ct1 := pack_byteVec_hdr m (c.sretPtr + 0x68#64) uc.ct1 up.capCt1 up.bufCt1 (add_ofNat_bound c.hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
    have hp_dec := pack_polyDecoder_u64Done m.Block (c.sretPtr + 0x88#64) dec cap0 mid376 (BitVec.ofNat 64 cap0) (BitVec.ofNat 64 dec.ptsNeeded) wDone
      (add_ofNat_bound c.hsret (by decide)) hmid rfl rfl hwDone
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm090 hm60 hm78 hm200 hm_mid hp_rk hp_mk hp_hdr hp_es hp_ct1 hp_dec
    dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, UnchunkedCt1SentOwn, AuthenticatorOwn,
      Ct1SentUcParts.liveHeaps, spqrAuthApi, mkOk429Regs, Option.getD]
    rw [leBytes128_simdIns64_hi, ptsTo_leBytes64_pair]
    simp only [show ({ toFin := ⟨11, by decide⟩ } : BitVec 64) = 11#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    ipm enter as [[hw0, [hw8, [hw10, [hw18, [hw20, [hw28, [hw30, [hw38, [hw40, [hw48, [hw50, [hw58, [hw60, [[hw68, hw70],
      [hw78, [hw88, [hw90, [hwa8, [hw190, [hw198, [hw1a0, [hw1a8, [hw1b0, [hw1b8, [hw1c0, [hw1c8,
      [hw1d0, [hw1d8, [hw1e0, [hw1e8, [hw1f0, [hw1f8, [hw200, [hw210, [hw218, [hw230, hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],
      [[hrkH, [hmkH, [hhdrH, [hesH, hctH]]]], hcore]]
    ipm have ⟨pure tail, pure htl, htlP⟩ consuming [hw218, hw230, hw378] by htail
    ipm have hw60' consuming [hw60] by (Entails.of_eq hm60)
    ipm have [hw78', hw80'] consuming [hw78] by (Entails.of_eq hm78)
    ipm have [hw200', hw208'] consuming [hw200] by (Entails.of_eq hm200)
    ipm have hw90_all consuming [hw90, hwa8] by (Entails.of_eq hm090)
    ipm have hmidO consuming [hw90_all, hw190, hw198, hw1a0, hw1a8, hw1b0, hw1b8, hw1c0, hw1c8, hw1d0, hw1d8, hw1e0, hw1e8, hw1f0, hw1f8, hw200'] by (Entails.of_eq hm_mid)
    ipm have hrkO consuming [hw8, hw10, hw18, hrkH] by hp_rk
    ipm have hmkO consuming [hw20, hw28, hw30, hmkH] by hp_mk
    ipm have hhdrO consuming [hw38, hw40, hw48, hhdrH] by hp_hdr
    ipm have hesO consuming [hw50, hw58, hw60', hesH] by hp_es
    ipm have hctO consuming [hw68, hw70, hw78', hctH] by hp_ct1
    ipm have hdecO consuming [hw88, hmidO, hw208', hw210, hcore] by hp_dec
    ipm goal exists tail; ipm goal split left []; · ipm goal pure; exact ⟨c.hsret, htl⟩
    ipm frame [hw0, hdecO, htlP]
    ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
    ipm frame [hhdrO, hesO, hctO, hw80']
    ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
    ipm frame!

set_option maxRecDepth 4096 in
private theorem arm9_b113_call (v : V1State.Chunked.Ct1Acknowledged)
    (u : V1State.Unchunked.Ct1Sent) (uc : Ct1Sent (spqrAuthApi F))
    (up : Ct1SentUcParts m uc) (rek : PolynomialDecoder) (capDec : Nat)
    (src32 b248 : List (BitVec 8)) (pa1 sa1 : Nat)
    (hpb : c.pb.innerState = some (.ct1Acknowledged v))
    (huc_pb : v.uc = some u) (hrek_pb : v.receivingEk = some rek)
    (hpts576 : rek.ptsNeeded = 0x240#32)
    (hct1_ok : Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc) (h32 : src32.length = 32)
    (hb248_len : b248.length = 16) (hb248_r7 : readSlice b248 7 8 = leBytes64 uc.epoch)
    (hb248_t8 : b248.take 8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1)
    (hpa_dec : c.deps.decPhysNeed (pbToProtoPolyDecoder rek) ≤ pa1)
    (hsa_dec : c.deps.decSlotsNeed (pbToProtoPolyDecoder rek) ≤ sa1)
    (hpa_rem : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - c.deps.decPhysNeed (pbToProtoPolyDecoder rek))
    (hsa_rem : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - c.deps.decSlotsNeed (pbToProtoPolyDecoder rek)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      (|==> ptsToUninit c.pbPtr 0x88) ∗
      ptsTo (c.pbPtr + 0x88#64) .full (leBytes64 (BitVec.ofNat 64 capDec) ++ src32) ∗
      (|==> ptsToUninit (c.pbPtr + 0xb0#64) 48) ∗ OptDecHeap m.Block (some rek) (BitVec.ofNat 64 capDec) src32 ∗
      up.liveHeaps ∗ m.Heap pa1 sa1 ∗ ptsToUninit c.a0 104 ∗
      W0 c.a0 104 (BitVec.ofNat 64 up.capMk) ∗ U0 c.a0 112 136 ∗
      P0 c.a0 248 b248 ∗ (|==> U0 c.a0 264 2048) ∗ ptsToUninit c.a1 8) ⊢
      SWP c 113 [.int .w64 (BitVec.zeroExtend 64 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8)),
        .int .w64 up.bufHdr, .int .w64 (BitVec.ofNat 64 up.capRk), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 (BitVec.ofNat 64 up.capHdr),
        .int .w64 up.bufMk, .int .w64 (word64OfBytesLE (readSlice src32 24 8) 0),
        .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr, .int .w64 (BitVec.ofNat 64 capDec),
        .int .w64 (BitVec.ofNat 64 uc.hdr.length), .int .w64 (BitVec.ofNat 64 up.capCt1),
        .int .w64 (word64OfBytesLE (readSlice src32 0 8) 0),
        .int .w64 (BitVec.ofNat 64 uc.auth.rootKey.length), .int .w64 up.bufCt1,
        .int .w64 up.bufRk, .int .w64 (BitVec.ofNat 64 up.capEs), .int .w64 up.bufEs,
        .int .w64 (BitVec.ofNat 64 uc.es.length), .int .w64 (BitVec.ofNat 64 uc.auth.macKey.length)] := by
  dsimp only [W0, U0, P0]
  ipm enter as [pers hctx, [h8, [hsretU, [hpbLoB, [hpbDec, [hpbHi, [hdecH, [hucH, [hheap, [ha0_0, [h104, [ha0_112, [h248, [ha0_264B, ha1]]]]]]]]]]]]]]
  v5_split_u ha0_0, c.a0, [64, 8, 8, 8, 8, 8] => [hg0, [h64, [h72, [h80, [hg88, h96]]]]]
  v5_split_uo ha0_112, c.a0, 112, [8, 8, 8, 8, 8, 16, 8, 40, 8, 4, 12, 8] =>
    [hg112, [h120, [h128, [hg136, [h144, [hg152, [h168, [hg176, [h216, [h224, [hg228, h240]]]]]]]]]]]
  v5_enter
  v5_step_one; v5_step_one; v5_step_one
  ipm update ha0_264 from hyp ha0_264B
  v5_split_uo ha0_264, c.a0, 264, [640, 8, 24, 8, 952, 400, 16] =>
    [hg264, [h904, [h912u, [h936, [hg944, [h1896u, hg2296]]]]]]
  ipm update ⟨pure d24, pure hd24, h912⟩ from hyp h912u
  set pb40 := leBytes64 (BitVec.ofNat 64 capDec) ++ src32
  have hpb40 : pb40.length = 40 := by simp [pb40, h32]
  v5_auto_steps
  have hpbAll_lem : ((|==> ptsToUninit c.pbPtr 0x88) ∗ ptsTo (c.pbPtr + 0x88#64) .full pb40 ∗
      (|==> ptsToUninit (c.pbPtr + 0xb0#64) 48)) ⊢ |==> ptsToUninit c.pbPtr 224 := by
    have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 136#64) 136 40 176
      Entails.rfl (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ pb40 40 hpb40) rfl rfl (by decide)
    have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 176#64) 176 48 224
      h1 Entails.rfl rfl rfl (by decide)
    exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans h2
  ipm have hpbB consuming [hpbLoB, hpbDec, hpbHi] by hpbAll_lem
  have hr_pb40_9 : readSlice pb40 9 16 = readSlice (src32.take 24) 1 16 := by
    unfold readSlice; dsimp only [pb40]
    rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; decide), leBytes64_length, List.nil_append, List.drop_take, List.take_take]; rfl
  have hr_pb40_24 : readSlice pb40 24 8 = readSlice (src32.take 24) 16 8 := by
    unfold readSlice; dsimp only [pb40]
    rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; decide), leBytes64_length, List.nil_append, List.drop_take, List.take_take]; rfl
  have hw20_eq : BitVec.truncate 8 (word64OfBytesLE (readSlice src32 0 8) 0) =
      BitVec.truncate 8 (word64OfBytesLE (readSlice (src32.take 24) 0 1) 0) := by
    have hhd := congrArg (fun l => l.headD 0#8) (leBytes64_word64_readSlice8 src32 0 (by omega))
    have hlb : (leBytes64 (word64OfBytesLE (readSlice src32 0 8) 0)).headD 0#8 =
        (word64OfBytesLE (readSlice src32 0 8) 0).truncate 8 := by
      unfold leBytes64; simp only [List.headD_cons]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
    rw [← hlb, hhd]
    cases src32 with
    | nil => simp at h32
    | cons b bs => rw [show readSlice ((b :: bs).take 24) 0 1 = [b] from rfl, trunc8_word64_1byte b]; rfl
  have h912_eq : writeSlice (writeSlice (writeSlice d24 0 [BitVec.truncate 8 (word64OfBytesLE (readSlice src32 0 8) 0)]) 1
      (leBytes128 (word128OfBytesLE (readSlice pb40 9 16) 0))) 16
      (leBytes64 (word64OfBytesLE (readSlice pb40 24 8) 0)) = src32.take 24 := by
    rw [hw20_eq, hr_pb40_9, hr_pb40_24, copy24_b1_q16_u8 d24 (src32.take 24) hd24 (by simp [List.length_take, h32]),
      List.take_take]; rfl
  have h936_eq : leBytes64 (word64OfBytesLE (readSlice src32 24 8) 0) = src32.drop 24 := by
    rw [leBytes64_word64_readSlice8 src32 24 (by omega)]
    unfold readSlice; rw [List.take_of_length_le (by simp [List.length_drop, h32])]
  rw [h912_eq, h936_eq]
  ipm have h912_32 consuming [h912, h936] by
    (Entails.of_eq (show (ptsTo (c.a0 + 912#64) .full (src32.take 24) ∗ ptsTo (c.a0 + 936#64) .full (src32.drop 24)) =
        ptsTo (c.a0 + 912#64) .full src32 by
      symm; conv_lhs => rw [← List.take_append_drop 24 src32]
      rw [ptsTo_append (by simp [List.length_take, List.length_drop, h32]),
        show (src32.take 24).length = 24 by simp [h32], BitVec.add_assoc, ← BitVec.ofNat_add]))
  have hre := repack_optPolyDec_some m.Block (c.a0 + 904#64) rek (BitVec.ofNat 64 capDec) src32
    (add_ofNat_bound c.hab (by decide)) h32
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hre
  ipm have hdec904 consuming [h904, h912_32, hdecH] by hre
  obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder rek)
  ipm goal apply by (wpOps_call_ipm (sym := 10) (cc := 7)
    (spec := polyDecFromPbV5Spec m (c.a0 + 1896#64) (c.a0 + 904#64) (pbToProtoPolyDecoder rek) decRes pa1 sa1
      (c.deps.decPhysNeed (pbToProtoPolyDecoder rek)) (c.deps.decSlotsNeed (pbToProtoPolyDecoder rek)))
    ⟨c.a0 + 1896#64, c.a0 + 904#64, pbToProtoPolyDecoder rek, decRes, pa1, sa1, rfl⟩)
  ipm goal split left [h1896u, hdec904, hheap]
  · dsimp only [polyDecFromPbV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ProofLib.V4.Val.as64]
    ipm goal apply by (AtomSep.bupd_intro _)
    ipm goal split left []
    · ipm goal pure
      exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
        hdecRes, add_ofNat_bound c.hab (by decide), add_ofNat_bound c.hab (by decide), hpa_dec, hsa_dec⟩
    · ipm frame!
  ipm intro pure _rets, _hPost
  dsimp only [polyDecFromPbV5Spec]
  ipm have ⟨pure _v0, pure _v1, pure _v2, pure _v3, pure _v4, [pure _hrets, ⟨pure pa2, pure sa2, pure hbud2, hdecOut, h904u, hheap⟩]⟩ from hyp _hPost
  subst _hrets
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  have hg264_1632_lem : (ptsToUninit (c.a0 + 264#64) 640 ∗ ptsToUninit (c.a0 + 904#64) 40 ∗
      ptsToUninit (c.a0 + 944#64) 952) = ptsToUninit (c.a0 + 264#64) 1632 := by
    have h1 := AtomSep.ptsToUninit_split (c.a0 + 264#64) 640 40 (by decide)
    have h2 := AtomSep.ptsToUninit_split (c.a0 + 264#64) 680 952 (by decide)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1 h2
    rw [← sepConj_assoc, ← h1, ← h2]
  ipm have hg264_1632 consuming [hg264, h904u, hg944] by (Entails.of_eq hg264_1632_lem)
  cases decRes with
  | error derr =>
    dsimp only [PolyDecoderFromPbOutOwn, ptsToU64, ptsToU8]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub]
    ipm have [pure _hb, [htag, [htb, hrem391]]] from hyp hdecOut
    v5_auto_steps; v5_br_t
    have hg0_80_lem : (ptsToUninit c.a0 64 ∗ ptsTo (c.a0 + 64#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
        ptsTo (c.a0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 uc.es.length))) ⊢ |==> ptsToUninit c.a0 80 := by
      have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 64#64) 64 8 72
        (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (bupd_reclaim_w8 (c.a0 + 64#64) (BitVec.ofNat 64 uc.auth.macKey.length)) rfl rfl (by decide)
      have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 72#64) 72 8 80
        h1 (bupd_reclaim_w8 (c.a0 + 72#64) (BitVec.ofNat 64 uc.es.length)) rfl rfl (by decide)
      exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans h2
    have hg128_16_lem : (ptsTo (c.a0 + 128#64) .full (leBytes64 (BitVec.ofNat 64 uc.hdr.length)) ∗
        ptsToUninit (c.a0 + 136#64) 8) ⊢ |==> ptsToUninit (c.a0 + 128#64) 16 :=
      StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 128#64) (c.a0 + 136#64) 8 8 16
        (bupd_reclaim_w8 (c.a0 + 128#64) (BitVec.ofNat 64 uc.hdr.length)) (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
    have hg224_2088_lem : (ptsTo (c.a0 + 224#64) .full (leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8)))) ∗
        ptsToUninit (c.a0 + 228#64) 12 ∗ ptsTo (c.a0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
        ptsTo (c.a0 + 248#64) .full b248 ∗ ptsToUninit (c.a0 + 264#64) 1632 ∗
        ptsTo (c.a0 + 1896#64) .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (c.a0 + 1904#64) .full [polyErrTagByte derr] ∗
        ptsToUninit (c.a0 + 1905#64) 391 ∗ ptsToUninit (c.a0 + 2296#64) 16) ⊢ |==> ptsToUninit (c.a0 + 224#64) 2088 := by
      have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 224#64) (c.a0 + 228#64) 4 12 16
        (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len (c.a0 + 224#64)
          (leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8)))) 4 (leBytes32_length _))
        (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
      have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 224#64) (c.a0 + 240#64) 16 8 24
        h1 (bupd_reclaim_w8 (c.a0 + 240#64) (BitVec.ofNat 64 uc.auth.rootKey.length)) (by bv_omega) rfl (by decide)
      have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 224#64) (c.a0 + 248#64) 24 16 40
        h2 (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ b248 16 hb248_len) (by bv_omega) rfl (by decide)
      have h4 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 224#64) (c.a0 + 264#64) 40 1632 1672
        h3 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
      have h5 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 224#64) (c.a0 + 1896#64) 1672 8 1680
        h4 (bupd_reclaim_w8 (c.a0 + 1896#64) vecNoneNicheWord) (by bv_omega) rfl (by decide)
      have h6 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 224#64) (c.a0 + 1904#64) 1680 1 1681
        h5 (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ [polyErrTagByte derr] 1 rfl) (by bv_omega) rfl (by decide)
      have h7 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 224#64) (c.a0 + 1905#64) 1681 391 2072
        h6 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
      have h8 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 224#64) (c.a0 + 2296#64) 2072 16 2088
        h7 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
      exact (Entails.of_eq (by sep_perm)).trans h8
    ipm have hg0_80B consuming [hg0, h64, h72] by hg0_80_lem
    ipm have hg88B consuming [hg88] by (AtomSep.bupd_intro _)
    ipm have hg112B consuming [hg112] by (AtomSep.bupd_intro _)
    ipm have hg128_16B consuming [h128, hg136] by hg128_16_lem
    ipm have hg152B consuming [hg152] by (AtomSep.bupd_intro _)
    ipm have hg176B consuming [hg176] by (AtomSep.bupd_intro _)
    ipm have hg224_2088B consuming [h224, hg228, h240, h248, hg264_1632, htag, htb, hrem391, hg2296] by hg224_2088_lem
    ipm have ha1B consuming [ha1] by (AtomSep.bupd_intro _)
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
        CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_pb, hrek_pb, hpts576, hct1_ok,
        decoderFromPbStateDecode, spqrPolyApi, hdecRes, StatesResult.ofPanic,
        Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    ipm goal apply by (arm9_err_362 c uc up _ pa2 sa2 ⟨herr, Nat.le_trans hpa_rem hbud2.1, Nat.le_trans hsa_rem hbud2.2⟩)
    dsimp only [baseB, W0, U0]; ipm frame!
  | ok dec =>
    ipm have ⟨pure cap0, pure mid376, pure wDone, pure hpDec, h1896, hmidP, h2280, h2288, hcore⟩
      consuming [hdecOut] by (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec)
    rcases hpDec with ⟨hcap0_63, hmid_len, hwDone⟩
    dsimp only [ptsToU64]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
    v5_auto_steps
    v5_br_false (add_ofNat_bv64_ne_zero hcap0_63 1#64 (Or.inl rfl))
    have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .ok (.ct1Acknowledged { uc := uc, receiving_ek := dec }) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
        CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_pb, hrek_pb, hpts576, hct1_ok,
        decoderFromPbStateDecode, spqrPolyApi, hdecRes, StatesResult.ofPanic,
        Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    ipm goal apply by (arm9_ok_114 c uc up dec cap0 mid376 wDone b248 pa2 sa2 hres hmid_len hwDone hb248_len
      hb248_r7 hb248_t8 (Nat.le_trans hpa_rem hbud2.1) (Nat.le_trans hsa_rem hbud2.2))
    dsimp only [baseB, W0, U0, P0]; ipm frame!

set_option maxRecDepth 4096 in
private theorem arm9_b111_ct1 (v : V1State.Chunked.Ct1Acknowledged)
    (u : V1State.Unchunked.Ct1Sent) (capHdr : Nat) (mid120 : List (BitVec 8))
    (w22 : BitVec 64) (src32 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.ct1Acknowledged v))
    (huc_pb : v.uc = some u)
    (hmid120 : mid120.length = 120) (h32 : src32.length = 32)
    (hpts576 : match v.receivingEk with | none => True | some rek => rek.ptsNeeded = 0x240#32) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      (|==> ptsToUninit c.pbPtr 8) ∗
      ptsTo (c.pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
      ptsTo (c.pbPtr + 16#64) .full mid120 ∗ Ct1SentPBHeap m.Block u capHdr mid120 ∗
      ptsTo (c.pbPtr + 0x88#64) .full (leBytes64 w22 ++ src32) ∗
      (|==> ptsToUninit (c.pbPtr + 0xb0#64) 48) ∗ OptDecHeap m.Block v.receivingEk w22 src32 ∗
      m.Heap c.physAvail c.slotsAvail ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 111 [.int .w64 (BitVec.ofNat 64 capHdr),
        .int .w64 (BitVec.zeroExtend 64 ((readSlice mid120 0 1).headD 0#8)),
        .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (word64OfBytesLE (readSlice src32 24 8) 0),
        .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr, .int .w64 w22,
        .int .w64 (c.allocaBase 0 + 1280#64),
        .int .w64 (word64OfBytesLE (readSlice src32 8 8) 0),
        .int .w64 (word64OfBytesLE (readSlice src32 0 8) 0)] := by
  have hmax_u : OptAuthMaxOk u.auth := by simpa [V1StateAuthMaxOk, hpb, huc_pb] using c.hmax
  have hph_eq : statesFromPbPhysNeed c.deps c.pb = ct1SentFromPbPhysNeed c.deps u + optDecPhys c.deps v.receivingEk := by
    simp only [statesFromPbPhysNeed, hpb, huc_pb, optCallAuthPhys, ct1SentFromPbPhysNeed]; cases u.auth <;> rfl
  have hsl_eq : statesFromPbSlotsNeed c.deps c.pb = ct1SentFromPbSlotsNeed c.deps u + optDecSlots c.deps v.receivingEk := by
    simp only [statesFromPbSlotsNeed, hpb, huc_pb, optCallAuthSlots, ct1SentFromPbSlotsNeed]; cases u.auth <;> rfl
  have hphys := c.hphys
  have hslots := c.hslots
  ipm enter as [pers hctx, [h8, [hsretU, [hpb0, [huc0, [hmid120P, [hucPBH, [hpbDec, [hpbHi, [hdecH, [hheap, [ha0, ha1]]]]]]]]]]]]
  v5_split_u ha0, c.a0, [104, 8, 1288, 8, 24, 96, 368, 128, 288] =>
    [ha0_0, [h104u, [ha0_112, [h1400, [h1408u, [h1432_all, [ha0_1528, [h1896u, ha0_2024]]]]]]]]
  v5_split_uo h1432_all, c.a0, 1432, [16, 16, 16, 16, 16, 16] =>
    [h1432, [h1448, [h1464, [h1480, [h1496, h1512]]]]]
  v5_enter
  ipm update ⟨pure d24, pure hd24, h1408⟩ from hyp h1408u
  v5_auto_steps
  have hb0_eq : (readSlice mid120 0 1).headD 0#8 =
      BitVec.truncate 8 (word64OfBytesLE (readSlice (mid120.take 24) 0 1) 0) := by
    cases mid120 with
    | nil => simp at hmid120
    | cons b bs =>
      rw [show (readSlice (b :: bs) 0 1).headD 0#8 = b from rfl,
        show readSlice ((b :: bs).take 24) 0 1 = [b] from rfl, trunc8_word64_1byte b]
  have h1408_eq : writeSlice (writeSlice (writeSlice d24 0
      [(readSlice mid120 0 1).headD 0#8]) 1
      (leBytes128 (word128OfBytesLE (readSlice mid120 1 16) 0))) 16
      (leBytes64 (word64OfBytesLE (readSlice mid120 16 8) 0)) = readSlice mid120 0 24 := by
    have hr1 : readSlice mid120 1 16 = readSlice (mid120.take 24) 1 16 := by unfold readSlice; rw [List.drop_take, List.take_take]; rfl
    have hr16 : readSlice mid120 16 8 = readSlice (mid120.take 24) 16 8 := by unfold readSlice; rw [List.drop_take, List.take_take]; rfl
    rw [hb0_eq, hr1, hr16, copy24_b1_q16_u8 d24 (mid120.take 24) hd24 (by simp [List.length_take, hmid120]), List.take_take]; rfl
  rw [h1408_eq, leBytes128_word128_readSlice16 mid120 24 (by omega), leBytes128_word128_readSlice16 mid120 40 (by omega),
    leBytes128_word128_readSlice16 mid120 56 (by omega), leBytes128_word128_readSlice16 mid120 72 (by omega),
    leBytes128_word128_readSlice16 mid120 88 (by omega), leBytes128_word128_readSlice16 mid120 104 (by omega)]
  have hm_mid120 : (ptsTo (c.a0 + 1408#64) .full (readSlice mid120 0 24) ∗
      ptsTo (c.a0 + 1432#64) .full (readSlice mid120 24 16) ∗
      ptsTo (c.a0 + 1448#64) .full (readSlice mid120 40 16) ∗
      ptsTo (c.a0 + 1464#64) .full (readSlice mid120 56 16) ∗
      ptsTo (c.a0 + 1480#64) .full (readSlice mid120 72 16) ∗
      ptsTo (c.a0 + 1496#64) .full (readSlice mid120 88 16) ∗
      ptsTo (c.a0 + 1512#64) .full (readSlice mid120 104 16)) ⊢ ptsTo (c.a0 + 1408#64) .full mid120 := by
    apply Entails.of_eq
    have mstep (o1 o2 a1 n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : a1 + n1 + n2 ≤ 120 := by decide) :
        (ptsTo (c.a0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 n1) ∗
          ptsTo (c.a0 + BitVec.ofNat 64 o2) .full (readSlice mid120 (a1 + n1) n2)) =
          ptsTo (c.a0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 (n1 + n2)) := by
      rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
        readSlice_adj_append mid120 a1 n1 n2 (by omega)]
    rw [mstep 1496 1512 88 16 16, mstep 1480 1496 72 16 32, mstep 1464 1480 56 16 48,
      mstep 1448 1464 40 16 64, mstep 1432 1448 24 16 80, mstep 1408 1432 0 24 96,
      show readSlice mid120 0 120 = mid120 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid120)]]
  ipm have h1408_all consuming [h1408, h1432, h1448, h1464, h1480, h1496, h1512] by hm_mid120
  have hr := repack_unchunkedCt1SentPB m.Block (c.a0 + 1400#64) u capHdr mid120 (add_ofNat_bound c.hab (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hr
  ipm have huc1400 consuming [h1400, h1408_all, hucPBH] by hr
  ipm goal apply by (wpOps_call_ipm (sym := 11) (cc := 6)
    (spec := ct1SentFromPbV5Spec (F := F) m (c.a0 + 1896#64) (c.a0 + 1400#64) u c.physAvail c.slotsAvail
      (ct1SentFromPbPhysNeed c.deps u) (ct1SentFromPbSlotsNeed c.deps u))
    ⟨c.a0 + 1896#64, c.a0 + 1400#64, u, c.physAvail, c.slotsAvail, Or.inl hmax_u, rfl⟩)
  ipm goal split left [h1896u, huc1400, hheap]
  · dsimp only [ct1SentFromPbV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ProofLib.V4.Val.as64]
    ipm goal split left []
    · ipm goal pure
      exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
        add_ofNat_bound c.hab (by decide), add_ofNat_bound c.hab (by decide), by omega, by omega⟩
    · ipm frame!
  ipm intro pure _rets, _hPost
  dsimp only [ct1SentFromPbV5Spec]
  ipm have [pure _hrets, ⟨pure pa1, pure sa1, pure hbud1, hct1Out, h1400u, hheap⟩] from hyp _hPost
  subst _hrets
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  cases hct1_res : Ct1Sent.from_pb (spqrAuthApi F) u with
    | error e =>
      cases e with
      | panic _ => dsimp only [Ct1SentResultOwn]; ipm have pure hfalse from hyp hct1Out; exact False.elim hfalse
      | err cerr =>
        dsimp only [Ct1SentResultOwn]
        ipm have ⟨pure tail96, pure ht96, htag, herrOwn, htailP⟩ from hyp hct1Out
        have ht96L : tail96.length = 96 := ht96.2
        ipm have ⟨pure w0e, pure w1e, pure w2e, he0, he1, he2, hwit⟩ consuming [herrOwn] by
          (unpack_spqrErr_3u64_v2 (c.a0 + 1896#64 + 8#64) cerr)
        dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
        v5_auto_steps; v5_br_t; v5_step_jmp
        have hpbLo_lem : ((|==> ptsToUninit c.pbPtr 8) ∗ ptsTo (c.pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
            ptsTo (c.pbPtr + 16#64) .full mid120 ∗ ptsTo (c.pbPtr + 0x88#64) .full (leBytes64 w22 ++ src32) ∗
            (|==> ptsToUninit (c.pbPtr + 0xb0#64) 48)) ⊢ |==> ptsToUninit c.pbPtr 224 := by
          have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 8#64) 8 8 16
            Entails.rfl (bupd_reclaim_w8 (c.pbPtr + 8#64) (BitVec.ofNat 64 capHdr)) rfl rfl (by decide)
          have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 16#64) 16 120 136
            h1 (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ mid120 120 hmid120) rfl rfl (by decide)
          have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 136#64) 136 40 176
            h2 (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ (leBytes64 w22 ++ src32) 40 (by simp [h32])) rfl rfl (by decide)
          have h4 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 176#64) 176 48 224
            h3 Entails.rfl rfl rfl (by decide)
          exact (Entails.of_eq (by sep_perm)).trans h4
        ipm have hpbB consuming [hpb0, huc0, hmid120P, hpbDec, hpbHi] by hpbLo_lem
        have ha0B_lem : (ptsToUninit c.a0 104 ∗ ptsTo (c.a0 + 104#64) .full (leBytes64 w2e) ∗
            ptsToUninit (c.a0 + 112#64) 1288 ∗ ptsToUninit (c.a0 + 1400#64) 128 ∗
            ptsToUninit (c.a0 + 1528#64) 368 ∗ ptsTo (c.a0 + 1896#64) .full (leBytes64 vecNoneNicheWord) ∗
            ptsTo (c.a0 + 1904#64) .full (leBytes64 w0e) ∗ ptsTo (c.a0 + 1912#64) .full (leBytes64 w1e) ∗
            ptsTo (c.a0 + 1920#64) .full (leBytes64 w2e) ∗ ptsTo (c.a0 + 1928#64) .full tail96 ∗
            ptsToUninit (c.a0 + 2024#64) 288) ⊢ |==> ptsToUninit c.a0 2312 := by
          have hA : (ptsToUninit c.a0 104 ∗ ptsTo (c.a0 + 104#64) .full (leBytes64 w2e) ∗
              ptsToUninit (c.a0 + 112#64) 1288 ∗ ptsToUninit (c.a0 + 1400#64) 128 ∗
              ptsToUninit (c.a0 + 1528#64) 368) ⊢ |==> ptsToUninit c.a0 1896 := by
            have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 104#64) 104 8 112
              (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (bupd_reclaim_w8 (c.a0 + 104#64) w2e) rfl rfl (by decide)
            have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 112#64) 112 1288 1400
              h1 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) rfl rfl (by decide)
            have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 1400#64) 1400 128 1528
              h2 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) rfl rfl (by decide)
            have h4 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 1528#64) 1528 368 1896
              h3 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) rfl rfl (by decide)
            exact (Entails.of_eq (by sep_perm)).trans h4
          have hB : (ptsTo (c.a0 + 1896#64) .full (leBytes64 vecNoneNicheWord) ∗
              ptsTo (c.a0 + 1904#64) .full (leBytes64 w0e) ∗ ptsTo (c.a0 + 1912#64) .full (leBytes64 w1e) ∗
              ptsTo (c.a0 + 1920#64) .full (leBytes64 w2e) ∗ ptsTo (c.a0 + 1928#64) .full tail96 ∗
              ptsToUninit (c.a0 + 2024#64) 288) ⊢ |==> ptsToUninit (c.a0 + 1896#64) 416 := by
            have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1904#64) 8 8 16
              (bupd_reclaim_w8 (c.a0 + 1896#64) vecNoneNicheWord) (bupd_reclaim_w8 (c.a0 + 1904#64) w0e) (by bv_omega) rfl (by decide)
            have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1912#64) 16 8 24
              h1 (bupd_reclaim_w8 (c.a0 + 1912#64) w1e) (by bv_omega) rfl (by decide)
            have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1920#64) 24 8 32
              h2 (bupd_reclaim_w8 (c.a0 + 1920#64) w2e) (by bv_omega) rfl (by decide)
            have h4 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1928#64) 32 96 128
              h3 (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ tail96 96 ht96L) (by bv_omega) rfl (by decide)
            have h5 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 2024#64) 128 288 416
              h4 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
            exact (Entails.of_eq (by sep_perm)).trans h5
          exact (Entails.of_eq (by sep_perm)).trans
            (StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.a0 (c.a0 + 1896#64) 1896 416 2312 hA hB rfl rfl (by decide))
        ipm have ha0B consuming [ha0_0, h104u, ha0_112, h1400u, ha0_1528, htag, he0, he1, he2, htailP, ha0_2024] by ha0B_lem
        ipm have ha1B consuming [ha1] by (AtomSep.bupd_intro _)
        have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err cerr) := by
          cases hrek : v.receivingEk with
          | none =>
            simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
              huc_pb, hrek, hct1_res, Bind.bind, Except.bind, Functor.map, Except.map]
          | some rek =>
            simp only [hrek] at hpts576
            simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
              CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_pb, hrek, hpts576, hct1_res,
              Bind.bind, Except.bind, Functor.map, Except.map]
        ipm goal apply by (arm9_err_226 c v w22 w1e w2e w0e src32 cerr pa1 sa1 ⟨herr, by omega, by omega⟩)
        dsimp only [baseB]; ipm frame!
    | ok uc =>
      dsimp only [Ct1SentResultOwn]
      ipm have ⟨pure up, h1896, h1904, h1912, h1920, h1928, h1936, h1944, h1952, h1960, h1968, h1976, h1984, h1992, h2000, h2008, h2016, hucH⟩
        consuming [hct1Out] by (unpack_ct1SentUcOwn_v2 m (c.a0 + 1896#64) uc)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      v5_auto_steps
      v5_br_false (add_ofNat_bv64_ne_zero up.rk63 1#64 (Or.inl rfl))
      v5_split_uo ha0_112, c.a0, 112, [136, 16, 1136] => [ha0_112a, [h248u, ha0_264a]]
      v5_enter
      ipm update ⟨pure u248, pure hu248, h248⟩ from hyp h248u
      set ctEp16 := leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch
      have hctEp_len : ctEp16.length = 16 := by simp [ctEp16]
      ipm have hctEp consuming [h2008, h2016] by
        (Entails.of_eq (show (ptsTo (c.a0 + 2008#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗
            ptsTo (c.a0 + 2016#64) .full (leBytes64 uc.epoch)) = ptsTo (c.a0 + 2008#64) .full ctEp16 by
          symm; rw [ptsTo_append (by simp), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]))
      v5_auto_steps
      have hpbLo_lem : ((|==> ptsToUninit c.pbPtr 8) ∗ ptsTo (c.pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
          ptsTo (c.pbPtr + 16#64) .full mid120) ⊢ |==> ptsToUninit c.pbPtr 0x88 := by
        have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 8#64) 8 8 16
          Entails.rfl (bupd_reclaim_w8 (c.pbPtr + 8#64) (BitVec.ofNat 64 capHdr)) rfl rfl (by decide)
        have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 16#64) 16 120 136
          h1 (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ mid120 120 hmid120) rfl rfl (by decide)
        exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans h2
      ipm have hpbLoB consuming [hpb0, huc0, hmid120P] by hpbLo_lem
      have ha0_264_lem : (ptsToUninit (c.a0 + 264#64) 1136 ∗ ptsToUninit (c.a0 + 1400#64) 128 ∗
          ptsToUninit (c.a0 + 1528#64) 368 ∗ ptsTo (c.a0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
          ptsTo (c.a0 + 1904#64) .full (leBytes64 up.bufRk) ∗
          ptsTo (c.a0 + 1912#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
          ptsTo (c.a0 + 1920#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
          ptsTo (c.a0 + 1928#64) .full (leBytes64 up.bufMk) ∗
          ptsTo (c.a0 + 1936#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
          ptsTo (c.a0 + 1944#64) .full (leBytes64 (BitVec.ofNat 64 up.capHdr)) ∗
          ptsTo (c.a0 + 1952#64) .full (leBytes64 up.bufHdr) ∗
          ptsTo (c.a0 + 1960#64) .full (leBytes64 (BitVec.ofNat 64 uc.hdr.length)) ∗
          ptsTo (c.a0 + 1968#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
          ptsTo (c.a0 + 1976#64) .full (leBytes64 up.bufEs) ∗
          ptsTo (c.a0 + 1984#64) .full (leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
          ptsTo (c.a0 + 1992#64) .full (leBytes64 (BitVec.ofNat 64 up.capCt1)) ∗
          ptsTo (c.a0 + 2000#64) .full (leBytes64 up.bufCt1) ∗
          ptsTo (c.a0 + 2008#64) .full ctEp16 ∗ ptsToUninit (c.a0 + 2024#64) 288) ⊢
          |==> ptsToUninit (c.a0 + 264#64) 2048 := by
        have hA : (ptsToUninit (c.a0 + 264#64) 1136 ∗ ptsToUninit (c.a0 + 1400#64) 128 ∗
            ptsToUninit (c.a0 + 1528#64) 368) ⊢ |==> ptsToUninit (c.a0 + 264#64) 1632 := by
          have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 264#64) (c.a0 + 1400#64) 1136 128 1264
            (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
          have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 264#64) (c.a0 + 1528#64) 1264 368 1632
            h1 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
          exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans h2
        have hB1 : (ptsTo (c.a0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
            ptsTo (c.a0 + 1904#64) .full (leBytes64 up.bufRk) ∗
            ptsTo (c.a0 + 1912#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
            ptsTo (c.a0 + 1920#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
            ptsTo (c.a0 + 1928#64) .full (leBytes64 up.bufMk) ∗
            ptsTo (c.a0 + 1936#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
            ptsTo (c.a0 + 1944#64) .full (leBytes64 (BitVec.ofNat 64 up.capHdr)) ∗
            ptsTo (c.a0 + 1952#64) .full (leBytes64 up.bufHdr)) ⊢ |==> ptsToUninit (c.a0 + 1896#64) 64 := by
          have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1904#64) 8 8 16
            (bupd_reclaim_w8 (c.a0 + 1896#64) (BitVec.ofNat 64 up.capRk)) (bupd_reclaim_w8 (c.a0 + 1904#64) up.bufRk) (by bv_omega) rfl (by decide)
          have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1912#64) 16 8 24
            h1 (bupd_reclaim_w8 (c.a0 + 1912#64) (BitVec.ofNat 64 uc.auth.rootKey.length)) (by bv_omega) rfl (by decide)
          have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1920#64) 24 8 32
            h2 (bupd_reclaim_w8 (c.a0 + 1920#64) (BitVec.ofNat 64 up.capMk)) (by bv_omega) rfl (by decide)
          have h4 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1928#64) 32 8 40
            h3 (bupd_reclaim_w8 (c.a0 + 1928#64) up.bufMk) (by bv_omega) rfl (by decide)
          have h5 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1936#64) 40 8 48
            h4 (bupd_reclaim_w8 (c.a0 + 1936#64) (BitVec.ofNat 64 uc.auth.macKey.length)) (by bv_omega) rfl (by decide)
          have h6 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1944#64) 48 8 56
            h5 (bupd_reclaim_w8 (c.a0 + 1944#64) (BitVec.ofNat 64 up.capHdr)) (by bv_omega) rfl (by decide)
          have h7 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1952#64) 56 8 64
            h6 (bupd_reclaim_w8 (c.a0 + 1952#64) up.bufHdr) (by bv_omega) rfl (by decide)
          exact (Entails.of_eq (by sep_perm)).trans h7
        have hB2 : (ptsTo (c.a0 + 1960#64) .full (leBytes64 (BitVec.ofNat 64 uc.hdr.length)) ∗
            ptsTo (c.a0 + 1968#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
            ptsTo (c.a0 + 1976#64) .full (leBytes64 up.bufEs) ∗
            ptsTo (c.a0 + 1984#64) .full (leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
            ptsTo (c.a0 + 1992#64) .full (leBytes64 (BitVec.ofNat 64 up.capCt1)) ∗
            ptsTo (c.a0 + 2000#64) .full (leBytes64 up.bufCt1) ∗
            ptsTo (c.a0 + 2008#64) .full ctEp16 ∗ ptsToUninit (c.a0 + 2024#64) 288) ⊢
            |==> ptsToUninit (c.a0 + 1960#64) 352 := by
          have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1960#64) (c.a0 + 1968#64) 8 8 16
            (bupd_reclaim_w8 (c.a0 + 1960#64) (BitVec.ofNat 64 uc.hdr.length)) (bupd_reclaim_w8 (c.a0 + 1968#64) (BitVec.ofNat 64 up.capEs)) (by bv_omega) rfl (by decide)
          have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1960#64) (c.a0 + 1976#64) 16 8 24
            h1 (bupd_reclaim_w8 (c.a0 + 1976#64) up.bufEs) (by bv_omega) rfl (by decide)
          have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1960#64) (c.a0 + 1984#64) 24 8 32
            h2 (bupd_reclaim_w8 (c.a0 + 1984#64) (BitVec.ofNat 64 uc.es.length)) (by bv_omega) rfl (by decide)
          have h4 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1960#64) (c.a0 + 1992#64) 32 8 40
            h3 (bupd_reclaim_w8 (c.a0 + 1992#64) (BitVec.ofNat 64 up.capCt1)) (by bv_omega) rfl (by decide)
          have h5 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1960#64) (c.a0 + 2000#64) 40 8 48
            h4 (bupd_reclaim_w8 (c.a0 + 2000#64) up.bufCt1) (by bv_omega) rfl (by decide)
          have h6 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1960#64) (c.a0 + 2008#64) 48 16 64
            h5 (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ ctEp16 16 hctEp_len) (by bv_omega) rfl (by decide)
          have h7 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1960#64) (c.a0 + 2024#64) 64 288 352
            h6 (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) (by bv_omega) rfl (by decide)
          exact (Entails.of_eq (by sep_perm)).trans h7
        have hB := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 1896#64) (c.a0 + 1960#64) 64 352 416 hB1 hB2 (by bv_omega) rfl (by decide)
        exact (Entails.of_eq (by sep_perm)).trans
          (StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 264#64) (c.a0 + 1896#64) 1632 416 2048 hA hB (by bv_omega) rfl (by decide))
      ipm have ha0_264B consuming [ha0_264a, h1400u, ha0_1528, h1896, h1904, h1912, h1920, h1928,
        h1936, h1944, h1952, h1960, h1968, h1976, h1984, h1992, h2000, hctEp, ha0_2024] by ha0_264_lem
      have hct_ep8 : leBytes64 (word64OfBytesLE (readSlice ctEp16 8 8) 0) = leBytes64 uc.epoch := by
        rw [word64_readSlice_append_right (by simp), leBytes64_length, Nat.sub_self,
          show readSlice (leBytes64 uc.epoch) 0 8 = leBytes64 uc.epoch by unfold readSlice; simp,
          AtomSep.Pure.word64OfBytesLE_leBytes64]
      have hct_b0 : (readSlice ctEp16 0 1).headD 0#8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8 := by
        rw [readSlice_append_left (by simp)]; unfold readSlice; rw [List.drop_zero]; unfold leBytes64; rfl
      have hb248_p := ws_b248_15 u248 (BitVec.ofNat 64 uc.ct1.length) uc.epoch hu248
      rw [hct_ep8]
      cases hrek : v.receivingEk with
      | none =>
        simp only [hrek, optDecPhys, optDecSlots, Nat.add_zero] at hph_eq hsl_eq
        dsimp only [OptDecHeap]; ipm have pure hw0 from hyp hdecH; subst hw0
        v5_br_t
        have hpbAll_lem : ((|==> ptsToUninit c.pbPtr 0x88) ∗ ptsTo (c.pbPtr + 0x88#64) .full (leBytes64 vecNoneNicheWord ++ src32) ∗
            (|==> ptsToUninit (c.pbPtr + 0xb0#64) 48)) ⊢ |==> ptsToUninit c.pbPtr 224 := by
          have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 136#64) 136 40 176
            Entails.rfl (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ (leBytes64 vecNoneNicheWord ++ src32) 40 (by simp [h32])) rfl rfl (by decide)
          have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 176#64) 176 48 224
            h1 Entails.rfl rfl rfl (by decide)
          exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans h2
        ipm have hpbB consuming [hpbLoB, hpbDec, hpbHi] by hpbAll_lem
        have ha0_112_lem : (ptsToUninit (c.a0 + 112#64) 136 ∗
            ptsTo (c.a0 + 248#64) .full (writeSlice (writeSlice u248 0 (leBytes64 (word64OfBytesLE (readSlice ctEp16 1 8) 0))) 7 (leBytes64 uc.epoch)) ∗
            (|==> ptsToUninit (c.a0 + 264#64) 2048)) ⊢ |==> ptsToUninit (c.a0 + 112#64) 2200 := by
          have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 112#64) (c.a0 + 248#64) 136 16 152
            (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl)
            (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ _ 16 hb248_p.1) (by bv_omega) rfl (by decide)
          have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.a0 + 112#64) (c.a0 + 264#64) 152 2048 2200
            h1 Entails.rfl (by bv_omega) rfl (by decide)
          exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans h2
        ipm have ha0_112B consuming [ha0_112a, h248, ha0_264B] by ha0_112_lem
        ipm have ha0_0B consuming [ha0_0] by (AtomSep.bupd_intro _)
        ipm have ha1B consuming [ha1] by (AtomSep.bupd_intro _)
        have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            huc_pb, hrek, hct1_res, decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
        ipm goal apply by (arm9_err_312 c uc up _ pa1 sa1 ⟨herr, by omega, by omega⟩)
        dsimp only [baseB, W0, U0]; ipm frame!
      | some rek =>
        simp only [hrek, optDecPhys, optDecSlots] at hpts576 hph_eq hsl_eq
        ipm have [pure hpure, hdecH] consuming [hdecH] by (optDec_some_pure m.Block rek w22 src32)
        rcases hpure with ⟨capDec, hcap63, rfl, _⟩
        v5_br_false (add_ofNat_bv64_ne_zero hcap63 1#64 (Or.inl rfl))
        rw [hct_b0]
        ipm goal apply by (arm9_b113_call c v u uc up rek capDec src32 _ pa1 sa1 hpb huc_pb hrek hpts576 hct1_res h32
          hb248_p.1 hb248_p.2.1 hb248_p.2.2 (by omega) (by omega) (by omega) (by omega))
        dsimp only [W0, U0, P0]; ipm frame!

private theorem arm9_b21 (v : V1State.Chunked.Ct1Acknowledged)
    (hpb : c.pb.innerState = some (.ct1Acknowledged v)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      (|==> ptsToUninit c.pbPtr 8) ∗ ChunkedCt1AcknowledgedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      (|==> ptsToUninit (c.pbPtr + 0xb0#64) 48) ∗ m.Heap c.physAvail c.slotsAvail ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 21 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr,
        .int .w64 (c.allocaBase 0 + 1280#64)] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpb0, [hchunk, [hpbHi, [hheap, [ha0, ha1]]]]]]]]
  dsimp only [ChunkedCt1AcknowledgedPBOwn]
  ipm have [pure hch_bnd, [hucPB, hdecPB]] from hyp hchunk
  have hdecU := unpack_optPolyDecPB m.Block (c.pbPtr + 8#64 + 0x80#64) v.receivingEk
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hdecU ⊢
  ipm have ⟨pure w22, pure src32, pure hdec_p, hdec0, hdec32, hdecH⟩ consuming [hdecPB] by hdecU
  have h32 : src32.length = 32 := hdec_p.2
  set pb40 := leBytes64 w22 ++ src32
  have hpb40_len : pb40.length = 40 := by simp [pb40, h32]
  ipm have hpbDec consuming [hdec0, hdec32] by
    (Entails.of_eq (show (ptsTo (c.pbPtr + 136#64) .full (leBytes64 w22) ∗ ptsTo (c.pbPtr + 144#64) .full src32) =
        ptsTo (c.pbPtr + 136#64) .full pb40 by
      symm; rw [ptsTo_append (by simp [h32]), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]))
  have huc_u : OptUnchunkedCt1SentPBOwn m.Block (c.pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ ucW0 : BitVec 64, ∃ₛ mid120 : List (BitVec 8),
        ⌜mid120.length = 120 ∧ match v.uc with
          | none => ucW0 = vecNoneNicheWord
          | some u => ∃ capHdr : Nat, capHdr < 2 ^ 63 ∧ ucW0 = BitVec.ofNat 64 capHdr⌝ ∗
        ptsTo (c.pbPtr + 8#64) .full (leBytes64 ucW0) ∗ ptsTo (c.pbPtr + 16#64) .full mid120 ∗
        (match v.uc with
          | none => emp
          | some u => ∃ₛ capHdr : Nat, ⌜capHdr < 2 ^ 63 ∧ ucW0 = BitVec.ofNat 64 capHdr⌝ ∗ Ct1SentPBHeap m.Block u capHdr mid120) := by
    cases huc_c : v.uc with
    | none =>
      dsimp only [OptUnchunkedCt1SentPBOwn, ptsToU64]
      ipm enter as ⟨pure tail, pure ht, h0, htP⟩
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      ipm goal exists vecNoneNicheWord; ipm goal exists tail
      ipm goal split left []; · ipm goal pure; exact ⟨ht.2, rfl⟩
      ipm frame!
    | some u =>
      dsimp only [OptUnchunkedCt1SentPBOwn]
      have hu := unpack_unchunkedCt1SentPB m.Block (c.pbPtr + 8#64) u
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hu
      ipm enter as h; ipm have ⟨pure capHdr, pure mid120, pure hp, h0, hm, hh⟩ consuming [h] by hu
      ipm goal exists (BitVec.ofNat 64 capHdr); ipm goal exists mid120
      ipm goal split left []; · ipm goal pure; exact ⟨hp.2.2, capHdr, hp.2.1, rfl⟩
      ipm frame [h0, hm]
      ipm goal exists capHdr
      ipm goal split left []; · ipm goal pure; exact ⟨hp.2.1, rfl⟩
      ipm goal exact hh
  ipm have ⟨pure ucW0, pure mid120, pure huc_p, huc0, hmid120P, hucH⟩ consuming [hucPB] by huc_u
  obtain ⟨hmid120_len, huc_r⟩ := huc_p
  v5_auto_ops
  have hr_w22 : word64OfBytesLE (readSlice pb40 0 8) 0 = w22 := word64_readSlice_0_leBytes64 w22 src32
  have hr_off (k n : Nat) (hk : k + n ≤ 32) : readSlice pb40 (8 + k) n = readSlice src32 k n := by
    dsimp only [pb40]; rw [readSlice_append_right (by simp), leBytes64_length, Nat.add_sub_cancel_left]
  rw [hr_w22, hr_off 0 8 (by decide), hr_off 8 8 (by decide), hr_off 24 8 (by decide)]
  have hb110 : (match v.receivingEk with | none => True | some rek => rek.ptsNeeded = 0x240#32) →
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        (|==> ptsToUninit c.pbPtr 8) ∗
        ptsTo (c.pbPtr + 8#64) .full (leBytes64 ucW0) ∗ ptsTo (c.pbPtr + 16#64) .full mid120 ∗
        (match v.uc with
          | none => emp
          | some u => ∃ₛ capHdr : Nat, ⌜capHdr < 2 ^ 63 ∧ ucW0 = BitVec.ofNat 64 capHdr⌝ ∗ Ct1SentPBHeap m.Block u capHdr mid120) ∗
        ptsTo (c.pbPtr + 136#64) .full pb40 ∗ (|==> ptsToUninit (c.pbPtr + 0xb0#64) 48) ∗
        OptDecHeap m.Block v.receivingEk w22 src32 ∗ m.Heap c.physAvail c.slotsAvail ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 110 [.int .w64 ucW0,
        .int .w64 (BitVec.zeroExtend 64 ((readSlice mid120 0 1).headD 0#8)),
        .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (word64OfBytesLE (readSlice src32 24 8) 0),
        .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr, .int .w64 w22,
        .int .w64 (c.allocaBase 0 + 1280#64),
        .int .w64 (word64OfBytesLE (readSlice src32 8 8) 0),
        .int .w64 (word64OfBytesLE (readSlice src32 0 8) 0)] := by
    intro hpts576
    ipm enter as [pers hctx', [h8', [hsretU', [hpb0', [huc0', [hmid120P', [hucH', [hpbDec', [hpbHi', [hdecH', [hheap', [ha0', ha1']]]]]]]]]]]]
    cases huc_c : v.uc with
    | none =>
      simp only [huc_c] at huc_r ⊢; subst huc_r
      v5_auto_ops; v5_br_t; v5_step_jmp
      rename_i _v1 _hv1
      obtain ⟨w1, rfl⟩ := val_eq_int64 _hv1
      obtain ⟨w2, rfl⟩ := val_eq_int64 ‹_v.ty = .int .w64›
      have hpbAll_lem : ((|==> ptsToUninit c.pbPtr 8) ∗ ptsTo (c.pbPtr + 8#64) .full (leBytes64 vecNoneNicheWord) ∗
          ptsTo (c.pbPtr + 16#64) .full mid120 ∗ ptsTo (c.pbPtr + 136#64) .full pb40 ∗
          (|==> ptsToUninit (c.pbPtr + 0xb0#64) 48)) ⊢ |==> ptsToUninit c.pbPtr 224 := by
        have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 8#64) 8 8 16
          Entails.rfl (bupd_reclaim_w8 (c.pbPtr + 8#64) vecNoneNicheWord) rfl rfl (by decide)
        have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 16#64) 16 120 136
          h1 (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ mid120 120 hmid120_len) rfl rfl (by decide)
        have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 136#64) 136 40 176
          h2 (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ pb40 40 hpb40_len) rfl rfl (by decide)
        have h4 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 176#64) 176 48 224
          h3 Entails.rfl rfl rfl (by decide)
        exact (Entails.of_eq (by sep_perm)).trans h4
      ipm have hpbB consuming [hpb0', huc0', hmid120P', hpbDec', hpbHi'] by hpbAll_lem
      ipm have ha0B consuming [ha0'] by (AtomSep.bupd_intro _)
      ipm have ha1B consuming [ha1'] by (AtomSep.bupd_intro _)
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        cases hrek : v.receivingEk with
        | none =>
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            huc_c, hrek, Bind.bind, Except.bind, Functor.map, Except.map]
        | some rek =>
          simp only [hrek] at hpts576
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_c, hrek, hpts576,
            Bind.bind, Except.bind, Functor.map, Except.map]
      ipm goal apply by (arm9_err_226 c v w22 w1 w2 0#64 src32 .stateDecode c.physAvail c.slotsAvail
        ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩)
      dsimp only [baseB]; ipm frame [hctx', h8', hsretU', hpbB, hheap', hdecH', ha0B, ha1B]
      ipm goal apply by (spqrErrWitness_stateDecode _ _); ipm goal pure
    | some u =>
      simp only [huc_c] at huc_r ⊢
      rcases huc_r with ⟨capHdr, hcapHdr63, rfl⟩
      ipm have ⟨pure capHdr', pure heqC, hucPBH⟩ from hyp hucH'
      have hceq : capHdr = capHdr' := by
        have h1 := congrArg BitVec.toNat heqC.2; simp only [BitVec.toNat_ofNat] at h1; omega
      subst hceq
      v5_auto_ops
      v5_br_false (add_ofNat_bv64_ne_zero hcapHdr63 1#64 (Or.inl rfl))
      ipm goal apply by (arm9_b111_ct1 c v u capHdr mid120 w22 src32 hpb huc_c hmid120_len h32 hpts576)
      ipm frame!
  cases hrek : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; ipm have pure hw22_none from hyp hdecH; subst hw22_none
    v5_br_t
    ipm goal apply by (hb110 (by simp [hrek]))
    simp only [hrek, OptDecHeap]; ipm frame!
  | some rek =>
    ipm have [pure hpure, hdecH] consuming [hdecH] by (optDec_some_pure m.Block rek w22 src32)
    rcases hpure with ⟨capDec, hcap63, rfl, hpn_eq⟩
    v5_br_false (add_ofNat_bv64_ne_zero hcap63 1#64 (Or.inl rfl))
    v5_auto_ops
    rw [hr_off 16 4 (by decide), hpn_eq]
    by_cases h576 : rek.ptsNeeded = 0x240#32
    · rw [h576]; v5_br_t
      ipm goal apply by (hb110 (by simp [hrek, h576]))
      simp only [hrek]; ipm frame!
    · have hne576 : (rek.ptsNeeded == 0x240#32) = false := by simp [h576]
      v5_br_false hne576
      have h576_nat : rek.ptsNeeded.toNat ≠ 576 := fun h => h576 (BitVec.eq_of_toNat_eq h)
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .msgDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
          CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hrek, h576_nat,
          Bind.bind, Except.bind, Functor.map, Except.map]
      ipm have ⟨pure cap0, pure buf0, pure hdP, hnest⟩ consuming [hdecH] by
        (unpack_optDecHeap_some m rek (BitVec.ofNat 64 capDec) src32)
      rcases hdP with ⟨hc59, hleD, hneD, hcapEq, hd0, hd8, _, _⟩
      have hceq : capDec = cap0 := by
        have h1 := congrArg BitVec.toNat hcapEq; simp only [BitVec.toNat_ofNat] at h1; omega
      subst hceq; rw [hd0, hd8]
      have hpbHi88_lem : (ptsTo (c.pbPtr + 136#64) .full pb40 ∗ (|==> ptsToUninit (c.pbPtr + 0xb0#64) 48)) ⊢
          |==> ptsToUninit (c.pbPtr + 136#64) 88 :=
        StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ (c.pbPtr + 136#64) (c.pbPtr + 176#64) 40 48 88
          (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ pb40 40 hpb40_len)
          Entails.rfl (by bv_omega) rfl (by decide)
      ipm have hpbHi88B consuming [hpbDec, hpbHi] by hpbHi88_lem
      v5_auto_ops
      cases huc_c : v.uc with
      | none =>
        simp only [huc_c] at huc_r ⊢; subst huc_r
        v5_br_t; v5_step_jmp
        rename_i _v1 _hv1
        obtain ⟨w1, rfl⟩ := val_eq_int64 _hv1
        obtain ⟨w2, rfl⟩ := val_eq_int64 ‹_v.ty = .int .w64›
        have hpbAll_lem : ((|==> ptsToUninit c.pbPtr 8) ∗ ptsTo (c.pbPtr + 8#64) .full (leBytes64 vecNoneNicheWord) ∗
            ptsTo (c.pbPtr + 16#64) .full mid120 ∗ (|==> ptsToUninit (c.pbPtr + 136#64) 88)) ⊢
            |==> ptsToUninit c.pbPtr 224 := by
          have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 8#64) 8 8 16
            Entails.rfl (bupd_reclaim_w8 (c.pbPtr + 8#64) vecNoneNicheWord) rfl rfl (by decide)
          have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 16#64) 16 120 136
            h1 (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ mid120 120 hmid120_len) rfl rfl (by decide)
          have h3 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 136#64) 136 88 224
            h2 Entails.rfl rfl rfl (by decide)
          exact (Entails.of_eq (by sep_perm)).trans h3
        ipm have hpbB consuming [hpb0, huc0, hmid120P, hpbHi88B] by hpbAll_lem
        ipm have ha0B consuming [ha0] by (AtomSep.bupd_intro _)
        ipm have ha1B consuming [ha1] by (AtomSep.bupd_intro _)
        ipm goal apply by (arm9_drop_pts_227 c 2#64 w1 w2 .msgDecode rek capDec buf0 c.physAvail c.slotsAvail
          ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩ hc59 hleD hneD)
        dsimp only [baseB]; ipm frame [hctx, h8, hsretU, hpbB, hheap, hnest, ha0B, ha1B]
        ipm goal apply by (spqrErrWitness_msgDecode _ _); ipm goal pure
      | some u =>
        simp only [huc_c] at huc_r ⊢
        rcases huc_r with ⟨capHdr, hcapHdr63, rfl⟩
        ipm have ⟨pure capHdr', pure heqC, hucPBH⟩ from hyp hucH
        have hceq : capHdr = capHdr' := by
          have h1 := congrArg BitVec.toNat heqC.2; simp only [BitVec.toNat_ofNat] at h1; omega
        subst hceq
        v5_br_false (add_ofNat_bv64_ne_zero hcapHdr63 1#64 (Or.inl rfl))
        have hrepack_pb : (ptsTo (c.pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
            ptsTo (c.pbPtr + 16#64) .full mid120 ∗ Ct1SentPBHeap m.Block u capHdr mid120) ⊢
            ProtoPBDefs.UnchunkedCt1SentEkReceivedPBOwn m.Block (c.pbPtr + 8#64) .full
              { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 } := by
          rw [← unchunkedCt1SentPB_eq_ct1SentEkRecvPB]
          have hr := repack_unchunkedCt1SentPB m.Block (c.pbPtr + 8#64) u capHdr mid120 (by omega)
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hr
          exact hr
        ipm have hdropPB consuming [huc0, hmid120P, hucPBH] by hrepack_pb
        v5_auto_ops
        rename_i _v1 _hv1
        obtain ⟨w1, rfl⟩ := val_eq_int64 _hv1
        obtain ⟨w2, rfl⟩ := val_eq_int64 ‹_v.ty = .int .w64›
        let uDrop : V1State.Unchunked.Ct1SentEkReceived :=
          { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 }
        ipm goal apply by (wpOps_call_ipm (sym := 6) (cc := 5)
          (spec := dropGlueV5Spec m (c.pbPtr + 8#64) 0x80
            (ProtoPBDefs.UnchunkedCt1SentEkReceivedPBOwn m.Block (c.pbPtr + 8#64) .full uDrop)
            c.physAvail c.slotsAvail)
          ⟨c.pbPtr + 8#64, uDrop, c.physAvail, c.slotsAvail, rfl⟩)
        ipm goal split left [hdropPB, hheap]
        · dsimp only [dropGlueV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
            List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ProofLib.V4.Val.as64]
          ipm goal split left []
          · ipm goal pure; exact ⟨rfl, by omega⟩
          · ipm frame!
        ipm intro pure _rets, _hPost
        dsimp only [dropGlueV5Spec]
        ipm have [pure _hrets, ⟨pure pa1, pure hpa1, hucU, hheap⟩] from hyp _hPost
        subst _hrets
        dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
        v5_auto_steps; v5_jump_fast
        have hpbAll_lem : ((|==> ptsToUninit c.pbPtr 8) ∗ ptsToUninit (c.pbPtr + 8#64) 0x80 ∗
            (|==> ptsToUninit (c.pbPtr + 136#64) 88)) ⊢ |==> ptsToUninit c.pbPtr 224 := by
          have h1 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 8#64) 8 128 136
            Entails.rfl (StatesFromPbV2Defs.v5_bupd_lift _ _ Entails.rfl) rfl rfl (by decide)
          have h2 := StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 136#64) 136 88 224
            h1 Entails.rfl rfl rfl (by decide)
          exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans h2
        ipm have hpbB consuming [hpb0, hucU, hpbHi88B] by hpbAll_lem
        ipm have ha0B consuming [ha0] by (AtomSep.bupd_intro _)
        ipm have ha1B consuming [ha1] by (AtomSep.bupd_intro _)
        ipm goal apply by (arm9_drop_pts_227 c 2#64 w1 w2 .msgDecode rek capDec buf0 pa1 c.slotsAvail
          ⟨herr, by omega, Nat.sub_le _ _⟩ hc59 hleD hneD)
        dsimp only [baseB]; ipm frame [hctx, h8, hsretU, hpbB, hheap, hnest, ha0B, ha1B]
        ipm goal apply by (spqrErrWitness_msgDecode _ _); ipm goal pure

end Arm9Helpers

/-- Exported V5 Arm 9 (`Ct1Acknowledged`, `B21`) `AbiCallOk` contract. -/
public theorem states_from_pb_arm9_ok
    {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (v : V1State.Chunked.Ct1Acknowledged) (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hpb : pb.innerState = some (.ct1Acknowledged v)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) .sysv := by
  have hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl :=
    hctx.trans (by
      dsimp only [SpqrStatesFromPbCodeCtx]
      exact (AtomSep.sepConj_elim_right _ _).trans
        ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_right _ _)))
  refine spqr_v5_run m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx ?_
  intro c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hcpb
  have hpb' : c.pb.innerState = some (.ct1Acknowledged v) := hcpb ▸ hpb
  ipm enter as [pers hc, [h8, [ha0, [ha1, [hsret, [hpbOwn, hheap]]]]]]
  dsimp only [V1StatePBOwn]
  rw [hpb']
  ipm have ⟨pure tail, pure hp, htag, hpay, htail⟩ from hyp hpbOwn
  ipm goal apply by (wp_entry_b0_to_b2 c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4
    (BitVec.ofNat 64 (0x8000000000000000 + 9))
    (ctx ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ChunkedCt1AcknowledgedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0xb0#64) .full tail ∗ m.Heap c.physAvail c.slotsAvail) (by decide) ?_)
  · ipm frame!
  · ipm enter as [h8', [htag', [pers hc', [ha0', [ha1', [hsret', [hpay', [htail', hheap']]]]]]]]
    ipm goal apply by (wp_entry_b2_arm c hro x1 x2 x3 x4 x5 x6 v3 v4 9 (by decide) 21
      [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr,
        .int .w64 (c.allocaBase 0 + 1280#64)]
      (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToU64 c.pbPtr .full (BitVec.ofNat 64 (0x8000000000000000 + 9)) ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ChunkedCt1AcknowledgedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
        ptsTo (c.pbPtr + 0xb0#64) .full tail ∗ m.Heap c.physAvail c.slotsAvail) ⟨rfl, rfl⟩ ?_)
    · ipm frame!
    · ipm enter as [pers hc'', [h8'', [htag'', [ha0'', [ha1'', [hsret'', [hpay'', [htail'', hheap'']]]]]]]]
      have hpb0_lem : ptsToU64 c.pbPtr .full (BitVec.ofNat 64 (0x8000000000000000 + 9)) ⊢ |==> ptsToUninit c.pbPtr 8 :=
        bupd_reclaim_w8 c.pbPtr _
      have hpbTail_lem : ptsTo (c.pbPtr + 0xb0#64) .full tail ⊢ |==> ptsToUninit (c.pbPtr + 0xb0#64) 48 :=
        StatesFromPbV2Defs.v5_ptsTo_to_uninit_len _ tail 48 hp.2
      ipm have hpb0B consuming [htag''] by hpb0_lem
      ipm have hpbTailB consuming [htail''] by hpbTail_lem
      ipm goal apply by (arm9_b21 c v hpb')
      ipm frame!

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group2
