/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBlocks -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBraidAux

/-!
# SPQR v1.6.0 `States::recv` `ct1Acknowledged` Post-Call Braid (`StatesRecvArmSendCtAckBraid`)

Factored `0x0ce0` post-`recv_ek_chunk` shuffle blocks for `.stillReceiving s'` (`0x0ce0..0x0e9c`)
and `.done ct2s` (`0x0ce0..0x0e28 -> 0x2b54..0x2b78 -> 0x2c1c..0x2c54`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBraid

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  CodeAtomLoaded
  ptsTo ptsToU64 ptsToUninit regsOwn
  bupd_intro
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrAuthApi spqrPolyApi)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMaxLogLevelFilterSym vecNoneNicheWord PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedCt2SampledOwn UnchunkedCt1SentOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (StatesRecvResultOwn statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (resultErrNicheWord)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  bupd_uninit_join_off
  extractLsb'_append64_hi extractLsb'_append64_lo
  leBytes64_length leBytes128_append64_simp
  reaches_bupd_focus reaches_split_uninit_focus
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_symAddr_apply
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  EpilogueStageOwn FrameSavedOwn
  epilogueStateBytes_length spF_mod16 states_recv_ok_epilogue
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux (
  epilogue_take_456 epilogue_take_528 logFilter_le2
  ptsTo_eq_wordsOwn_zero readSlice_pair64
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack (
  Ct1AckTy Ct2SampledTy pack_ct1Ack_state_none pack_ct2Sampled_state_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks (reaches_subAtom_focus)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBlocks (
  merge_b210_24 readSlice_pair128
  subCt1AckDone subCt1AckDone_ok subCt1AckLog subCt1AckLog_ok subCt1AckMid subCt1AckMid_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBraidAux (
  BraidIdle SpQuads SpWords SpWordsHid
  bupd_uninit_pair128 bupd_uninit_v128
  prep_braid_scratch reclaim_quads_3a0 reclaim_scratch_1b0_done reclaim_scratch_1b0_still
  repartner_done_scratch spWords_eq_wordsOwn split_57_hid split_66_hid split_b210_local
  stage_dd4_done stage_dd4_still stage_quads_0e08
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  readSlice_pair64 readSlice_pair128

attribute [local irreducible] word64OfBytesLE SpWordsHid BraidIdle

/-! ## 1. `.stillReceiving s'` Post-Call Shuffle (`0x0ce0..0x0dd4` + `0x0dd4..0x0e9c`) -/

set_option maxHeartbeats 400000 in
private theorem ct1Ack_still_0dd4 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr : BitVec 64)
    (s' : Ct1AckTy F) (fullBs : List (BitVec 8)) (Hrec rest postOut : SepProp)
    (w1b8' : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    {q160a q160b q180a q180b : BitVec 128}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx26 : r.x26 = (rb.sp - 0x10a0#64) + 0x818#64)
    (hps : r.pstate = Carbon.addPState (word64OfBytesLE fullBs 0) 1#64)
    (hx2 : r.x2 = word64OfBytesLE fullBs 496)
    (hx8 : r.x8 = word64OfBytesLE fullBs 0)
    (hx9 : r.x9 = word64OfBytesLE fullBs 48)
    (hx10 : r.x10 = word64OfBytesLE fullBs 72)
    (hx11 : r.x11 = word64OfBytesLE fullBs 96)
    (hx12 : r.x12 = word64OfBytesLE fullBs 120)
    (hx13 : r.x13 = word64OfBytesLE fullBs 520)
    (hx14 : r.x14 = word64OfBytesLE fullBs 24)
    (hx15 : r.x15 = word64OfBytesLE fullBs 8)
    (hx20 : r.x20 = word64OfBytesLE fullBs 472)
    (hx28 : r.x28 = word64OfBytesLE fullBs 464)
    (hv22 : r.simd.v22 = word64OfBytesLE fullBs 200 ++ word64OfBytesLE fullBs 192)
    (hv23 : r.simd.v23 = word64OfBytesLE fullBs 216 ++ word64OfBytesLE fullBs 208)
    (hv24 : r.simd.v24 = word64OfBytesLE fullBs 232 ++ word64OfBytesLE fullBs 224)
    (hv25 : r.simd.v25 = word64OfBytesLE fullBs 248 ++ word64OfBytesLE fullBs 240)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hfull : fullBs.length = 528)
    (hw0_n1 : word64OfBytesLE fullBs 0 ≠ vecNoneNicheWord)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢
        UnchunkedCt1SentOwn m.Block dst .full s'.uc ∗
        PolyDecoderOwn m.Block (dst + 0x80#64) .full s'.receiving_ek)
    (hpost : (StatesRecvResultOwn (F := F) m.Block outPtr .full
        (.ok { key := none, state := .ct1Acknowledged s' }) ∗ rest) ⊢ postOut) :
    let spF := rb.sp - 0x10a0#64
    let plSub := shiftAtomPl pl statesRecvAtom.id subCt1AckMid.id 0x0cbc
    Reaches onExit (plSub.atomAddr subCt1AckMid.id + 0x118#64)
      ((CodeAtomLoaded subCt1AckMid plSub ∗ ctx) ∗ regsOwn r ∗
       BraidIdle spF b1d0 b1e0 w200 b210 b390
         (ptsToUninit outPtr 960 ∗ FrameSavedOwn rb stackNeed ∗ Hrec ∗ rest) ∗
       ptsToU64 (spF + 0x1b0#64) .full (word64OfBytesLE fullBs 456) ∗
       ptsToU64 (spF + 0x1b8#64) .full w1b8' ∗
       ptsToU64 (spF + 0x1c0#64) .full (word64OfBytesLE fullBs 448) ∗
       ptsToU64 (spF + 0x1c8#64) .full (word64OfBytesLE fullBs 16) ∗
       ptsTo (spF + 0xb0#64) .full
         (leBytes128 (word64OfBytesLE fullBs 184 ++ word64OfBytesLE fullBs 176)) ∗
       ptsTo (spF + 0xc0#64) .full
         (leBytes128 (word64OfBytesLE fullBs 168 ++ word64OfBytesLE fullBs 160) ++
          leBytes128 (word64OfBytesLE fullBs 152 ++ word64OfBytesLE fullBs 144)) ∗
       ptsTo (spF + 0xe0#64) .full
         (leBytes128 (word64OfBytesLE fullBs 136 ++ word64OfBytesLE fullBs 128) ++
          leBytes128 (word64OfBytesLE fullBs 112 ++ word64OfBytesLE fullBs 104)) ∗
       ptsTo (spF + 0x100#64) .full
         (leBytes128 (word64OfBytesLE fullBs 88 ++ word64OfBytesLE fullBs 80) ++
          leBytes128 (word64OfBytesLE fullBs 64 ++ word64OfBytesLE fullBs 56)) ∗
       ptsTo (spF + 0x160#64) .full (leBytes128 q160a ++ leBytes128 q160b) ∗
       ptsTo (spF + 0x180#64) .full (leBytes128 q180a ++ leBytes128 q180b) ∗
       ptsTo (spF + 0x1a0#64) .full
         (leBytes128 (word64OfBytesLE fullBs 40 ++ word64OfBytesLE fullBs 32)) ∗
       ptsTo (spF + 0xe10#64) .full
         (leBytes128 (word64OfBytesLE fullBs 512 ++ word64OfBytesLE fullBs 504)) ∗
       ptsToUninit (spF + 0xe20#64) 8 ∗
       ptsTo (spF + 0xe30#64) .full
         (leBytes128 (word64OfBytesLE fullBs 488 ++ word64OfBytesLE fullBs 480)) ∗
       ptsToUninit (spF + 0x3a0#64) 0x470 ∗
       ptsToU64 (spF + 0x810#64) .full (word64OfBytesLE fullBs 256) ∗
       SpWords spF 0x818 fullBs 264 23 ∗
       ptsToU64 (spF + 0x8d0#64) .full (word64OfBytesLE fullBs 448) ∗
       ptsToUninit (spF + 0x8d8#64) 0x50)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF plSub
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have ht16 : (b210.take 16).length = 16 := by simp [hb210]
  have ht8 : ((b210.drop 16).take 8).length = 8 := by simp [hb210]
  have ht352 : (b210.drop 24).length = 352 := by simp [hb210]
  have hsub : CodeAtomLoaded subCt1AckMid plSub ∗ ctx ⊢ CodeAtomLoaded subCt1AckMid plSub :=
    Carbon.sepConj_elim_left _ _
  have hr_eq : r =
      { r with
        sp := spF, x19 := outPtr, x26 := spF + 0x818#64,
        pstate := Carbon.addPState (word64OfBytesLE fullBs 0) 1#64,
        x2 := word64OfBytesLE fullBs 496, x8 := word64OfBytesLE fullBs 0,
        x9 := word64OfBytesLE fullBs 48, x10 := word64OfBytesLE fullBs 72,
        x11 := word64OfBytesLE fullBs 96, x12 := word64OfBytesLE fullBs 120,
        x13 := word64OfBytesLE fullBs 520, x14 := word64OfBytesLE fullBs 24,
        x15 := word64OfBytesLE fullBs 8, x20 := word64OfBytesLE fullBs 472,
        x28 := word64OfBytesLE fullBs 464,
        simd := { r.simd with
          v22 := word64OfBytesLE fullBs 200 ++ word64OfBytesLE fullBs 192
          v23 := word64OfBytesLE fullBs 216 ++ word64OfBytesLE fullBs 208
          v24 := word64OfBytesLE fullBs 232 ++ word64OfBytesLE fullBs 224
          v25 := word64OfBytesLE fullBs 248 ++ word64OfBytesLE fullBs 240 } } := by
    cases r; rename_i simdR; cases simdR
    dsimp [spF] at *
    subst hrsp hx19 hx26 hps hx2 hx8 hx9 hx10 hx11 hx12
    subst hx13 hx14 hx15 hx20 hx28 hv22 hv23 hv24 hv25; rfl
  rw [hr_eq]
  dsimp only [SpWords, Nat.reduceAdd]
  sym_steps 13
  refine reaches_bupd_focus (stage_quads_0e08 spF fullBs 0x710 264 (word64OfBytesLE fullBs 256) rfl) ?_
    (hperm := by dsimp only [SpWords, Nat.reduceAdd]; sep_frame; try exact Entails.rfl)
  unfold BraidIdle
  rw [split_b210_local spF hb210]
  dsimp only [SpQuads, Nat.reduceAdd]
  refine Reaches.mono_pre
    (show _ ⊢ (CodeAtomLoaded subCt1AckMid plSub ∗ ctx) ∗ _ by sep_frame; try exact Entails.rfl) ?_
  sym_steps 8
  sym_branch hbr_done
  · exfalso
    have heq_none : word64OfBytesLE fullBs 0 = vecNoneNicheWord := by
      revert hbr_done; generalize word64OfBytesLE fullBs 0 = w; simp; intro hw1
      dsimp only [vecNoneNicheWord]; clear *- hw1; bv_omega
    exact hw0_n1 heq_none
  · sym_steps 29
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
    refine reaches_bupd_focus (reclaim_scratch_1b0_still spF) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_bupd_focus (reclaim_quads_3a0 spF fullBs 264) ?_
      (hperm := by dsimp only [SpQuads, Nat.reduceAdd]; sep_frame; try exact Entails.rfl)
    have hm210 := merge_b210_24 spF (word64OfBytesLE fullBs 504) (word64OfBytesLE fullBs 512)
      (word64OfBytesLE fullBs 520) ht352
    have hb210' :
        ((leBytes64 (word64OfBytesLE fullBs 504) ++ leBytes64 (word64OfBytesLE fullBs 512)) ++
         (leBytes64 (word64OfBytesLE fullBs 520) ++ b210.drop 24)).length = 376 := by
      simp only [List.length_append, leBytes64_length, ht352]
    have hb390' :
        (leBytes64 (word64OfBytesLE fullBs 480) ++ leBytes64 (word64OfBytesLE fullBs 488)).length = 16 := by
      simp only [List.length_append, leBytes64_length]
    refine Reaches.mono_pre
      (show _ ⊢ _ by
        dsimp only [EpilogueStageOwn, ptsToU64]
        sep_rw [Entails.of_eq hm210]
        rw [leBytes128_append64_simp]
        sep_cancel)
      (states_recv_ok_epilogue (rest := Hrec ∗ rest) deps rb _ stackNeed outPtr
        (word64OfBytesLE fullBs 456) (word64OfBytesLE fullBs 72)
        (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
        b1d0 b1e0 w200
        ((leBytes64 (word64OfBytesLE fullBs 504) ++ leBytes64 (word64OfBytesLE fullBs 512)) ++
         (leBytes64 (word64OfBytesLE fullBs 520) ++ b210.drop 24))
        (leBytes64 (word64OfBytesLE fullBs 480) ++ leBytes64 (word64OfBytesLE fullBs 488))
        hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) hout_al hout_bnd
        hb1d0 hb1e0 hb210' hb390' hcode hven2d5c ?_)
    refine Entails.trans ?_ (bupd_intro postOut)
    refine Entails.trans ?_ hpost
    refine pack_ct1Ack_state_none m.Block outPtr _ s' _ fullBs b1d0 Hrec rest
      hout_bnd (epilogueStateBytes_length _ _ _ _ _ _ _ _ _ hb1e0 hb210' hb390') hfull hb1d0 ?_ hrec
    exact epilogue_take_528 _ fullBs 11#64
      (word64OfBytesLE fullBs 456) (word64OfBytesLE fullBs 72)
      (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
      b1e0 w200 (b210.drop 24)
      (leBytes64 (word64OfBytesLE fullBs 480) ++ leBytes64 (word64OfBytesLE fullBs 488))
      hfull
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only; rw [BitVec.or_self]) (by dsimp only; rw [BitVec.or_self])
      (by dsimp only; rw [BitVec.or_self]) (by dsimp only; rw [BitVec.or_self])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only; rw [BitVec.or_self]) rfl (by dsimp only; rw [BitVec.or_self])
      rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 400000 in
theorem ct1Ack_still_0ce0 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr : BitVec 64)
    (s' : Ct1AckTy F) (fullBs tail8 : List (BitVec 8)) (Hrec rest postOut : SepProp)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx20 : r.x20 = (rb.sp - 0x10a0#64) + 0x710#64)
    (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 0x710#64)
    (hx26 : r.x26 = (rb.sp - 0x10a0#64) + 0x818#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hfull : fullBs.length = 528) (htail8 : tail8.length = 8)
    (hw0_n1 : word64OfBytesLE fullBs 0 ≠ vecNoneNicheWord)
    (hw0_n2 : word64OfBytesLE fullBs 0 ≠ resultErrNicheWord)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢
        UnchunkedCt1SentOwn m.Block dst .full s'.uc ∗
        PolyDecoderOwn m.Block (dst + 0x80#64) .full s'.receiving_ek)
    (hpost : (StatesRecvResultOwn (F := F) m.Block outPtr .full
        (.ok { key := none, state := .ct1Acknowledged s' }) ∗ rest) ⊢ postOut) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0ce0#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit spF 0x1b0 ∗ ptsToUninit (spF + 0x3a0#64) 0x370 ∗
       ptsTo (spF + 0x710#64) .full fullBs ∗ ptsTo (spF + 0x920#64) .full tail8 ∗
       ptsToUninit (spF + 0x928#64) 0x6d8 ∗
       FrameSavedOwn rb stackNeed ∗ Hrec ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hr_eq : r =
      { r with
        sp := spF, x19 := outPtr, x20 := spF + 0x710#64,
        x22 := spF + 0x710#64, x26 := spF + 0x818#64 } := by
    cases r; dsimp [spF] at hrsp hx19 hx20 hx22 hx26 ⊢; simp [hrsp, hx19, hx20, hx22, hx26]
  refine prep_braid_scratch spF (by sep_frame; try exact Entails.rfl) ?_
  rw [hr_eq, split_66_hid spF hfull, EpilogueStageOwn]
  refine Reaches.mono_pre
    (show _ ⊢ BraidIdle spF b1d0 b1e0 w200 b210 b390
        (ptsToUninit outPtr 960 ∗ FrameSavedOwn rb stackNeed ∗ Hrec ∗ rest) ∗ _ by
      unfold BraidIdle; sep_frame; try exact Entails.rfl) ?_
  dsimp only [SpWords, Nat.reduceAdd]
  refine reaches_subAtom_focus statesRecvAtom subCt1AckMid 0x0cbc 0x24 hcode rfl subCt1AckMid_ok
    (fun hsub _ _ => ?_)
  sym_steps 6
  sym_branch hbr_err
  · exfalso
    have heq_err : word64OfBytesLE fullBs 0 = resultErrNicheWord := by
      revert hbr_err; generalize word64OfBytesLE fullBs 0 = w; simp; intro hw2
      dsimp only [resultErrNicheWord]; clear *- hw2; bv_omega
    exact hw0_n2 heq_err
  · sym_steps 54
    refine reaches_bupd_focus (stage_dd4_still spF htail8) ?_
      (hperm := by dsimp only [SpWords, Nat.reduceAdd]; sep_frame; try exact Entails.rfl)
    exact Reaches.mono_pre
      (by sep_frame; try sep_cancel)
      (ct1Ack_still_0dd4 deps rb stackNeed outPtr s' fullBs Hrec rest postOut
        _ b1d0 b1e0 w200 b210 b390
        hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) (by rfl)
        hout_al hout_bnd hfull hw0_n1 hb1d0 hb1e0 hb210 hb390 hcode hven2d5c hrec hpost)

/-! ## 2. `.done ct2s` Post-Call Shuffle (`0x0ce0..0x0dd4` + `0x0dd4..0x2c54`) -/

set_option maxHeartbeats 400000 in
private theorem ct1Ack_done_0dd4 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr : BitVec 64)
    (dqLog : Dfrac) (logVal : BitVec 64)
    (ct2s : Ct2SampledTy F) (fullBs : List (BitVec 8)) (Hrec rest postOut : SepProp)
    (w1c0' : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    {qb0 qc0a qc0b qe0a qe0b q100a q100b q1a0 qe10 qe30 : BitVec 128}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx26 : r.x26 = (rb.sp - 0x10a0#64) + 0x818#64)
    (hps : r.pstate = Carbon.addPState vecNoneNicheWord 1#64)
    (hx0 : r.x0 = word64OfBytesLE fullBs 120)
    (hx14 : r.x14 = word64OfBytesLE fullBs 16)
    (hx15 : r.x15 = word64OfBytesLE fullBs 0)
    (hx16 : r.x16 = word64OfBytesLE fullBs 48)
    (hx17 : r.x17 = word64OfBytesLE fullBs 24)
    (hx18 : r.x18 = word64OfBytesLE fullBs 96)
    (hv8 : r.simd.v8 = word64OfBytesLE fullBs 184 ++ word64OfBytesLE fullBs 176)
    (hv9 : r.simd.v9 = word64OfBytesLE fullBs 40 ++ word64OfBytesLE fullBs 32)
    (hv10 : r.simd.v10 = word64OfBytesLE fullBs 64 ++ word64OfBytesLE fullBs 56)
    (hv11 : r.simd.v11 = word64OfBytesLE fullBs 88 ++ word64OfBytesLE fullBs 80)
    (hv12 : r.simd.v12 = word64OfBytesLE fullBs 112 ++ word64OfBytesLE fullBs 104)
    (hv13 : r.simd.v13 = word64OfBytesLE fullBs 136 ++ word64OfBytesLE fullBs 128)
    (hv14 : r.simd.v14 = word64OfBytesLE fullBs 152 ++ word64OfBytesLE fullBs 144)
    (hv15 : r.simd.v15 = word64OfBytesLE fullBs 168 ++ word64OfBytesLE fullBs 160)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hfull : fullBs.length = 456) (hlog : logVal.toNat ≤ 1)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢ ChunkedCt2SampledOwn m.Block dst .full ct2s)
    (hpost : (StatesRecvResultOwn (F := F) m.Block outPtr .full
        (.ok { key := none, state := .ct2Sampled ct2s }) ∗
        ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ rest) ⊢ postOut) :
    let spF := rb.sp - 0x10a0#64
    let plSub := shiftAtomPl pl statesRecvAtom.id subCt1AckMid.id 0x0cbc
    Reaches onExit (plSub.atomAddr subCt1AckMid.id + 0x118#64)
      ((CodeAtomLoaded subCt1AckMid plSub ∗ ctx) ∗ regsOwn r ∗
       BraidIdle spF b1d0 b1e0 w200 b210 b390
         (ptsToUninit outPtr 960 ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
          FrameSavedOwn rb stackNeed ∗ Hrec ∗ rest) ∗
       ptsToU64 (spF + 0x1b0#64) .full (word64OfBytesLE fullBs 448) ∗
       ptsToU64 (spF + 0x1b8#64) .full (word64OfBytesLE fullBs 72) ∗
       ptsToU64 (spF + 0x1c0#64) .full w1c0' ∗
       ptsToU64 (spF + 0x1c8#64) .full (word64OfBytesLE fullBs 8) ∗
       ptsTo (spF + 0xb0#64) .full (leBytes128 qb0) ∗
       ptsTo (spF + 0xc0#64) .full (leBytes128 qc0a ++ leBytes128 qc0b) ∗
       ptsTo (spF + 0xe0#64) .full (leBytes128 qe0a ++ leBytes128 qe0b) ∗
       ptsTo (spF + 0x100#64) .full (leBytes128 q100a ++ leBytes128 q100b) ∗
       ptsTo (spF + 0x160#64) .full
         (leBytes128 (word64OfBytesLE fullBs 248 ++ word64OfBytesLE fullBs 240) ++
          leBytes128 (word64OfBytesLE fullBs 232 ++ word64OfBytesLE fullBs 224)) ∗
       ptsTo (spF + 0x180#64) .full
         (leBytes128 (word64OfBytesLE fullBs 216 ++ word64OfBytesLE fullBs 208) ++
          leBytes128 (word64OfBytesLE fullBs 200 ++ word64OfBytesLE fullBs 192)) ∗
       ptsTo (spF + 0x1a0#64) .full (leBytes128 q1a0) ∗
       ptsTo (spF + 0xe10#64) .full (leBytes128 qe10) ∗
       ptsToUninit (spF + 0xe20#64) 8 ∗
       ptsTo (spF + 0xe30#64) .full (leBytes128 qe30) ∗
       ptsToUninit (spF + 0x3a0#64) 0x470 ∗
       ptsToU64 (spF + 0x810#64) .full (word64OfBytesLE fullBs 248) ∗
       SpWords spF 0x818 fullBs 256 23 ∗
       ptsToU64 (spF + 0x8d0#64) .full (word64OfBytesLE fullBs 440) ∗
       ptsToUninit (spF + 0x8d8#64) 0x50)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF plSub
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hlog_le2 := logFilter_le2 hlog
  have hsub : CodeAtomLoaded subCt1AckMid plSub ∗ ctx ⊢ CodeAtomLoaded subCt1AckMid plSub :=
    Carbon.sepConj_elim_left _ _
  have hr_eq : r =
      { r with
        sp := spF, x19 := outPtr, x26 := spF + 0x818#64,
        pstate := Carbon.addPState vecNoneNicheWord 1#64,
        x0 := word64OfBytesLE fullBs 120, x14 := word64OfBytesLE fullBs 16,
        x15 := word64OfBytesLE fullBs 0, x16 := word64OfBytesLE fullBs 48,
        x17 := word64OfBytesLE fullBs 24, x18 := word64OfBytesLE fullBs 96,
        simd := { r.simd with
          v8 := word64OfBytesLE fullBs 184 ++ word64OfBytesLE fullBs 176
          v9 := word64OfBytesLE fullBs 40 ++ word64OfBytesLE fullBs 32
          v10 := word64OfBytesLE fullBs 64 ++ word64OfBytesLE fullBs 56
          v11 := word64OfBytesLE fullBs 88 ++ word64OfBytesLE fullBs 80
          v12 := word64OfBytesLE fullBs 112 ++ word64OfBytesLE fullBs 104
          v13 := word64OfBytesLE fullBs 136 ++ word64OfBytesLE fullBs 128
          v14 := word64OfBytesLE fullBs 152 ++ word64OfBytesLE fullBs 144
          v15 := word64OfBytesLE fullBs 168 ++ word64OfBytesLE fullBs 160 } } := by
    cases r; rename_i simdR; cases simdR
    dsimp [spF] at *
    subst hrsp hx19 hx26 hps hx0 hx14 hx15 hx16 hx17 hx18
    subst hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15; rfl
  rw [hr_eq]
  dsimp only [SpWords, Nat.reduceAdd]
  sym_steps 13
  refine reaches_bupd_focus (stage_quads_0e08 spF fullBs 0x718 256 (word64OfBytesLE fullBs 248) rfl) ?_
    (hperm := by dsimp only [SpWords, Nat.reduceAdd]; sep_frame; try exact Entails.rfl)
  unfold BraidIdle
  dsimp only [SpQuads, Nat.reduceAdd]
  refine Reaches.mono_pre
    (show _ ⊢ (CodeAtomLoaded subCt1AckMid plSub ∗ ctx) ∗ _ by sep_frame; try exact Entails.rfl) ?_
  sym_steps 9
  rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
  have hu_a0 := bupd_uninit_join_off (o1 := 0xa0) (o2 := 0xb0) (n1 := 16) (n2 := 16) (n := 32) spF
    (bupd_intro (ptsToUninit (spF + 0xa0#64) 16))
    (bupd_uninit_v128 (v := qb0) (spF + 0xb0#64))
  refine reaches_bupd_focus hu_a0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (bupd_uninit_pair128 (a := q100a) (b := q100b) (spF + 0x100#64)) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (spF + 0x100#64) 16 16 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  have h110 : (spF + 0x100#64) + 16#64 = spF + 0x110#64 := by simp [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h110, ← shiftAtomPl_symAddr_apply pl statesRecvAtom.id subCt1AckLog.id 0x2b54 extMaxLogLevelFilterSym]
  refine reaches_subAtom_focus statesRecvAtom subCt1AckLog 0x2b54 0 hcode rfl subCt1AckLog_ok
    (fun hsub2 _ _ => ?_)
  sym_steps 10
  rw [shiftAtomPl_symAddr_apply pl statesRecvAtom.id subCt1AckLog.id 0x2b54 extMaxLogLevelFilterSym]
  rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
  have hrep := repartner_done_scratch spF
    (word64OfBytesLE fullBs 424 ++ word64OfBytesLE fullBs 416)
    (word64OfBytesLE fullBs 392 ++ word64OfBytesLE fullBs 384)
    (word64OfBytesLE fullBs 360 ++ word64OfBytesLE fullBs 352)
    (word64OfBytesLE fullBs 376 ++ word64OfBytesLE fullBs 368)
    (word64OfBytesLE fullBs 408 ++ word64OfBytesLE fullBs 400)
    (word64OfBytesLE fullBs 328 ++ word64OfBytesLE fullBs 320)
    (word64OfBytesLE fullBs 344 ++ word64OfBytesLE fullBs 336)
  refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [Entails.of_eq hrep]; exact Entails.rfl) ?_
  refine reaches_subAtom_focus statesRecvAtom subCt1AckDone 0x2c1c 0 hcode rfl subCt1AckDone_ok
    (fun hsub3 _ _ => ?_)
  sym_steps 15
  rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_bupd_focus (reclaim_scratch_1b0_done spF) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (reclaim_quads_3a0 spF fullBs 256) ?_
    (hperm := by dsimp only [SpQuads, Nat.reduceAdd]; sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre (show _ ⊢ _ by dsimp only [EpilogueStageOwn]; sep_cancel)
    (states_recv_ok_epilogue
      (rest := Hrec ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ rest)
      deps rb _ stackNeed outPtr
      (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 72)
      (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
      b1d0 b1e0 w200 b210 b390
      hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) hout_al hout_bnd
      hb1d0 hb1e0 hb210 hb390 hcode hven2d5c ?_)
  refine Entails.trans ?_ (bupd_intro postOut)
  refine Entails.trans ?_ hpost
  refine pack_ct2Sampled_state_none m.Block outPtr _ ct2s _ fullBs b1d0 Hrec
    (ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ rest)
    hout_bnd (epilogueStateBytes_length _ _ _ _ _ _ _ _ _ hb1e0 hb210 hb390) hfull hb1d0 ?_ hrec
  exact epilogue_take_456 _ fullBs 12#64
    (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 72)
    (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
    b1e0 w200 b210 b390 hfull
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 400000 in
theorem ct1Ack_done_0ce0 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr : BitVec 64)
    (dqLog : Dfrac) (logVal : BitVec 64)
    (ct2s : Ct2SampledTy F) (fullBs tail72 : List (BitVec 8)) (Hrec rest postOut : SepProp)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx20 : r.x20 = (rb.sp - 0x10a0#64) + 0x710#64)
    (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 0x710#64)
    (hx26 : r.x26 = (rb.sp - 0x10a0#64) + 0x818#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hfull : fullBs.length = 456) (htail72 : tail72.length = 72) (hlog : logVal.toNat ≤ 1)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢ ChunkedCt2SampledOwn m.Block dst .full ct2s)
    (hpost : (StatesRecvResultOwn (F := F) m.Block outPtr .full
        (.ok { key := none, state := .ct2Sampled ct2s }) ∗
        ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ rest) ⊢ postOut) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0ce0#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit spF 0x1b0 ∗ ptsToUninit (spF + 0x3a0#64) 0x370 ∗
       ptsToU64 (spF + 0x710#64) .full vecNoneNicheWord ∗
       ptsTo (spF + 0x718#64) .full fullBs ∗
       ptsTo (spF + 0x8e0#64) .full tail72 ∗
       ptsToUninit (spF + 0x928#64) 0x6d8 ∗
       ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
       FrameSavedOwn rb stackNeed ∗ Hrec ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hr_eq : r =
      { r with
        sp := spF, x19 := outPtr, x20 := spF + 0x710#64,
        x22 := spF + 0x710#64, x26 := spF + 0x818#64 } := by
    cases r; dsimp [spF] at hrsp hx19 hx20 hx22 hx26 ⊢; simp [hrsp, hx19, hx20, hx22, hx26]
  have h9_sp : ptsTo (spF + 0x8e0#64) .full tail72 = SpWords spF 0x8e0 tail72 0 9 := by
    rw [ptsTo_eq_wordsOwn_zero (spF + 0x8e0#64) 9 (by decide) htail72,
        ← spWords_eq_wordsOwn spF 0x8e0 tail72 0 9]
  refine prep_braid_scratch spF (by sep_frame; try exact Entails.rfl) ?_
  rw [hr_eq, split_57_hid spF hfull, h9_sp, EpilogueStageOwn]
  refine Reaches.mono_pre
    (show _ ⊢ BraidIdle spF b1d0 b1e0 w200 b210 b390
        (ptsToUninit outPtr 960 ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
         FrameSavedOwn rb stackNeed ∗ Hrec ∗ rest) ∗ _ by
      unfold BraidIdle; sep_frame; try exact Entails.rfl) ?_
  dsimp only [SpWords, Nat.reduceAdd]
  refine reaches_subAtom_focus statesRecvAtom subCt1AckMid 0x0cbc 0x24 hcode rfl subCt1AckMid_ok
    (fun hsub _ _ => ?_)
  sym_steps 61
  refine reaches_bupd_focus (stage_dd4_done spF fullBs tail72) ?_
    (hperm := by dsimp only [SpWords, Nat.reduceAdd]; sep_frame; try exact Entails.rfl)
  exact Reaches.mono_pre
    (by sep_frame; try sep_cancel)
    (ct1Ack_done_0dd4 deps rb stackNeed outPtr dqLog logVal ct2s fullBs Hrec rest postOut
      _ b1d0 b1e0 w200 b210 b390
      hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      hout_al hout_bnd hfull hlog hb1d0 hb1e0 hb210 hb390 hcode hven2d5c hrec hpost)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBraid
