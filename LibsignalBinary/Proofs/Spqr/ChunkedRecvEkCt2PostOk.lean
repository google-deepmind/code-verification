/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Stack -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` `.ok` Output Epilogue (`ChunkedRecvEkCt2PostOk`)

Steps the `.ok` output-envelope construction tail (`0x6c4..0x81c -> 0x5c8/0x5d8 -> 0x5e0`) of
`EkSentCt1Received::recv_ct2_chunk` in [LibsignalBinary](../../../README.md),
split at `0x738` into
`ek_ct2_ok_from_738_reaches` and `ek_ct2_ok_from_6c4_reaches` so every declaration stays well
under `400,000` heartbeats and `< 5 GiB` RSS.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj
  sepExists_intro
  pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch SortedSetPt Authenticator MlKem spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn SortedSetSliceOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedNoHeaderReceivedOwn dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement DecoderRecvWf ekSentCt1RecvRecvCt2ChunkAtom cap_ne_niche_words
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (EkSentCt1RecvCt2ResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  emptyPolyDecoder emptyPolyDecoder_wf movw_1 movw_2 movw_32 movw_48 movw_128
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (
  reaches_materialize_pull u64_pair_eq_ptsTo16 SpSimdEq spSimdEq_trans
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Stack (
  authHdr6 authHdr6_length authHdr6_word0 ptsTo_auth6_eq
  ok_s210_reads ok_s32_reads ok_out56_reassemble
  ptsTo_doneEmptyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr (
  bv64_ofNat_ne_zero reaches_bind_ptsTo
  writeSlice_length_eq ptsTo_pair64_uninit16
  ek_ct2_drop_sorted16_reaches ek_ct2_dealloc_dec_and_drop_reaches
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  writeSlice_length_eq

attribute [local irreducible] Carbon.Pure.writeSlice

/-! ## 1. Slice Read Bridges & `.ok` Envelope Folding -/

theorem getD_readSlice (bs : List (BitVec 8)) (off n k : Nat) (hk : k < n) :
    (Carbon.Pure.readSlice bs off n).getD k 0#8 = bs.getD (off + k) 0#8 := by
  simp [Carbon.Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

theorem word64_readSlice8 (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE (Carbon.Pure.readSlice bs off 8) 0 = word64OfBytesLE bs off := by
  unfold word64OfBytesLE word32OfBytesLE; simp only [Nat.zero_add]
  repeat rw [getD_readSlice bs off 8 _ (by decide)]
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

theorem word128_readSlice16 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE (Carbon.Pure.readSlice bs off 16) 0 = word128OfBytesLE bs off := by
  unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE; simp only [Nat.zero_add]
  repeat rw [getD_readSlice bs off 16 _ (by decide)]
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

attribute [local simp] word64_readSlice8 word128_readSlice16

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

private theorem hz16 (p : BitVec 64) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 0#64)) =
      ptsTo p .full (leBytes128 0#128) := by
  have h := u64_pair_eq_ptsTo16 p 0#64 0#64
  dsimp only [ptsToU64] at h
  have heq : leBytes64 0#64 ++ leBytes64 0#64 = leBytes128 0#128 := by decide
  rwa [heq] at h

private theorem hzpair16 (p : BitVec 64) :
    ptsTo p .full (leBytes64 0#64 ++ leBytes64 0#64) = ptsTo p .full (leBytes128 0#128) := by
  rw [show leBytes64 0#64 ++ leBytes64 0#64 = leBytes128 0#128 by decide]

theorem reaches_pull_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre rest : SepProp} {post : BitVec 64 → SepProp} {rb : MachineRegs}
    (hpull : pre ⊢ regsOwn rb ∗ rest)
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ rest) post) :
    Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (h rb rfl)

private theorem ok_done_res_intro {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (ep : Epoch) (auth' : Authenticator)
    (ss tail8 : List (BitVec 8))
    (rkCap' : Nat) (rkPtr' : BitVec 64) (mkCap' : Nat) (mkPtr' : BitVec 64)
    (ssOutPtr : BitVec 64)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (htail8 : tail8.length = 8)
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hss_len : ss.length = 32)
    (hrk_le : 32 ≤ rkCap') (hrk_lt : rkCap' < 2 ^ 63) (hrk_nz : rkPtr' ≠ 0#64)
    (hrk_bnd : rkPtr'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_le : 32 ≤ mkCap') (hmk_lt : mkCap' < 2 ^ 63) (hmk_nz : mkPtr' ≠ 0#64)
    (hmk_bnd : mkPtr'.toNat + mkCap' ≤ 2 ^ 64)
    (hss_nz : ssOutPtr ≠ 0#64) (hss_bnd : ssOutPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo outPtr .full
       (leBytes64 vecNoneNicheWord ++
         authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) ∗
     ptsTo rkPtr' .full auth'.rootKey ∗
     ptsToUninit (rkPtr' + 32#64) (rkCap' - 32) ∗ block rkPtr' rkCap' ∗
     ptsTo mkPtr' .full auth'.macKey ∗
     ptsToUninit (mkPtr' + 32#64) (mkCap' - 32) ∗ block mkPtr' mkCap' ∗
     ptsToU64 (outPtr + 0x38#64) .full (ep + 1#64) ∗
     PolyDecoderOwn block (outPtr + 0x40#64) .full (emptyPolyDecoder 48) ∗
     ptsTo (outPtr + 0x1d0#64) .full (leBytes64 32#64 ++ leBytes64 ssOutPtr) ∗
     ptsTo (outPtr + 0x1e0#64) .full (leBytes64 32#64 ++ leBytes64 ep) ∗
     ptsTo ssOutPtr .full ss ∗ block ssOutPtr 32 ∗
     ptsTo (outPtr + 0x1f0#64) .full tail8) ⊢
      EkSentCt1RecvCt2ResOwn (F := F) block outPtr .full
        (.ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, ss⟩))) := by
  have hd_wf : DecoderRecvWf (emptyPolyDecoder 48) := ⟨emptyPolyDecoder_wf 48, by decide⟩
  have hsplit56 :
      ptsTo outPtr .full
        (leBytes64 vecNoneNicheWord ++
          authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) =
        (ptsToU64 outPtr .full vecNoneNicheWord ∗
         ptsTo (outPtr + 8#64) .full
           (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64)) := by
    change _ = (ptsTo outPtr .full (leBytes64 vecNoneNicheWord) ∗ _)
    rw [ptsTo_append (addr := outPtr) (bs1 := leBytes64 vecNoneNicheWord)
      (by simp [authHdr6_length]), Carbon.Pure.leBytes64_length]
  have hauth_words := (ptsTo_auth6_eq (outPtr + 8#64)
    (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hauth_words
  have hrk_own :
      (ptsToU64 (outPtr + 8#64) .full (BitVec.ofNat 64 rkCap') ∗
       ptsToU64 (outPtr + 16#64) .full rkPtr' ∗
       ptsToU64 (outPtr + 24#64) .full 32#64 ∗
       ptsTo rkPtr' .full auth'.rootKey ∗
       ptsToUninit (rkPtr' + 32#64) (rkCap' - 32) ∗ block rkPtr' rkCap') ⊢
        SpqrByteVecOwn block (outPtr + 8#64) .full auth'.rootKey := by
    unfold SpqrByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ rkCap')
    refine Entails.trans ?_ (sepExists_intro _ rkPtr')
    have hbnd := add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega)
    have h0 : rkCap' ≠ 0 := by omega
    rw [hrk_len]
    simp only [h0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    apply pure_sepConj_intro_left ⟨hbnd, hrk_le, hrk_lt, hrk_nz, hrk_bnd⟩
    sep_cancel
  have hmk_own :
      (ptsToU64 (outPtr + 32#64) .full (BitVec.ofNat 64 mkCap') ∗
       ptsToU64 (outPtr + 40#64) .full mkPtr' ∗
       ptsToU64 (outPtr + 48#64) .full 32#64 ∗
       ptsTo mkPtr' .full auth'.macKey ∗
       ptsToUninit (mkPtr' + 32#64) (mkCap' - 32) ∗ block mkPtr' mkCap') ⊢
        SpqrByteVecOwn block (outPtr + 32#64) .full auth'.macKey := by
    unfold SpqrByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ mkCap')
    refine Entails.trans ?_ (sepExists_intro _ mkPtr')
    have hbnd := add_ofNat_bound (ptr := outPtr) (n1 := 32) (n2 := 24) (by omega)
    have h0 : mkCap' ≠ 0 := by omega
    rw [hmk_len]
    simp only [h0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    apply pure_sepConj_intro_left ⟨hbnd, hmk_le, hmk_lt, hmk_nz, hmk_bnd⟩
    sep_cancel
  have h1d0 := (u64_pair_eq_ptsTo16 (outPtr + 0x1d0#64) 32#64 ssOutPtr).symm
  have h1e0 := (u64_pair_eq_ptsTo16 (outPtr + 0x1e0#64) 32#64 ep).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1d0 h1e0
  have hss_own :
      (ptsToU64 (outPtr + 0x1d0#64) .full 32#64 ∗
       ptsToU64 (outPtr + 0x1d8#64) .full ssOutPtr ∗
       ptsToU64 (outPtr + 0x1e0#64) .full 32#64 ∗
       ptsTo ssOutPtr .full ss ∗ block ssOutPtr 32) ⊢
        SpqrByteVecOwn block (outPtr + 0x1d0#64) .full ss := by
    unfold SpqrByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ 32)
    refine Entails.trans ?_ (sepExists_intro _ ssOutPtr)
    have hbnd := add_ofNat_bound (ptr := outPtr) (n1 := 0x1d0) (n2 := 24) (by omega)
    have hu0 : ptsToUninit (ssOutPtr + 32#64) 0 = emp := Carbon.ptsToUninit_zero _
    have h32_nz : (32 : Nat) ≠ 0 := by decide
    rw [hss_len]
    simp only [h32_nz, Nat.sub_self, hu0, emp_sepConj, ↓reduceIte,
      BitVec.add_assoc, BitVec.reduceAdd]
    apply pure_sepConj_intro_left ⟨hbnd, Nat.le_refl 32, by decide, hss_nz, hss_bnd⟩
    sep_cancel
  rw [hsplit56, hauth_words, h1d0, h1e0]
  unfold EkSentCt1RecvCt2ResOwn UnchunkedNoHeaderReceivedOwn AuthenticatorOwn EpochSecretOwn
  dsimp only [spqrPolyApi, spqrAuthApi]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ tail8)
  have hb8 := add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x38) (by omega)
  have hb8a := add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 48) (by omega)
  have hb1d0 := add_ofNat_bound (ptr := outPtr) (n1 := 0x1d0) (n2 := 0x20) (by omega)
  sep_rw [hrk_own, hmk_own, hss_own]
  have _ := hout_bnd; have _ := htail8; have _ := hd_wf
  sep_cancel

/-! ## 2. Inner Store Tails (`0x738..0x79c` & `0x7a0..0x81c -> 0x5c8/0x5d8 -> 0x5e0`) -/

set_option maxHeartbeats 400000 in
private theorem ek_ct2_step_7a0_to_7e0
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (rb : MachineRegs) (stackRem : Nat) (outPtr : BitVec 64)
    (hsp : rb.sp.toNat % 16 = 0) (hx19 : rb.x19 = outPtr) (hv0 : rb.simd.v0 = 0#128)
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsTo (rb.sp + 0x240#64) .full (leBytes128 0#128) ∗
      ptsToUninit (outPtr + 0x48#64) 8 ∗ ptsToUninit (outPtr + 0x60#64) 8 ∗
      ptsToUninit (outPtr + 0x78#64) 8 ∗ ptsToUninit (outPtr + 0x90#64) 8 ∗
      ptsToUninit (outPtr + 0xa8#64) 8 ∗ ptsToUninit (outPtr + 0xc0#64) 8 ∗
      ptsToUninit (outPtr + 0xd8#64) 8 ∗ ptsToUninit (outPtr + 0xe0#64) 16 ∗
      ptsToUninit (outPtr + 0xf0#64) 8 ∗ ptsToUninit (outPtr + 0x108#64) 16 ∗
      ptsToUninit (outPtr + 0x118#64) 16 ∗ ptsToUninit (outPtr + 0x138#64) 16 ∗
      ptsToUninit (outPtr + 0x148#64) 16 ∗ ptsToUninit (outPtr + 0x168#64) 16 ∗ frame)
    (hk : ∀ rb' : MachineRegs,
      rb'.x8 = 2#64 → rb'.x19 = outPtr → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x24 = rb.x24 → rb'.x26 = rb.x26 → rb'.x28 = rb.x28 → SpSimdEq rb rb' →
      rb'.simd.v0 = 0#128 →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x7e0#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp stackRem ∗
          ptsToUninit (rb.sp + 0x240#64) 16 ∗
          ptsTo (outPtr + 0x48#64) .full (leBytes64 2#64) ∗
          ptsTo (outPtr + 0x60#64) .full (leBytes64 2#64) ∗
          ptsTo (outPtr + 0x78#64) .full (leBytes64 2#64) ∗
          ptsTo (outPtr + 0x90#64) .full (leBytes64 2#64) ∗
          ptsTo (outPtr + 0xa8#64) .full (leBytes64 2#64) ∗
          ptsTo (outPtr + 0xc0#64) .full (leBytes64 2#64) ∗
          ptsTo (outPtr + 0xd8#64) .full (leBytes64 2#64) ∗
          ptsTo (outPtr + 0xe0#64) .full (leBytes128 0#128) ∗
          ptsTo (outPtr + 0xf0#64) .full (leBytes64 2#64) ∗
          ptsTo (outPtr + 0x108#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
          ptsTo (outPtr + 0x118#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
          ptsTo (outPtr + 0x138#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
          ptsTo (outPtr + 0x148#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
          ptsTo (outPtr + 0x168#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x7a0#64) pre post := by
  subst hx19; refine Reaches.mono_pre hpull ?_
  sym_steps 1; rw [hv0]; sym_steps 15; simp only [movw_2]
  have hu_240 : ptsTo (rb.sp + 0x240#64) .full (leBytes128 0#128) ⊢
      |==> ptsToUninit (rb.sp + 0x240#64) 16 := by
    simpa using ptsTo_uninit_of_full (rb.sp + 0x240#64) (leBytes128 0#128)
  sep_rw [hu_240]
  refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb' hrb' => ?_
  exact Reaches.mono_pre (by sep_perm)
    (hk rb' (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
      (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']; prove_sp_simd) (by rw [hrb']))

set_option maxHeartbeats 400000 in
private theorem ek_ct2_ok_from_7a0_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hpl : SpqrRecvPlacement pl) (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa_cur sa_cur : Nat)
    (outPtr decPtr ssOutPtr rkPtr' mkPtr' : BitVec 64) (decCap rkCap' mkCap' : Nat)
    (ep : Epoch) (auth' : Authenticator) (ss out56 pad7 tail8 : List (BitVec 8))
    (sets : List SortedSetPt)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst : Nat.max deps.deallocSN deps.dropSortedSet16SN ≤ stackRem)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hx19 : rb.x19 = outPtr) (hx21 : rb.x21 = decPtr) (hx22 : rb.x22 = ep)
    (hx24 : rb.x24 = BitVec.ofNat 64 decCap) (hx26 : rb.x26 = ssOutPtr)
    (hx28 :
      (rb.x28.truncate 32).truncate 8 =
        (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64).getD 8 0#8 ∧
      rb.x28.truncate 8 =
        (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64).getD 8 0#8)
    (hv0 : rb.simd.v0 = 0#128) (hss_len : ss.length = 32)
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hsets : sets.length = 16) (hout56 : out56.length = 56)
    (hpad7 : pad7.length = 7) (htail8 : tail8.length = 8)
    (hrk_cap : 32 ≤ rkCap' ∧ rkCap' < 2 ^ 63 ∧ rkPtr' ≠ 0#64 ∧ rkPtr'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_cap : 32 ≤ mkCap' ∧ mkCap' < 2 ^ 63 ∧ mkPtr' ≠ 0#64 ∧ mkPtr'.toNat + mkCap' ≤ 2 ^ 64)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64))
    (hssOut_nz : ssOutPtr ≠ 0#64) (hssOut_bnd : ssOutPtr.toNat + 32 ≤ 2 ^ 64)
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗
      ptsTo (rb.sp + 0x240#64) .full (leBytes128 0#128) ∗
      ptsTo outPtr .full
        (Carbon.Pure.writeSlice
          (Carbon.Pure.writeSlice
            (Carbon.Pure.writeSlice
              (Carbon.Pure.writeSlice out56 17
                (leBytes128 (word128OfBytesLE
                  (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 9)))
              40 (leBytes128 (word128OfBytesLE
                (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 32)))
            0 (leBytes64 vecNoneNicheWord ++ leBytes64 (word64OfBytesLE
              (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 0)))
          32 (leBytes64 (word64OfBytesLE
            (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 24))) ∗
      ptsTo (outPtr + 0x38#64) .full (leBytes64 (ep + 1#64) ++ leBytes64 0#64) ∗
      ptsToUninit (outPtr + 0x48#64) 8 ∗ ptsTo (outPtr + 0x50#64) .full (leBytes128 0#128) ∗
      ptsToUninit (outPtr + 0x60#64) 8 ∗ ptsTo (outPtr + 0x68#64) .full (leBytes128 0#128) ∗
      ptsToUninit (outPtr + 0x78#64) 8 ∗ ptsTo (outPtr + 0x80#64) .full (leBytes128 0#128) ∗
      ptsToUninit (outPtr + 0x90#64) 8 ∗ ptsTo (outPtr + 0x98#64) .full (leBytes128 0#128) ∗
      ptsToUninit (outPtr + 0xa8#64) 8 ∗ ptsTo (outPtr + 0xb0#64) .full (leBytes128 0#128) ∗
      ptsToUninit (outPtr + 0xc0#64) 8 ∗ ptsTo (outPtr + 0xc8#64) .full (leBytes128 0#128) ∗
      ptsToUninit (outPtr + 0xd8#64) 241 ∗ ptsTo (outPtr + 0x1c9#64) .full pad7 ∗
      ptsToUninit (outPtr + 0x1d0#64) 16 ∗ ptsToUninit (outPtr + 0x1e0#64) 16 ∗
      ptsTo (outPtr + 0x1f0#64) .full tail8 ∗
      ptsTo rkPtr' .full auth'.rootKey ∗ ptsToUninit (rkPtr' + 32#64) (rkCap' - 32) ∗ m.Block rkPtr' rkCap' ∗
      ptsTo mkPtr' .full auth'.macKey ∗ ptsToUninit (mkPtr' + 32#64) (mkCap' - 32) ∗ m.Block mkPtr' mkCap' ∗
      ptsTo ssOutPtr .full ss ∗ m.Block ssOutPtr 32 ∗
      (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) ∗
      m.Heap pa_cur sa_cur ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end : Nat),
      pa_cur ≤ pa_end → SpSimdEq rb rb_end →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp stackRem ∗
          EkSentCt1RecvCt2ResOwn (F := F) m.Block outPtr .full
            (.ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, ss⟩))) ∗
          ptsToUninit (rb.sp + 0x48#64) 0x180 ∗ ptsToUninit (rb.sp + 0x240#64) 16 ∗
          m.Heap pa_end sa_cur ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x7a0#64) pre post := by
  subst hx19 hx21 hx22 hx26
  let a48 := authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64
  have ha48_len : a48.length = 48 := authHdr6_length _ _ _ _ _ _
  refine Reaches.mono_pre hpull ?_
  rw [ptsToUninit_split2 (rb.x19 + 0xd8#64) 48 193 (by decide),
      ptsToUninit_split2 (rb.x19 + 0xd8#64) 24 24 (by decide),
      ptsToUninit_split2 (rb.x19 + 0xd8#64) 8 16 (by decide),
      ptsToUninit_split2 ((rb.x19 + 0xd8#64) + 24#64) 8 16 (by decide),
      ptsToUninit_split2 ((rb.x19 + 0xd8#64) + 48#64) 192 1 (by decide),
      ptsToUninit_split2 ((rb.x19 + 0xd8#64) + 48#64) 96 96 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_split2 (rb.x19 + 0x108#64) 48 48 (by decide),
      ptsToUninit_split2 (rb.x19 + 0x108#64) 16 32 (by decide),
      ptsToUninit_split2 ((rb.x19 + 0x108#64) + 16#64) 16 16 (by decide),
      ptsToUninit_split2 ((rb.x19 + 0x108#64) + 48#64) 16 32 (by decide),
      ptsToUninit_split2 (((rb.x19 + 0x108#64) + 48#64) + 16#64) 16 16 (by decide),
      ptsToUninit_split2 (rb.x19 + 0x168#64) 48 48 (by decide),
      ptsToUninit_split2 (rb.x19 + 0x168#64) 16 32 (by decide),
      ptsToUninit_split2 ((rb.x19 + 0x168#64) + 16#64) 16 16 (by decide),
      ptsToUninit_split2 ((rb.x19 + 0x168#64) + 48#64) 16 32 (by decide),
      ptsToUninit_split2 (((rb.x19 + 0x168#64) + 48#64) + 16#64) 16 16 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine ek_ct2_step_7a0_to_7e0 hcode rb stackRem rb.x19 hsp rfl hv0
    (by sep_cancel; exact Entails.rfl) ?_
  intro rb_7e0 hx8_7e0 hx19_7e0 hx21_7e0 hx22_7e0 hx24_7e0 hx26_7e0 hx28_7e0 hsp_7e0 hv0_7e0
  have hsp_7e0_eq : rb_7e0.sp = rb.sp := hsp_7e0.sp_eq
  have hsp_7e0_al : rb_7e0.sp.toNat % 16 = 0 := by rw [hsp_7e0_eq]; exact hsp
  rw [← hx19_7e0, ← hsp_7e0_eq]
  sym_steps 1
  rw [hx8_7e0, hx19_7e0, hx21_7e0, hx22_7e0, hx24_7e0, hx26_7e0, hx28_7e0, hsp_7e0_eq, hv0_7e0, hx24]
  sym_steps 13
  simp only [movw_48, movw_32]; try rw [show BitVec.truncate 8 0#64 = 0#8 from rfl]
  refine reaches_bind_ptsTo rb.x19 (by sep_cancel; exact Entails.rfl) fun out56_cur hout56_cur => ?_
  have hout56_final : out56_cur = leBytes64 vecNoneNicheWord ++ a48 := by
    rw [hout56_cur]
    exact Eq.trans (congrArg (Carbon.Pure.writeSlice _ 16) (congrArg (· :: []) hx28.2))
      (ok_out56_reassemble a48 out56 ha48_len hout56)
  dsimp only [a48] at hout56_final; rw [hout56_final]
  have h38_split : ptsTo (rb.x19 + 0x38#64) .full (leBytes64 (rb.x22 + 1#64) ++ leBytes64 0#64) =
      (ptsToU64 (rb.x19 + 0x38#64) .full (rb.x22 + 1#64) ∗ ptsTo (rb.x19 + 0x40#64) .full (leBytes64 0#64)) := by
    have h := (u64_pair_eq_ptsTo16 (rb.x19 + 0x38#64) (rb.x22 + 1#64) 0#64).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  rw [h38_split]
  have hout_dec48_bnd := add_ofNat_bound (ptr := rb.x19) (n1 := 0x40) (n2 := 0x190) (by omega)
  refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_818 hrb_818 => ?_
  refine Reaches.mono_pre (P' :=
      ctx ∗ regsOwn rb_818 ∗ StackBelow rb.sp stackRem ∗
      EkSentCt1RecvCt2ResOwn (F := F) m.Block rb.x19 .full
        (.ok (.done (⟨⟨rb.x22 + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨rb.x22, ss⟩))) ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗ ptsToUninit (rb.sp + 0x240#64) 16 ∗
      (if decCap = 0 then emp else ptsToUninit rb.x21 decCap ∗ m.Block rb.x21 decCap) ∗
      m.Heap pa_cur sa_cur ∗ frame)
    (by sep_cancel
        refine Entails.trans ?_ (ok_done_res_intro m.Block rb.x19 rb.x22 auth' ss tail8
          rkCap' rkPtr' mkCap' mkPtr' rb.x26 hout_bnd htail8 hrk_len hmk_len hss_len
          hrk_cap.1 hrk_cap.2.1 hrk_cap.2.2.1 hrk_cap.2.2.2
          hmk_cap.1 hmk_cap.2.1 hmk_cap.2.2.1 hmk_cap.2.2.2 hssOut_nz hssOut_bnd)
        sep_cancel
        exact Entails.trans (by sep_perm) (ptsTo_doneEmptyDecoderOwn m.Block rb.x19 pad7 hout_dec48_bnd hpad7)) ?_
  rw [hrb_818]
  by_cases hdec0 : decCap = 0
  · simp only [hdec0, ↓reduceIte]; sym_branch hbr_dec; sym_steps 1
    refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb1 hrb1 => ?_
    have hrb1_sp : rb1.sp = rb.sp := by rw [hrb1]
    exact ek_ct2_drop_sorted16_reaches hcode hpl deps rb1 stackRem pa_cur sa_cur sets
      (by rw [hrb1_sp]; exact hsp) (by rw [hrb1_sp]; exact hsp_bnd)
      (by simp only [Nat.max_le] at hst; exact hst.2) hsets (by rw [hrb1_sp]; sep_cancel; exact Entails.rfl)
      (fun rb_end pa' hpa' hsp' => by
        rw [hrb1_sp]
        exact Reaches.mono_pre (by sep_perm)
          (hk rb_end pa' hpa' (spSimdEq_trans (by rw [hrb1]; prove_sp_simd) hsp')))
  · simp only [hdec0, ↓reduceIte]
    have hdec_bv_nz := bv64_ofNat_ne_zero (by omega) hdec_cap.1
    sym_branch hbr_dec
    · refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb1 hrb1 => ?_
      have hrb1_sp : rb1.sp = rb.sp := by rw [hrb1]
      exact ek_ct2_dealloc_dec_and_drop_reaches hcode hpl deps rb1 stackRem decCap pa_cur sa_cur rb.x21 sets
        (by rw [hrb1_sp]; exact hsp) (by rw [hrb1_sp]; exact hsp_bnd) hst
        (by rw [hrb1]) (by rw [hrb1]) (hdec_cap.2 hdec0) hsets (by rw [hrb1_sp]; sep_cancel; exact Entails.rfl)
        (fun rb_end pa' hpa' hsp' => by
          rw [hrb1_sp]
          exact Reaches.mono_pre (by sep_perm)
            (hk rb_end pa' hpa' (spSimdEq_trans (by rw [hrb1]; prove_sp_simd) hsp')))
    · exact absurd (bne_eq_false_iff_eq.mp hbr_dec) hdec_bv_nz

set_option maxHeartbeats 400000 in
private theorem ek_ct2_ok_from_738_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa_cur sa_cur : Nat)
    (outPtr decPtr ssOutPtr rkPtr' mkPtr' : BitVec 64)
    (decCap rkCap' mkCap' : Nat)
    (ep : Epoch) (auth' : Authenticator)
    (ss s260 out56 pad7 tail8 : List (BitVec 8))
    (sets : List SortedSetPt)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst : Nat.max deps.deallocSN deps.dropSortedSet16SN ≤ stackRem)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hx8 : rb.x8 = vecNoneNicheWord)
    (hx9 : rb.x9 = word64OfBytesLE
      (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 0)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = rb.sp + 0x1f0#64)
    (hx21 : rb.x21 = decPtr) (hx22 : rb.x22 = ep)
    (hx24 : rb.x24 = BitVec.ofNat 64 decCap) (hx26 : rb.x26 = ssOutPtr)
    (hx28 :
      (rb.x28.truncate 32).truncate 8 =
        (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64
          (BitVec.ofNat 64 mkCap') mkPtr' 32#64).getD 8 0#8 ∧
      rb.x28.truncate 8 =
        (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64
          (BitVec.ofNat 64 mkCap') mkPtr' 32#64).getD 8 0#8)
    (hx29 : rb.x29 = rb.sp + 0x960#64) (hv0 : rb.simd.v0 = 0#128)
    (hss_len : ss.length = 32)
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hsets : sets.length = 16) (hs260 : s260.length = 32)
    (hout56 : out56.length = 56) (hpad7 : pad7.length = 7) (htail8 : tail8.length = 8)
    (hrk_cap : 32 ≤ rkCap' ∧ rkCap' < 2 ^ 63 ∧ rkPtr' ≠ 0#64 ∧ rkPtr'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_cap : 32 ≤ mkCap' ∧ mkCap' < 2 ^ 63 ∧ mkPtr' ≠ 0#64 ∧ mkPtr'.toNat + mkCap' ≤ 2 ^ 64)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64))
    (hssOut_nz : ssOutPtr ≠ 0#64) (hssOut_bnd : ssOutPtr.toNat + 32 ≤ 2 ^ 64)
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsToU64 rb.sp .full (ep + 1#64) ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗
      ptsToUninit (rb.sp + 0x210#64) 8 ∗ ptsToUninit (rb.sp + 0x218#64) 8 ∗
      ptsToUninit (rb.sp + 0x240#64) 8 ∗ ptsToUninit (rb.sp + 0x248#64) 8 ∗
      ptsTo (rb.sp + 0x260#64) .full
        (Carbon.Pure.writeSlice
          (Carbon.Pure.writeSlice s260 0
            (leBytes128 (word128OfBytesLE
              (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 9)))
          15 (leBytes64 (word64OfBytesLE
            (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 24))) ∗
      ptsToUninit (rb.sp + 0x490#64) 8 ∗ ptsTo (rb.sp + 0x498#64) .full (leBytes64 0#64) ∗
      ptsToUninit (rb.sp + 0x4c0#64) 8 ∗ ptsToUninit (rb.sp + 0x4c8#64) 8 ∗
      ptsTo (rb.sp + 0x4e0#64) .full (leBytes128 0#128) ∗
      ptsTo (rb.sp + 0x8a0#64) .full (leBytes128 0#128) ∗
      ptsToUninit (rb.sp + 0x928#64) 16 ∗
      ptsTo outPtr .full
        (Carbon.Pure.writeSlice
          (Carbon.Pure.writeSlice out56 17
            (leBytes128 (word128OfBytesLE
              (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 9)))
          40 (leBytes128 (word128OfBytesLE
            (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 32))) ∗
      ptsToUninit (outPtr + 0x38#64) 16 ∗
      ptsToUninit (outPtr + 0x48#64) 385 ∗
      ptsTo (outPtr + 0x1c9#64) .full pad7 ∗
      ptsToUninit (outPtr + 0x1d0#64) 16 ∗ ptsToUninit (outPtr + 0x1e0#64) 16 ∗
      ptsTo (outPtr + 0x1f0#64) .full tail8 ∗
      ptsTo rkPtr' .full auth'.rootKey ∗ ptsToUninit (rkPtr' + 32#64) (rkCap' - 32) ∗ m.Block rkPtr' rkCap' ∗
      ptsTo mkPtr' .full auth'.macKey ∗ ptsToUninit (mkPtr' + 32#64) (mkCap' - 32) ∗ m.Block mkPtr' mkCap' ∗
      ptsTo ssOutPtr .full ss ∗ m.Block ssOutPtr 32 ∗
      (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) ∗
      m.Heap pa_cur sa_cur ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end : Nat),
      pa_cur ≤ pa_end → SpSimdEq rb rb_end →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp stackRem ∗
          EkSentCt1RecvCt2ResOwn (F := F) m.Block outPtr .full
            (.ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, ss⟩))) ∗
          ptsToUninit rb.sp 8 ∗ ptsToUninit (rb.sp + 0x48#64) 0x180 ∗
          ptsToUninit (rb.sp + 0x210#64) 16 ∗ ptsToUninit (rb.sp + 0x240#64) 16 ∗
          ptsToUninit (rb.sp + 0x260#64) 32 ∗ ptsToUninit (rb.sp + 0x490#64) 16 ∗
          ptsToUninit (rb.sp + 0x4c0#64) 16 ∗ ptsToUninit (rb.sp + 0x4e0#64) 16 ∗
          ptsToUninit (rb.sp + 0x8a0#64) 16 ∗ ptsToUninit (rb.sp + 0x928#64) 16 ∗
          m.Heap pa_end sa_cur ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x738#64) pre post := by
  subst hx19 hx21 hx22 hx26
  let a48 := authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64
    (BitVec.ofNat 64 mkCap') mkPtr' 32#64
  have ha48_len : a48.length = 48 := authHdr6_length _ _ _ _ _ _
  obtain ⟨_, _, _, hr260_15⟩ := ok_s32_reads a48 s260 ha48_len hs260
  dsimp only [a48] at hr260_15
  refine Reaches.mono_pre hpull ?_
  rw [ptsToUninit_split2 (rb.x19 + 0x48#64) 144 241 (by decide),
      ptsToUninit_split2 (rb.x19 + 0x48#64) 72 72 (by decide),
      ptsToUninit_split2 (rb.x19 + 0x48#64) 24 48 (by decide),
      ptsToUninit_split2 ((rb.x19 + 0x48#64) + 24#64) 24 24 (by decide),
      ptsToUninit_split2 ((rb.x19 + 0x48#64) + 72#64) 24 48 (by decide),
      ptsToUninit_split2 (((rb.x19 + 0x48#64) + 72#64) + 24#64) 24 24 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_split2 (rb.x19 + 0x48#64) 8 16 (by decide),
      ptsToUninit_split2 (rb.x19 + 0x60#64) 8 16 (by decide),
      ptsToUninit_split2 (rb.x19 + 0x78#64) 8 16 (by decide),
      ptsToUninit_split2 (rb.x19 + 0x90#64) 8 16 (by decide),
      ptsToUninit_split2 (rb.x19 + 0xa8#64) 8 16 (by decide),
      ptsToUninit_split2 (rb.x19 + 0xc0#64) 8 16 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sym_steps 1; rw [hx8, hx9, hx20, hx24, hx29, hv0]; sym_steps 6
  have h490z := hz16 (rb.sp + 0x490#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h490z
  sep_rw [Entails.of_eq h490z]; sym_steps 3
  have h210z := hz16 (rb.sp + 0x210#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h210z
  sep_rw [Entails.of_eq h210z]; sym_steps 6
  simp only [word64_readSlice8, hr260_15]; sep_rw [Entails.of_eq (hzpair16 (rb.sp + 0x928#64))]
  sym_steps 6
  have h4c0z := hz16 (rb.sp + 0x4c0#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h4c0z
  sep_rw [Entails.of_eq h4c0z]; sym_steps 4
  have h240z := hz16 (rb.sp + 0x240#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h240z
  have hu_sp0 := ptsTo_uninit_of_full rb.sp (leBytes64 (rb.x22 + 1#64))
  refine reaches_bind_ptsTo (rb.sp + 0x260#64) (by sep_cancel; exact Entails.rfl) fun s260' hs260' => ?_
  have hu_260 : ptsTo (rb.sp + 0x260#64) .full s260' ⊢ |==> ptsToUninit (rb.sp + 0x260#64) 32 := by
    have hl : s260'.length = 32 := by rw [hs260']; simp [hs260]
    simpa only [hl] using ptsTo_uninit_of_full (rb.sp + 0x260#64) s260'
  have hu_z16 : ∀ p : BitVec 64, ptsTo p .full (leBytes128 0#128) ⊢ |==> ptsToUninit p 16 :=
    fun p => by simpa using ptsTo_uninit_of_full p (leBytes128 0#128)
  sep_rw [Entails.of_eq h240z, hu_sp0, hu_260,
    hu_z16 (rb.sp + 0x210#64), hu_z16 (rb.sp + 0x490#64), hu_z16 (rb.sp + 0x4c0#64),
    hu_z16 (rb.sp + 0x4e0#64), hu_z16 (rb.sp + 0x8a0#64), hu_z16 (rb.sp + 0x928#64)]
  refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_7a0 hrb_7a0 => ?_
  have hsp_7a0 : rb_7a0.sp = rb.sp := by rw [hrb_7a0]
  exact ek_ct2_ok_from_7a0_reaches hcode hpl deps rb_7a0 stackRem pa_cur sa_cur
    rb.x19 rb.x21 rb.x26 rkPtr' mkPtr' decCap rkCap' mkCap' rb.x22 auth' ss out56 pad7 tail8 sets
    (by rw [hsp_7a0]; exact hsp) (by rw [hsp_7a0]; exact hsp_bnd) hst hout_bnd
    (by rw [hrb_7a0]) (by rw [hrb_7a0]) (by rw [hrb_7a0]) (by rw [hrb_7a0]) (by rw [hrb_7a0])
    (by rw [hrb_7a0]; exact hx28) (by rw [hrb_7a0]) hss_len hrk_len hmk_len hsets hout56 hpad7 htail8
    hrk_cap hmk_cap hdec_cap hssOut_nz hssOut_bnd (by rw [hsp_7a0]; sep_cancel; exact Entails.rfl)
    (fun rb_end pa' hpa' hsp' => by
      rw [hsp_7a0]
      exact Reaches.mono_pre (by sep_perm)
        (hk rb_end pa' hpa' (spSimdEq_trans (by rw [hrb_7a0]; prove_sp_simd) hsp')))

/-! ## 3. Outer `.ok` Epilogue (`0x6c4..0x81c -> 0x5c8/0x5d8 -> 0x5e0`) -/

set_option maxHeartbeats 400000 in
theorem ek_ct2_ok_from_6c4_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa_cur sa_cur : Nat)
    (outPtr decPtr infoPtr dkPtr macPtr ct1Ptr' ct2Ptr ssOutPtr hmacPtr rkPtr' mkPtr' : BitVec 64)
    (decCap infoCap dkCap ct1Cap' hmacCap rkCap' mkCap' : Nat)
    (ep : Epoch) (auth' : Authenticator)
    (ss s210 : List (BitVec 8))
    (sets : List SortedSetPt)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst : Nat.max deps.deallocSN deps.dropSortedSet16SN ≤ stackRem)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = rb.sp + 0x1f0#64)
    (hx21 : rb.x21 = decPtr) (hx22 : rb.x22 = ep)
    (hx24 : rb.x24 = BitVec.ofNat 64 decCap) (hx25 : rb.x25 = ct2Ptr)
    (hx26 : rb.x26 = ssOutPtr)
    (hx28 :
      (rb.x28.truncate 32).truncate 8 =
        (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64
          (BitVec.ofNat 64 mkCap') mkPtr' 32#64).getD 8 0#8 ∧
      rb.x28.truncate 8 =
        (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64
          (BitVec.ofNat 64 mkCap') mkPtr' 32#64).getD 8 0#8)
    (hx29 : rb.x29 = rb.sp + 0x960#64)
    (hss_len : ss.length = 32)
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hsets : sets.length = 16) (hs210 : s210.length = 48)
    (hrk_cap : 32 ≤ rkCap' ∧ rkCap' < 2 ^ 63 ∧ rkPtr' ≠ 0#64 ∧ rkPtr'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_cap : 32 ≤ mkCap' ∧ mkCap' < 2 ^ 63 ∧ mkPtr' ≠ 0#64 ∧ mkPtr'.toNat + mkCap' ≤ 2 ^ 64)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64))
    (hct2_nz : ct2Ptr ≠ 0#64)
    (hssOut_nz : ssOutPtr ≠ 0#64) (hssOut_bnd : ssOutPtr.toNat + 32 ≤ 2 ^ 64)
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsToUninit outPtr 0x1f8 ∗ ptsToU64 rb.sp .full (ep + 1#64) ∗
      ptsTo (rb.sp + 8#64) .full
        (leBytes64 (word64OfBytesLE
          (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 0)) ∗
      ptsToU64 (rb.sp + 0x10#64) .full infoPtr ∗ ptsToU64 (rb.sp + 0x18#64) .full dkPtr ∗
      ptsToU64 (rb.sp + 0x20#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (rb.sp + 0x28#64) .full (BitVec.ofNat 64 dkCap) ∗
      ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗ ptsToU64 (rb.sp + 0x38#64) .full ct1Ptr' ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗ ptsToUninit (rb.sp + 0x1f0#64) 32 ∗
      ptsTo (rb.sp + 0x210#64) .full (Carbon.Pure.writeSlice (Carbon.Pure.writeSlice s210 0
        (leBytes128 (word128OfBytesLE (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 9) ++
         leBytes128 (word128OfBytesLE (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 25)))
        31 (leBytes64 (word64OfBytesLE (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) 40))) ∗
      ptsToUninit (rb.sp + 0x240#64) 64 ∗ ptsToUninit (rb.sp + 0x480#64) 16 ∗
      ptsTo (rb.sp + 0x490#64) .full (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64) ∗
      ptsToU64 (rb.sp + 0x4c0#64) .full (BitVec.ofNat 64 ct1Cap') ∗ ptsToU64 (rb.sp + 0x4c8#64) .full ct1Ptr' ∗
      ptsToU64 (rb.sp + 0x4e0#64) .full (BitVec.ofNat 64 hmacCap) ∗ ptsToU64 (rb.sp + 0x4e8#64) .full hmacPtr ∗
      ptsToUninit (rb.sp + 0x8a0#64) 16 ∗
      ptsToU64 (rb.sp + 0x928#64) .full (BitVec.ofNat 64 infoCap) ∗ ptsToUninit (rb.sp + 0x930#64) 8 ∗
      ptsTo rkPtr' .full auth'.rootKey ∗ ptsToUninit (rkPtr' + 32#64) (rkCap' - 32) ∗ m.Block rkPtr' rkCap' ∗
      ptsTo mkPtr' .full auth'.macKey ∗ ptsToUninit (mkPtr' + 32#64) (mkCap' - 32) ∗ m.Block mkPtr' mkCap' ∗
      ptsTo ssOutPtr .full ss ∗ m.Block ssOutPtr 32 ∗ ptsToUninit ct2Ptr 128 ∗ m.Block ct2Ptr 128 ∗
      (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) ∗
      m.Heap pa_cur sa_cur ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end : Nat),
      pa_cur ≤ pa_end → SpSimdEq rb rb_end →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp stackRem ∗
          EkSentCt1RecvCt2ResOwn (F := F) m.Block outPtr .full
            (.ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, ss⟩))) ∗
          ptsToUninit rb.sp 8 ∗ ptsToUninit (rb.sp + 8#64) 8 ∗ ptsToUninit (rb.sp + 0x10#64) 16 ∗
          ptsToUninit (rb.sp + 0x20#64) 8 ∗ ptsToUninit (rb.sp + 0x28#64) 8 ∗
          ptsToUninit (rb.sp + 0x30#64) 8 ∗ ptsToUninit (rb.sp + 0x38#64) 8 ∗
          ptsToUninit (rb.sp + 0x48#64) 0x180 ∗ ptsToUninit (rb.sp + 0x1f0#64) 32 ∗
          ptsToUninit (rb.sp + 0x210#64) 48 ∗ ptsToUninit (rb.sp + 0x240#64) 64 ∗
          ptsToUninit (rb.sp + 0x480#64) 16 ∗ ptsToUninit (rb.sp + 0x490#64) 48 ∗
          ptsToUninit (rb.sp + 0x4c0#64) 16 ∗ ptsToUninit (rb.sp + 0x4e0#64) 16 ∗
          ptsToUninit (rb.sp + 0x8a0#64) 16 ∗ ptsToUninit (rb.sp + 0x928#64) 16 ∗
          m.Heap pa_end sa_cur ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x6c4#64) pre post := by
  have hven_6d0 := hpl.ven_ek_sent_ct1 0x6d0 (by decide)
  let a48 := authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64
    (BitVec.ofNat 64 mkCap') mkPtr' 32#64
  have ha48_len : a48.length = 48 := authHdr6_length _ _ _ _ _ _
  refine Reaches.mono_pre hpull ?_
  sym_steps 3
  rw [hx19, hx20, hx21, hx22, hx24, hx25, hx26, hx29]
  simp only [movw_128, movw_1]
  sym_call (deps.dealloc_no_refund_ok ct2Ptr 128 pa_cur sa_cur)
  sym_steps 2
  rw [authHdr6_word0]
  sym_branch hbr_rk_niche
  · have h0 : BitVec.ofNat 64 rkCap' + 1#64 = 0#64 := by simpa using hbr_rk_niche
    have heq : BitVec.ofNat 64 rkCap' = vecNoneNicheWord := by
      dsimp only [vecNoneNicheWord]
      have := congrArg (· - 1#64) h0
      simpa [BitVec.add_sub_cancel] using this
    exact absurd heq (cap_ne_niche_words hrk_cap.2.1).1
  · obtain ⟨hr210_15, hr210_0, hr210_23⟩ := ok_s210_reads a48 s210 ha48_len hs210
    dsimp only [a48] at hr210_15 hr210_0 hr210_23
    sym_steps 3
    simp only [word64_readSlice8, word128_readSlice16, hr210_15, hr210_0, hr210_23]
    refine reaches_bind_ptsTo (rb.sp + 0x210#64) (by sep_cancel; exact Entails.rfl) fun s210' hs210' => ?_
    have hs210_u : ptsTo (rb.sp + 0x210#64) .full s210' ⊢ |==> ptsToUninit (rb.sp + 0x210#64) 48 := by
      have hl : s210'.length = 48 := by rw [hs210']; simp [hs210]
      simpa only [hl] using ptsTo_uninit_of_full (rb.sp + 0x210#64) s210'
    have ha48_u : ptsTo (rb.sp + 0x490#64) .full a48 ⊢ |==> ptsToUninit (rb.sp + 0x490#64) 48 := by
      simpa only [ha48_len] using ptsTo_uninit_of_full (rb.sp + 0x490#64) a48
    have h928_u :
        (ptsToU64 (rb.sp + 0x928#64) .full (BitVec.ofNat 64 infoCap) ∗
         ptsToUninit (rb.sp + 0x930#64) 8) ⊢ |==> ptsToUninit (rb.sp + 0x928#64) 16 := by
      have hu := ptsTo_uninit_of_full (rb.sp + 0x928#64) (leBytes64 (BitVec.ofNat 64 infoCap))
      simp only [Carbon.Pure.leBytes64_length] at hu
      sep_rw [hu]
      have hm := (ptsToUninit_add (addr := rb.sp + 0x928#64) (by decide : 8 + 8 ≤ 2 ^ 64)).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      rw [hm]; exact Carbon.bupd_intro _
    sep_rw [hs210_u, ha48_u, h928_u,
      ptsTo_pair64_uninit16 (rb.sp + 0x4c0#64) (BitVec.ofNat 64 ct1Cap') ct1Ptr',
      ptsTo_pair64_uninit16 (rb.sp + 0x4e0#64) (BitVec.ofNat 64 hmacCap) hmacPtr,
      ptsTo_pair64_uninit16 (rb.sp + 0x10#64) infoPtr dkPtr]
    rw [ptsToUninit_split2 (rb.sp + 0x240#64) 16 48 (by decide),
        ptsToUninit_split2 ((rb.sp + 0x240#64) + 16#64) 16 32 (by decide),
        ptsToUninit_split2 (rb.sp + 0x240#64) 8 8 (by decide),
        ptsToUninit_split2 ((rb.sp + 0x240#64) + 16#64) 8 8 (by decide),
        ptsToUninit_split2 (rb.sp + 0x210#64) 16 32 (by decide),
        ptsToUninit_split2 (rb.sp + 0x210#64) 8 8 (by decide),
        ptsToUninit_split2 (rb.sp + 0x490#64) 16 32 (by decide),
        ptsToUninit_split2 (rb.sp + 0x490#64) 8 8 (by decide),
        ptsToUninit_split2 (rb.sp + 0x4c0#64) 8 8 (by decide),
        ptsToUninit_split2 (rb.sp + 0x4e0#64) 8 8 (by decide),
        ptsToUninit_split2 outPtr 56 448 (by decide),
        ptsToUninit_split2 (outPtr + 56#64) 16 432 (by decide),
        ptsToUninit_split2 ((outPtr + 56#64) + 16#64) 385 47 (by decide),
        ptsToUninit_split2 (((outPtr + 56#64) + 16#64) + 385#64) 7 40 (by decide),
        ptsToUninit_split2 ((((outPtr + 56#64) + 16#64) + 385#64) + 7#64) 16 24 (by decide),
        ptsToUninit_split2 (((((outPtr + 56#64) + 16#64) + 385#64) + 7#64) + 16#64) 16 8 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    refine reaches_materialize_pull (rb.sp + 0x1f0#64) 32 (by sep_cancel; exact Entails.rfl) fun s1f0 hs1f0 => ?_
    refine reaches_materialize_pull (rb.sp + 0x260#64) 32 (by sep_cancel; exact Entails.rfl) fun s260 hs260 => ?_
    refine reaches_materialize_pull outPtr 56 (by sep_cancel; exact Entails.rfl) fun out56 hout56 => ?_
    refine reaches_materialize_pull (outPtr + 0x1c9#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_
    refine reaches_materialize_pull (outPtr + 0x1f0#64) 8 (by sep_cancel; exact Entails.rfl) fun tail8 htail8 => ?_
    obtain ⟨hr1f0_0, hr1f0_15, _, _⟩ := ok_s32_reads a48 s1f0 ha48_len hs1f0
    obtain ⟨_, _, hr260_0, _⟩ := ok_s32_reads a48 s260 ha48_len hs260
    dsimp only [a48] at hr1f0_0 hr1f0_15 hr260_0
    sym_steps 5
    simp only [word64_readSlice8, word128_readSlice16, hr1f0_0, hr1f0_15]
    sym_steps 6
    simp only [word128_readSlice16, hr260_0]
    have h250z := hz16 (rb.sp + 0x250#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h250z
    sep_rw [Entails.of_eq h250z]
    sym_steps 8
    have h4e0z := hz16 (rb.sp + 0x4e0#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h4e0z
    sep_rw [Entails.of_eq h4e0z, Entails.of_eq (hzpair16 (rb.sp + 0x8a0#64))]
    -- Reclaim dead stack slots before `0x738` so `ek_ct2_ok_from_738_reaches` has minimal frame
    have hu_sp8 := ptsTo_uninit_of_full (rb.sp + 8#64) (leBytes64 (BitVec.ofNat 64 rkCap'))
    have hu_sp20 := ptsTo_uninit_of_full (rb.sp + 0x20#64) (leBytes64 (BitVec.ofNat 64 decCap))
    have hu_sp28 := ptsTo_uninit_of_full (rb.sp + 0x28#64) (leBytes64 (BitVec.ofNat 64 dkCap))
    have hu_sp30 := ptsTo_uninit_of_full (rb.sp + 0x30#64) (leBytes64 macPtr)
    have hu_sp38 := ptsTo_uninit_of_full (rb.sp + 0x38#64) (leBytes64 ct1Ptr')
    have hu_250 : ptsTo (rb.sp + 0x250#64) .full (leBytes128 0#128) ⊢ |==> ptsToUninit (rb.sp + 0x250#64) 16 := by
      simpa using ptsTo_uninit_of_full (rb.sp + 0x250#64) (leBytes128 0#128)
    refine reaches_bind_ptsTo (rb.sp + 0x1f0#64) (by sep_cancel; exact Entails.rfl) fun s1f0' hs1f0' => ?_
    refine reaches_bind_ptsTo (rb.sp + 0x480#64) (by sep_cancel; exact Entails.rfl) fun s480' hs480' => ?_
    have hu_1f0 : ptsTo (rb.sp + 0x1f0#64) .full s1f0' ⊢ |==> ptsToUninit (rb.sp + 0x1f0#64) 32 := by
      have hl : s1f0'.length = 32 := by rw [hs1f0']; simp [hs1f0]
      simpa only [hl] using ptsTo_uninit_of_full (rb.sp + 0x1f0#64) s1f0'
    have hu_480 : ptsTo (rb.sp + 0x480#64) .full s480' ⊢ |==> ptsToUninit (rb.sp + 0x480#64) 16 := by
      have hl : s480'.length = 16 := by rw [hs480']; simp
      simpa only [hl] using ptsTo_uninit_of_full (rb.sp + 0x480#64) s480'
    sep_rw [hu_sp8, hu_sp20, hu_sp28, hu_sp30, hu_sp38, hu_250, hu_1f0, hu_480]
    refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_738 hrb_738 => ?_
    have hsp_738 : rb_738.sp = rb.sp := by rw [hrb_738]
    refine ek_ct2_ok_from_738_reaches hcode hpl deps rb_738 stackRem pa_cur sa_cur
      outPtr decPtr ssOutPtr rkPtr' mkPtr' decCap rkCap' mkCap' ep auth'
      ss s260 out56 pad7 tail8 sets
      (by rw [hsp_738]; exact hsp) (by rw [hsp_738]; exact hsp_bnd) hst hout_bnd
      (by rw [hrb_738]; rfl) (by rw [hrb_738]; exact (authHdr6_word0 _ _ _ _ _ _).symm)
      (by rw [hrb_738]) (by rw [hrb_738])
      (by rw [hrb_738]) (by rw [hrb_738]) (by rw [hrb_738]) (by rw [hrb_738])
      (by rw [hrb_738]; exact hx28) (by rw [hrb_738])
      (by rw [hrb_738])
      hss_len hrk_len hmk_len hsets hs260 hout56 hpad7 htail8
      hrk_cap hmk_cap hdec_cap hssOut_nz hssOut_bnd
      (by rw [hsp_738]; sep_cancel; exact Entails.rfl) ?_
    intro rb_end pa' hpa' hsp'
    rw [hsp_738]
    have hm_210 : (ptsToUninit (rb.sp + 0x210#64) 16 ∗ ptsToUninit (rb.sp + 0x220#64) 32) =
        ptsToUninit (rb.sp + 0x210#64) 48 := by
      have h := (ptsToUninit_add (addr := rb.sp + 0x210#64) (by decide : 16 + 32 ≤ 2 ^ 64)).symm
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    have hm_240 : (ptsToUninit (rb.sp + 0x240#64) 16 ∗ ptsToUninit (rb.sp + 0x250#64) 16 ∗
        ptsToUninit (rb.sp + 0x260#64) 32) = ptsToUninit (rb.sp + 0x240#64) 64 := by
      have h1 := (ptsToUninit_add (addr := rb.sp + 0x250#64) (by decide : 16 + 32 ≤ 2 ^ 64)).symm
      have h2 := (ptsToUninit_add (addr := rb.sp + 0x240#64) (by decide : 16 + 48 ≤ 2 ^ 64)).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
      rw [h1, h2]
    have hm_490 : (ptsToUninit (rb.sp + 0x490#64) 16 ∗ ptsToUninit (rb.sp + 0x4a0#64) 32) =
        ptsToUninit (rb.sp + 0x490#64) 48 := by
      have h := (ptsToUninit_add (addr := rb.sp + 0x490#64) (by decide : 16 + 32 ≤ 2 ^ 64)).symm
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    sep_rw [Entails.of_eq hm_210, Entails.of_eq hm_240, Entails.of_eq hm_490]
    exact Reaches.mono_pre (by sep_perm)
      (hk rb_end pa' hpa' (spSimdEq_trans (by rw [hrb_738]; prove_sp_simd) hsp'))

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk
